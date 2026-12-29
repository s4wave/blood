#!/usr/bin/env python3
"""Clean-room source scanner for StackTasks TLS-keeping bugs in repos/blood.

Checks two invariants:
1. No local variable initialized from rt_tls_addr is used after a suspension
   or task-switch call (e.g. JobSys.run and its wrappers) without reloading
   rt_tls_addr.
2. No StackTasks-reachable runtime IR template under compiler/llvm/ emits a
   call to raw @llvm.threadlocal.address instead of rt_tls_addr_call (unless
   explicitly allowlisted for pinned or non-migrating routines).
"""

from __future__ import annotations

import argparse
import dataclasses
import pathlib
import re
import sys
from typing import Iterable, Sequence

# Suspension / migration points across which cached TLS pointers become stale.
DEFAULT_SWITCH_CALLS: tuple[str, ...] = (
    "JobSys.run",
    "rt_try_run_masked",
    "rt_job_run_uncounted",
    "rt_try_run",
    "blood_task_switch",
    "stask_yield",
    "stask_park",
    "task_switch",
)

# Pinned or non-migrating functions explicitly permitted to use raw TLS.
DEFAULT_ALLOWLIST: frozenset[str] = frozenset({
    "rt_tls_addr_call",
})

_FN_DECL_RE = re.compile(r"\bfn\s+([A-Za-z_][A-Za-z0-9_]*)\s*(?:<[^>]*>)?\s*\(")
_LET_TLS_RE = re.compile(
    r"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?::[^=]+)?=\s*rt_tls_addr(?:<[^>]*>)?\s*\("
)
_ASSIGN_TLS_RE = re.compile(
    r"^\s*([A-Za-z_][A-Za-z0-9_]*)\s*=\s*rt_tls_addr(?:<[^>]*>)?\s*\("
)
_PLAIN_ASSIGN_RE = re.compile(
    r"^\s*(?:let\s+(?:mut\s+)?)?([A-Za-z_][A-Za-z0-9_]*)\s*(?::[^=]+)?=(?!=)(.*)$"
)
# Match IR call emissions to @llvm.threadlocal.address, ignoring declarations.
_RAW_LLVM_TLS_CALL_RE = re.compile(
    r"\bcall\b[^\n]*@llvm\.threadlocal\.address(?:\.[A-Za-z0-9_]+)?"
)


@dataclasses.dataclass(frozen=True)
class Finding:
    path: str
    line: int
    kind: str
    function: str
    message: str

    def format(self) -> str:
        loc = f"{self.path}:{self.line}"
        fn_part = f" [{self.function}]" if self.function else ""
        return f"{loc}{fn_part}: {self.kind}: {self.message}"


def _strip_line_comment(line: str) -> str:
    """Strip // comments outside double-quoted string literals."""
    in_str = False
    escaped = False
    for idx, ch in enumerate(line):
        if in_str:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_str = False
            continue
        if ch == '"':
            in_str = True
        elif ch == "/" and idx + 1 < len(line) and line[idx + 1] == "/":
            return line[:idx]
    return line


def _strip_strings(line: str) -> str:
    """Replace string literal contents with spaces to avoid false token hits."""
    out: list[str] = []
    in_str = False
    escaped = False
    for ch in line:
        if in_str:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_str = False
                out.append('"')
            else:
                out.append(" ")
            continue
        if ch == '"':
            in_str = True
            out.append('"')
        else:
            out.append(ch)
    return "".join(out)


def _contains_ident(code: str, ident: str) -> bool:
    return re.search(rf"(?<![A-Za-z0-9_]){re.escape(ident)}(?![A-Za-z0-9_])", code) is not None


def scan_cached_tls_text(
    path: str,
    text: str,
    switch_calls: Sequence[str] = DEFAULT_SWITCH_CALLS,
    allowlist: frozenset[str] = DEFAULT_ALLOWLIST,
) -> list[Finding]:
    """Scan one Blood source file for cached rt_tls_addr locals across switch calls."""
    findings: list[Finding] = []
    switch_res = [re.compile(rf"\b{re.escape(name)}\s*\(") for name in switch_calls]

    current_fn = ""
    fn_depth = 0
    pending_fn: str | None = None
    live_tls_vars: set[str] = set()
    stale_tls_vars: dict[str, tuple[str, int]] = {}

    for lineno, raw_line in enumerate(text.splitlines(), start=1):
        code = _strip_strings(_strip_line_comment(raw_line))
        if not code.strip():
            continue

        if fn_depth == 0:
            m_fn = _FN_DECL_RE.search(code)
            if m_fn:
                pending_fn = m_fn.group(1)

        opens = code.count("{")
        closes = code.count("}")

        if fn_depth == 0 and pending_fn is not None and opens > 0:
            current_fn = pending_fn
            pending_fn = None
            fn_depth = opens - closes
            live_tls_vars.clear()
            stale_tls_vars.clear()
            if fn_depth <= 0:
                current_fn = ""
                fn_depth = 0
            continue

        if fn_depth > 0:
            if current_fn not in allowlist:
                # Reloading or binding a TLS local clears any prior stale mark.
                reloaded_here: set[str] = set()
                for m in _LET_TLS_RE.finditer(code):
                    var = m.group(1)
                    live_tls_vars.add(var)
                    stale_tls_vars.pop(var, None)
                    reloaded_here.add(var)
                if not reloaded_here:
                    for m in _ASSIGN_TLS_RE.finditer(code):
                        var = m.group(1)
                        live_tls_vars.add(var)
                        stale_tls_vars.pop(var, None)
                        reloaded_here.add(var)

                # Check if any stale TLS local is referenced before being reloaded.
                m_assign = _PLAIN_ASSIGN_RE.match(code)
                for var, (call_name, call_line) in sorted(stale_tls_vars.items()):
                    if var in reloaded_here:
                        continue
                    if m_assign and m_assign.group(1) == var:
                        rhs = m_assign.group(2)
                        if _contains_ident(rhs, var):
                            findings.append(
                                Finding(
                                    path=path,
                                    line=lineno,
                                    kind="stale-tls-local",
                                    function=current_fn,
                                    message=(
                                        f"cached TLS local '{var}' used after '{call_name}' "
                                        f"(line {call_line}) without reloading rt_tls_addr"
                                    ),
                                )
                            )
                        # Overwritten with a non-TLS value (even after reporting self-read).
                        stale_tls_vars.pop(var, None)
                        live_tls_vars.discard(var)
                        continue
                    if _contains_ident(code, var):
                        findings.append(
                            Finding(
                                path=path,
                                line=lineno,
                                kind="stale-tls-local",
                                function=current_fn,
                                message=(
                                    f"cached TLS local '{var}' used after '{call_name}' "
                                    f"(line {call_line}) without reloading rt_tls_addr"
                                ),
                            )
                        )
                        stale_tls_vars.pop(var, None)

                # Any suspension/switch call invalidates all currently live TLS locals.
                for call_name, call_re in zip(switch_calls, switch_res):
                    if call_re.search(code):
                        for var in live_tls_vars:
                            stale_tls_vars[var] = (call_name, lineno)
                        break

            fn_depth += opens - closes
            if fn_depth <= 0:
                current_fn = ""
                fn_depth = 0
                live_tls_vars.clear()
                stale_tls_vars.clear()

    return findings


def scan_raw_llvm_tls_text(
    path: str,
    text: str,
    allowlist: frozenset[str] = DEFAULT_ALLOWLIST,
) -> list[Finding]:
    """Scan runtime IR templates for raw call @llvm.threadlocal.address emissions."""
    findings: list[Finding] = []
    current_fn = ""
    fn_depth = 0
    pending_fn: str | None = None

    for lineno, raw_line in enumerate(text.splitlines(), start=1):
        no_comment = _strip_line_comment(raw_line)
        if not no_comment.strip():
            continue

        code_no_str = _strip_strings(no_comment)
        if fn_depth == 0:
            m_fn = _FN_DECL_RE.search(code_no_str)
            if m_fn:
                pending_fn = m_fn.group(1)

        opens = code_no_str.count("{")
        closes = code_no_str.count("}")
        if fn_depth == 0 and pending_fn is not None and opens > 0:
            current_fn = pending_fn
            pending_fn = None
            fn_depth = opens - closes
        elif fn_depth > 0:
            fn_depth += opens - closes

        if _RAW_LLVM_TLS_CALL_RE.search(no_comment):
            if current_fn not in allowlist:
                findings.append(
                    Finding(
                        path=path,
                        line=lineno,
                        kind="raw-llvm-threadlocal",
                        function=current_fn,
                        message=(
                            "forbidden raw @llvm.threadlocal.address call in runtime IR template; "
                            "emit rt_tls_addr_call instead"
                        ),
                    )
                )

        if fn_depth <= 0:
            current_fn = ""
            fn_depth = 0

    return findings


def _iter_blood_files(paths: Iterable[pathlib.Path], include_tests: bool = False) -> list[pathlib.Path]:
    result: list[pathlib.Path] = []
    for root in paths:
        if root.is_file():
            if include_tests or not root.name.endswith("_tests.blood"):
                result.append(root)
        elif root.is_dir():
            for path in sorted(root.rglob("*.blood")):
                if include_tests or not path.name.endswith("_tests.blood"):
                    result.append(path)
    return result


def scan_repo(
    repo_root: pathlib.Path,
    rt_paths: Sequence[pathlib.Path] | None = None,
    llvm_paths: Sequence[pathlib.Path] | None = None,
    allowlist: frozenset[str] = DEFAULT_ALLOWLIST,
    include_tests: bool = False,
) -> list[Finding]:
    """Run both source checks over std/rt and compiler/llvm."""
    findings: list[Finding] = []
    rt_roots = list(rt_paths) if rt_paths is not None else [repo_root / "std" / "rt"]
    llvm_roots = (
        list(llvm_paths) if llvm_paths is not None else [repo_root / "compiler" / "llvm"]
    )

    for path in _iter_blood_files(rt_roots, include_tests=include_tests):
        rel = str(path.relative_to(repo_root)) if path.is_relative_to(repo_root) else str(path)
        findings.extend(scan_cached_tls_text(rel, path.read_text(encoding="utf-8"), allowlist=allowlist))

    for path in _iter_blood_files(llvm_roots, include_tests=include_tests):
        rel = str(path.relative_to(repo_root)) if path.is_relative_to(repo_root) else str(path)
        findings.extend(scan_raw_llvm_tls_text(rel, path.read_text(encoding="utf-8"), allowlist=allowlist))

    return findings


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Scan Blood runtime sources for stale TLS.")
    parser.add_argument("--repo", type=pathlib.Path, default=pathlib.Path("."), help="Repository root")
    parser.add_argument("--rt", type=pathlib.Path, action="append", help="Override std/rt path(s)")
    parser.add_argument("--llvm", type=pathlib.Path, action="append", help="Override compiler/llvm path(s)")
    parser.add_argument("--allow", action="append", default=[], help="Allowlist function name")
    parser.add_argument("--include-tests", action="store_true", help="Include *_tests.blood files")
    args = parser.parse_args(argv)

    allowlist = DEFAULT_ALLOWLIST | frozenset(args.allow)
    findings = scan_repo(
        repo_root=args.repo.resolve(),
        rt_paths=args.rt,
        llvm_paths=args.llvm,
        allowlist=allowlist,
        include_tests=args.include_tests,
    )
    for item in findings:
        print(item.format())
    if findings:
        print(f"stask-check source: {len(findings)} finding(s)", file=sys.stderr)
        return 1
    print("stask-check source: ok (0 findings)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
