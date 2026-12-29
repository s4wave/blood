#!/usr/bin/env python3
"""Clean-room source scanner for StackTasks TLS-keeping bugs in repos/blood.

Checks two invariants:
1. No local variable initialized from rt_tls_addr is used after a suspension
   or task-switch call (e.g. JobSys.run and its wrappers) without reloading
   rt_tls_addr, tracked across lexical block scopes and terminating branches.
2. No StackTasks-reachable runtime IR template under compiler/llvm/ emits a
   call to raw @llvm.threadlocal.address instead of rt_tls_addr_call (only
   explicitly scoped non-StackTasks / OS-thread-lifecycle routines are
   allowlisted).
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
    "blood_rt_task_switch",
    "blood_rt_task_suspend",
    "stask_yield",
    "stask_park",
    "task_switch",
    "task_yield",
    "task_park",
)

# Function-name allowlist (applies regardless of path, e.g. rt_tls_addr_call).
DEFAULT_ALLOWLIST: frozenset[str] = frozenset({
    "rt_tls_addr_call",
})

# Strictly scoped (rel_path, symbol) allowlist for raw @llvm.threadlocal.address
# calls that are statically unreachable on native StackTasks (RtMode.Library /
# HostExport / Wasm32 freestanding / Wasm32 JSPI / C main() / OS thread init &
# exit destructors). Any new raw @llvm.threadlocal.address outside these exact
# pairs fails the scan.
DEFAULT_RAW_LLVM_TLS_ALLOWLIST: dict[tuple[str, str], str] = {
    # rt_tls_addr_call itself (non-StackTasks branch)
    ("compiler/llvm/runtime/sigs.blood", "rt_tls_addr_call"): "TLS helper fallback for non-StackTasks modes",
    # OS thread exit destructor & RtMode.Library (--cdylib) only
    ("compiler/llvm/ffi/cdylib_embed.blood", "write_thread_arena_dtor"): "OS thread exit destructor",
    ("compiler/llvm/ffi/cdylib_embed.blood", "write_trap_guard_reset"): "RtMode.Library (--cdylib) only",
    ("compiler/llvm/ffi/cdylib_embed.blood", "write_embed_api"): "RtMode.Library (--cdylib) C API only",
    ("compiler/llvm/ffi/cdylib_embed.blood", "embed_trap_save_ir"): "RtMode.Library (--cdylib) only",
    ("compiler/llvm/ffi/cdylib_embed.blood", "embed_trap_restore_ir"): "RtMode.Library (--cdylib) only",
    ("compiler/llvm/ffi/cdylib_embed.blood", "write_cdylib_run_job"): "RtMode.Library (--cdylib) only",
    # cdylib_firewall (RtMode.Library) callback setjmp save/restore
    ("compiler/llvm/ffi/trampoline.blood", "CB_JMP_SAVE_INSTS"): "cdylib_firewall (RtMode.Library) only",
    ("compiler/llvm/ffi/trampoline.blood", "cb_jmp_restore_insts"): "cdylib_firewall (RtMode.Library) only",
    # OS pthread init/dtor for crash altstack (never runs on migrating task)
    ("compiler/llvm/llvm_crash_unwind.blood", "push_crash_altstack_dtor"): "OS pthread destructor",
    ("compiler/llvm/llvm_crash_unwind.blood", "push_crash_thread_init"): "OS thread init before tasks run",
    # TrapBodyMode.Library / HostExport trap handlers
    ("compiler/llvm/llvm_rt_prelude.blood", "IN_TRAP_ENTRY_IR"): "TrapBodyMode.Library only",
    ("compiler/llvm/llvm_rt_prelude.blood", "push_trap_catch_ir"): "TrapBodyMode.Library/HostExport only",
    # C main() entry wrapper on the process main thread
    ("compiler/llvm/llvm_unit_entry.blood", "push_entry_arena_reset"): "C main() test harness loop",
    ("compiler/llvm/llvm_unit_entry.blood", "push_entry_arena_setup"): "C main() startup",
    ("compiler/llvm/llvm_unit_entry.blood", "push_entry_arena_lazy"): "C main() startup",
    ("compiler/llvm/llvm_unit_entry.blood", "push_entry_main_tail"): "C main() teardown",
    ("compiler/llvm/llvm_unit_entry.blood", "push_entry_prop_loop"): "C main() property loop",
    ("compiler/llvm/llvm_unit_entry.blood", "entry_emit_main"): "C main() entry",
    # Darwin RtMode.HostExport shared TLS accessors
    ("compiler/llvm/llvm_unit_rt.blood", "push_darwin_shared_tls_accessors"): "RtMode.HostExport Darwin only",
    # ExportFrameMode.Embedded / Host (RtMode.Program returns early using rt_tls_addr_call)
    ("compiler/llvm/runtime/export_frame.blood", "write_export_frame_runtime"): "Embedded/Host branch only (Program uses rt_tls_addr_call)",
    ("compiler/llvm/runtime/export_frame.blood", "write_export_unwind_marked"): "ExportFrameMode.Embedded/Host only",
    ("compiler/llvm/runtime/export_frame.blood", "export_frame_pop_ir"): "ExportFrameMode.Embedded/Host only",
    ("compiler/llvm/runtime/export_frame.blood", "write_stack_cap_unwind_fn"): "ExportFrameMode.Embedded/Host only",
    ("compiler/llvm/runtime/export_frame.blood", "write_ctx_restore_unwind"): "ExportFrameMode.Embedded/Host only",
    ("compiler/llvm/runtime/export_frame.blood", "write_scope_unwind"): "ExportFrameMode.Embedded/Host only",
    ("compiler/llvm/runtime/export_frame.blood", "unwind_budget_suspend_ir"): "ExportFrameMode.Embedded/Host only",
    ("compiler/llvm/runtime/export_frame.blood", "scope_unwind_cleanup_ir"): "ExportFrameMode.Embedded/Host only",
    ("compiler/llvm/runtime/export_frame.blood", "write_mutex_unwind"): "ExportFrameMode.Embedded/Host only",
    ("compiler/llvm/runtime/export_frame.blood", "write_hot_unwind"): "ExportFrameMode.Embedded/Host only",
    # Wasm32 freestanding runtime (single-threaded Wasm)
    ("compiler/llvm/runtime/freestanding.blood", "push_freestanding_libc_stubs"): "Wasm32 freestanding only",
    ("compiler/llvm/runtime/freestanding.blood", "push_freestanding_reset_clone_stack"): "Wasm32 freestanding only",
    ("compiler/llvm/runtime/freestanding.blood", "push_freestanding_cell_and_arena"): "Wasm32 freestanding only",
    ("compiler/llvm/runtime/freestanding.blood", "push_freestanding_unwind_and_jobs"): "Wasm32 freestanding only",
    # Wasm32 JSPI host-tasks section (native push_task_switch_runtime uses tls_fresh_addr_call)
    ("compiler/llvm/runtime/task_switch.blood", "task_pin_ir"): "Wasm32 JSPI host-tasks only",
    ("compiler/llvm/runtime/task_switch.blood", "push_task_host_runtime"): "Wasm32 JSPI host-tasks only",
    ("compiler/llvm/runtime/task_switch.blood", "task_host_exports"): "Wasm32 JSPI host-tasks only",
    # cdylib_firewall pure-leaf export wrapper
    ("compiler/llvm/unit/export.blood", "export_guarded_leaf"): "cdylib_firewall (RtMode.Library) only",
}

_FN_DECL_RE = re.compile(r"\bfn\s+([A-Za-z_][A-Za-z0-9_]*)\s*(?:<[^>]*>)?\s*\(")
_CONST_DECL_RE = re.compile(r"\bconst\s+([A-Za-z_][A-Za-z0-9_]*)\b")
_LET_TLS_RE = re.compile(
    r"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?::[^=]+)?=\s*rt_tls_addr(?:<[^>]*>)?\s*\("
)
_ASSIGN_TLS_RE = re.compile(
    r"^\s*([A-Za-z_][A-Za-z0-9_]*)\s*=\s*rt_tls_addr(?:<[^>]*>)?\s*\("
)
_PLAIN_ASSIGN_RE = re.compile(
    r"^\s*(?:let\s+(?:mut\s+)?)?([A-Za-z_][A-Za-z0-9_]*)\s*(?::[^=]+)?=(?!=)(.*)$"
)
_BRANCH_OPEN_RE = re.compile(r"(?:\b(?:if|else|match)\b|=>\s*$)")
_TERMINATOR_RE = re.compile(r"(?:\b(?:return|fail)\b|\brt_trap\s*\()")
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


@dataclasses.dataclass
class _BlockFrame:
    live_in: set[str]
    stale_in: dict[str, tuple[str, int]]
    locals: set[str]
    is_branch: bool
    terminated: bool = False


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


def _tokenize_braces(code: str) -> list[str]:
    """Split code into brace tokens ('{', '}') and non-brace text chunks in order."""
    tokens: list[str] = []
    buf: list[str] = []
    for ch in code:
        if ch in "{}":
            chunk = "".join(buf)
            if chunk.strip():
                tokens.append(chunk)
            buf = []
            tokens.append(ch)
        else:
            buf.append(ch)
    tail = "".join(buf)
    if tail.strip():
        tokens.append(tail)
    return tokens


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
    pending_fn: str | None = None
    stack: list[_BlockFrame] = []
    live_tls_vars: set[str] = set()
    stale_tls_vars: dict[str, tuple[str, int]] = {}
    last_chunk = ""

    def process_stmt(stmt: str, lineno: int) -> None:
        if not stmt.strip() or not stack or current_fn in allowlist:
            return
        frame = stack[-1]
        if frame.terminated:
            return

        # Reloading or binding a TLS local clears any prior stale mark.
        reloaded_here: set[str] = set()
        for m in _LET_TLS_RE.finditer(stmt):
            var = m.group(1)
            live_tls_vars.add(var)
            frame.locals.add(var)
            stale_tls_vars.pop(var, None)
            reloaded_here.add(var)
        if not reloaded_here:
            for m in _ASSIGN_TLS_RE.finditer(stmt):
                var = m.group(1)
                live_tls_vars.add(var)
                stale_tls_vars.pop(var, None)
                reloaded_here.add(var)

        # Check if any stale TLS local is referenced before being reloaded.
        m_assign = _PLAIN_ASSIGN_RE.match(stmt)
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
                stale_tls_vars.pop(var, None)
                live_tls_vars.discard(var)
                continue
            if _contains_ident(stmt, var):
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
            if call_re.search(stmt):
                for var in live_tls_vars:
                    stale_tls_vars[var] = (call_name, lineno)
                break

        if _TERMINATOR_RE.search(stmt):
            frame.terminated = True

    for lineno, raw_line in enumerate(text.splitlines(), start=1):
        code = _strip_strings(_strip_line_comment(raw_line))
        if not code.strip():
            continue

        for tok in _tokenize_braces(code):
            if tok == "{":
                if not stack:
                    if pending_fn is not None:
                        current_fn = pending_fn
                        pending_fn = None
                        live_tls_vars.clear()
                        stale_tls_vars.clear()
                        stack.append(
                            _BlockFrame(
                                live_in=set(),
                                stale_in={},
                                locals=set(),
                                is_branch=False,
                            )
                        )
                    else:
                        # Top-level non-fn block (e.g. struct/enum): track depth with empty fn.
                        stack.append(
                            _BlockFrame(
                                live_in=set(),
                                stale_in={},
                                locals=set(),
                                is_branch=False,
                            )
                        )
                else:
                    is_branch = bool(_BRANCH_OPEN_RE.search(last_chunk))
                    stack.append(
                        _BlockFrame(
                            live_in=set(live_tls_vars),
                            stale_in=dict(stale_tls_vars),
                            locals=set(),
                            is_branch=is_branch,
                        )
                    )
                last_chunk = ""
            elif tok == "}":
                if stack:
                    closed = stack.pop()
                    if not stack:
                        current_fn = ""
                        live_tls_vars.clear()
                        stale_tls_vars.clear()
                    else:
                        # Drop block-local bindings on exit.
                        live_tls_vars.intersection_update(closed.live_in)
                        for var in closed.locals:
                            stale_tls_vars.pop(var, None)
                        if closed.terminated:
                            # This block never falls through to statements after '}';
                            # restore the outer pre-branch staleness state.
                            stale_tls_vars.clear()
                            stale_tls_vars.update(closed.stale_in)
                        elif closed.is_branch:
                            # Conditional branch may or may not have executed: a var is
                            # stale after the branch if stale on either entry or exit.
                            merged = dict(closed.stale_in)
                            for var, info in stale_tls_vars.items():
                                if var in live_tls_vars and var not in merged:
                                    merged[var] = info
                            stale_tls_vars.clear()
                            stale_tls_vars.update(merged)
                        else:
                            # Unconditional block (e.g. provide body): keep exit staleness
                            # for outer live variables.
                            for var in list(stale_tls_vars.keys()):
                                if var not in live_tls_vars:
                                    stale_tls_vars.pop(var, None)
                last_chunk = ""
            else:
                if not stack:
                    m_fn = _FN_DECL_RE.search(tok)
                    if m_fn:
                        pending_fn = m_fn.group(1)
                    last_chunk = tok
                else:
                    for stmt in tok.split(";"):
                        process_stmt(stmt, lineno)
                    last_chunk = tok

    return findings


def scan_raw_llvm_tls_text(
    path: str,
    text: str,
    allowlist: frozenset[str] = DEFAULT_ALLOWLIST,
    scoped_allowlist: dict[tuple[str, str], str] | None = None,
) -> list[Finding]:
    """Scan runtime IR templates for raw call @llvm.threadlocal.address emissions."""
    findings: list[Finding] = []
    scoped = DEFAULT_RAW_LLVM_TLS_ALLOWLIST if scoped_allowlist is None else scoped_allowlist
    norm_path = path.replace("\\", "/")

    current_fn = ""
    fn_depth = 0
    pending_fn: str | None = None
    current_const = ""
    const_bracket_depth = 0

    for lineno, raw_line in enumerate(text.splitlines(), start=1):
        no_comment = _strip_line_comment(raw_line)
        if not no_comment.strip():
            continue

        code_no_str = _strip_strings(no_comment)
        if fn_depth == 0:
            m_fn = _FN_DECL_RE.search(code_no_str)
            if m_fn:
                pending_fn = m_fn.group(1)
                current_const = ""
                const_bracket_depth = 0
            elif const_bracket_depth == 0:
                m_const = _CONST_DECL_RE.search(code_no_str)
                if m_const:
                    current_const = m_const.group(1)
                    const_bracket_depth = code_no_str.count("[") - code_no_str.count("]")
                else:
                    current_const = ""
            else:
                const_bracket_depth += code_no_str.count("[") - code_no_str.count("]")

        opens = code_no_str.count("{")
        closes = code_no_str.count("}")
        if fn_depth == 0 and pending_fn is not None and opens > 0:
            current_fn = pending_fn
            pending_fn = None
            current_const = ""
            const_bracket_depth = 0
            fn_depth = opens - closes
        elif fn_depth > 0:
            fn_depth += opens - closes

        owner = current_fn or current_const
        if _RAW_LLVM_TLS_CALL_RE.search(no_comment):
            is_allowed = (
                owner in allowlist
                or (norm_path, owner) in scoped
            )
            if not is_allowed:
                findings.append(
                    Finding(
                        path=path,
                        line=lineno,
                        kind="raw-llvm-threadlocal",
                        function=owner,
                        message=(
                            "forbidden raw @llvm.threadlocal.address call in runtime IR template; "
                            "emit rt_tls_addr_call instead"
                        ),
                    )
                )

        if fn_depth <= 0:
            current_fn = ""
            fn_depth = 0
        if const_bracket_depth <= 0:
            const_bracket_depth = 0
            if fn_depth == 0 and not _CONST_DECL_RE.search(code_no_str):
                current_const = ""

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
