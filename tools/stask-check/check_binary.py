#!/usr/bin/env python3
"""Clean-room x86-64 and arm64 binary TLS-keeping scanner for repos/blood.

Inspects disassembly from objdump/llvm-objdump (including relocatable .a
archives via -dr, linked ELF/Mach-O binaries/shared libraries, or a built
std-store directory) using a basic-block worklist analysis to detect functions
that keep a TLS base or TLS-derived pointer live across a suspension or
task-switch call (including across loop back-edges and conditional branches)
without false-positiving on scalar field values loaded from TLS.
"""

from __future__ import annotations

import argparse
import collections
import dataclasses
import pathlib
import re
import shutil
import subprocess
import sys
from typing import Sequence

DEFAULT_SWITCH_PATTERNS: tuple[str, ...] = (
    "blood_rt_task_switch",
    "blood_rt_task_suspend",
    "blood_rt_task_call",
    "blood_rt_task_hook",
    "blood_rt_run_job",
    "blood_task_switch",
    "JobSys",
    "rt_try_run_masked",
    "rt_job_run_uncounted",
    "rt_try_run",
    "stask_yield",
    "stask_park",
    "task_switch",
    "std.rt.task_yield",
    "std.rt.task_park",
    "std.rt.park_u32",
)

DEFAULT_TLS_CALL_PATTERNS: tuple[str, ...] = (
    "__tls_get_addr",
    "_tlv_get_addr",
    "rt_tls_addr_call",
    "__blood_tls_addr_",
)

# Runtime switch primitives that execute on the OS worker thread's own
# non-migrating stack (and therefore validly reuse the worker's TLS pointer
# across blood_rt_task_switch).
DEFAULT_ALLOWLIST: frozenset[str] = frozenset({
    "blood_rt_task_resume",
    "blood_rt_task_switch",
    "blood_task_switch",
    "rt_tls_addr_call",
})

_X64_CALLEE_SAVED: frozenset[str] = frozenset({"rbx", "rbp", "r12", "r13", "r14", "r15"})
_X64_REG_ALIASES: dict[str, str] = {
    "eax": "rax", "ax": "rax", "al": "rax",
    "ebx": "rbx", "bx": "rbx", "bl": "rbx",
    "ecx": "rcx", "cx": "rcx", "cl": "rcx",
    "edx": "rdx", "dx": "rdx", "dl": "rdx",
    "esi": "rsi", "si": "rsi", "sil": "rsi",
    "edi": "rdi", "di": "rdi", "dil": "rdi",
    "ebp": "rbp", "bp": "rbp", "bpl": "rbp",
    "esp": "rsp", "sp": "rsp", "spl": "rsp",
    "r8d": "r8", "r9d": "r9", "r10d": "r10", "r11d": "r11",
    "r12d": "r12", "r13d": "r13", "r14d": "r14", "r15d": "r15",
}

_ARM64_CALLEE_SAVED: frozenset[str] = frozenset(f"x{i}" for i in range(19, 29))

_FUNC_HEADER_RE = re.compile(r"^[0-9a-fA-F]+\s+<([^>]+)>:\s*$")
_INSN_LINE_RE = re.compile(
    r"^\s*([0-9a-fA-F]+):\s+(?:[0-9a-fA-F]{2}\s+|[0-9a-fA-F]{8}\s+)*([a-zA-Z][a-zA-Z0-9_.]*)\s*(.*)$"
)
# Matches objdump -dr and llvm-objdump -dr relocation annotations on the line after an instruction.
_RELOC_LINE_RE = re.compile(
    r"^\s*[0-9a-fA-F]+:\s+(?:R_[A-Za-z0-9_]+|ARM64_RELOC_[A-Za-z0-9_]+|X86_64_RELOC_[A-Za-z0-9_]+)\s+(\S+)"
)
_X64_REG_RE = re.compile(r"%?\b(r1[0-5]d?|r[89]d?|r[a-d]x|e[a-d]x|r[sd]i|e[sd]i|r[bs]p|e[bs]p)\b")
_X64_SLOT_ATT_RE = re.compile(r"(?:(-?0x[0-9a-fA-F]+|-?[0-9]+))?\(%(rbp|rsp)\)")
_X64_SLOT_INTEL_RE = re.compile(r"\[(rbp|rsp)(?:\s*([+-]\s*(?:0x[0-9a-fA-F]+|[0-9]+)))?\]")
# Only %fs:0 / %fs:0x0 / fs:[0] / %gs:0 / %gs:0x0 / gs:[0] loads the thread-pointer
# base address; direct field reads like %fs:0x98(%r14) load scalar values, not TLS pointers.
_X64_TLS_BASE_RE = re.compile(
    r"(?:%[fg]s:0(?:x0+)?(?![0-9a-fA-Fx(])|[fg]s:\[\s*0(?:x0+)?\s*\])",
    re.IGNORECASE,
)
# Noreturn runtime trap symbols (no fallthrough edge in CFG).
_NORETURN_CALL_PATTERNS: tuple[str, ...] = (
    "__blood_rt_trap",
    "__blood_trap_",
    "blood_rt_trap",
    "blood$std.rt.rt_trap$",
    "abort",
    "_exit",
)
_ARM64_REG_RE = re.compile(r"\b([xw](?:[12]?[0-9]|30))\b")
_ARM64_SLOT_RE = re.compile(r"\[(sp|x29)(?:\s*,\s*#(-?0x[0-9a-fA-F]+|-?[0-9]+))?\]")
_HEX_TARGET_RE = re.compile(r"(?:0x)?([0-9a-fA-F]+)")


@dataclasses.dataclass(frozen=True)
class BinaryFinding:
    arch: str
    function: str
    address: str
    location: str
    switch_call: str
    instruction: str

    def format(self) -> str:
        return (
            f"{self.function} (0x{self.address}) [{self.arch}]: stale TLS in "
            f"{self.location} used after {self.switch_call}: {self.instruction}"
        )


def _canon_x64(reg: str) -> str:
    r = reg.lstrip("%").lower()
    return _X64_REG_ALIASES.get(r, r)


def _canon_arm64(reg: str) -> str:
    r = reg.lower()
    if r.startswith("w"):
        return "x" + r[1:]
    return r


def _parse_int(text: str | None) -> int:
    if not text:
        return 0
    cleaned = re.sub(r"\s+", "", text)
    return int(cleaned, 0)


def _slot_name(base: str, offset: int) -> str:
    return f"slot({base}:{offset})"


def _split_operands(ops: str) -> list[str]:
    parts: list[str] = []
    buf: list[str] = []
    depth = 0
    for ch in ops:
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth = max(0, depth - 1)
        if ch == "," and depth == 0:
            parts.append("".join(buf).strip())
            buf = []
        else:
            buf.append(ch)
    if buf:
        parts.append("".join(buf).strip())
    return [p for p in parts if p]


def _extract_x64_slot(operand: str) -> tuple[str, int] | None:
    m = _X64_SLOT_ATT_RE.search(operand)
    if m:
        return m.group(2), _parse_int(m.group(1))
    m = _X64_SLOT_INTEL_RE.search(operand)
    if m:
        return m.group(1), _parse_int(m.group(2))
    return None


def _extract_arm64_slot(operand: str) -> tuple[str, int] | None:
    m = _ARM64_SLOT_RE.search(operand)
    if m:
        return m.group(1), _parse_int(m.group(2))
    return None


def _matches_any(text: str, patterns: Sequence[str]) -> str | None:
    for pat in patterns:
        if pat in text:
            return pat
    return None


def _strip_macho_prefix(name: str) -> str:
    return name[1:] if name.startswith("_") else name


def _call_target_text(rest: str) -> str:
    """Return the effective callee symbol text: prefer # reloc:<sym> over <fn+off> placeholders."""
    if "# reloc:" in rest:
        return rest.split("# reloc:", 1)[1]
    return rest


def _branch_info(arch: str, mnem: str, rest: str, addr_to_idx: dict[int, int]) -> tuple[bool, bool, int | None]:
    """Return (is_unconditional_or_ret, is_branch, target_idx)."""
    ml = mnem.lower()
    if arch == "x86-64":
        if ml.startswith("ret") or ml in ("ud2", "hlt"):
            return True, False, None
        if ml.startswith("call") and _matches_any(_call_target_text(rest), _NORETURN_CALL_PATTERNS):
            return True, False, None
        is_uncond = ml in ("jmp", "jmpq")
        is_cond = ml.startswith("j") and not is_uncond
        if not (is_uncond or is_cond):
            return False, False, None
        clean = rest.split("<", 1)[0].split("#", 1)[0].strip()
        m = _HEX_TARGET_RE.search(clean)
        target = addr_to_idx.get(int(m.group(1), 16)) if m else None
        return is_uncond, True, target
    else:
        if ml in ("ret", "brk", "udf"):
            return True, False, None
        if ml in ("bl", "blr") and _matches_any(_call_target_text(rest), _NORETURN_CALL_PATTERNS):
            return True, False, None
        is_uncond = ml == "b"
        is_cond = ml.startswith("b.") or ml in ("cbz", "cbnz", "tbz", "tbnz")
        if not (is_uncond or is_cond):
            return False, False, None
        ops = _split_operands(rest.split("<", 1)[0].split("//", 1)[0].split("#", 1)[0])
        target = None
        if ops:
            m = _HEX_TARGET_RE.search(ops[-1])
            if m:
                target = addr_to_idx.get(int(m.group(1), 16))
        return is_uncond, True, target


def _build_cfg(
    arch: str,
    insns: list[tuple[str, str, str]],
) -> tuple[list[tuple[int, int]], dict[int, list[int]]]:
    """Build basic blocks (start_idx, end_idx) and successor map."""
    if not insns:
        return [], {}
    addr_to_idx = {int(addr, 16): i for i, (addr, _, _) in enumerate(insns)}
    leaders: set[int] = {0}
    term_info: dict[int, tuple[bool, bool, int | None]] = {}

    for i, (_, mnem, rest) in enumerate(insns):
        is_uncond, is_branch, target = _branch_info(arch, mnem, rest, addr_to_idx)
        if is_uncond or is_branch:
            term_info[i] = (is_uncond, is_branch, target)
            if target is not None:
                leaders.add(target)
            if i + 1 < len(insns):
                leaders.add(i + 1)

    sorted_leaders = sorted(leaders)
    blocks: list[tuple[int, int]] = []
    start_to_bid: dict[int, int] = {}
    for bid, start in enumerate(sorted_leaders):
        end = sorted_leaders[bid + 1] if bid + 1 < len(sorted_leaders) else len(insns)
        blocks.append((start, end))
        start_to_bid[start] = bid

    succs: dict[int, list[int]] = {bid: [] for bid in range(len(blocks))}
    for bid, (_, end) in enumerate(blocks):
        last = end - 1
        info = term_info.get(last)
        if info is None:
            if end < len(insns) and end in start_to_bid:
                succs[bid].append(start_to_bid[end])
            continue
        is_uncond, is_branch, target = info
        if is_branch and target is not None and target in start_to_bid:
            succs[bid].append(start_to_bid[target])
        if not is_uncond and end < len(insns) and end in start_to_bid:
            nxt = start_to_bid[end]
            if nxt not in succs[bid]:
                succs[bid].append(nxt)

    return blocks, succs


def _step_x64(
    func_name: str,
    addr: str,
    mnem: str,
    rest: str,
    live: set[str],
    stale: dict[str, str],
    switch_patterns: Sequence[str],
    tls_call_patterns: Sequence[str],
) -> list[BinaryFinding]:
    findings: list[BinaryFinding] = []
    mnem_l = mnem.lower()
    clean_rest = rest.split("#", 1)[0].split(";", 1)[0].strip()
    full_insn = f"{mnem} {clean_rest}".strip()

    if mnem_l.startswith("call"):
        target_text = _call_target_text(rest)
        if _matches_any(target_text, tls_call_patterns):
            live.intersection_update({loc for loc in live if loc in _X64_CALLEE_SAVED or loc.startswith("slot(")})
            live.add("rax")
            stale.pop("rax", None)
            return findings
        sw = _matches_any(target_text, switch_patterns)
        if sw:
            for loc in list(live):
                if loc in _X64_CALLEE_SAVED or loc.startswith("slot("):
                    stale[loc] = sw
            live.clear()
            return findings
        live.intersection_update({loc for loc in live if loc in _X64_CALLEE_SAVED or loc.startswith("slot(")})
        for k in list(stale.keys()):
            if k not in _X64_CALLEE_SAVED and not k.startswith("slot("):
                stale.pop(k, None)
        return findings

    if mnem_l.startswith(("j", "ret", "cmp", "test", "nop")):
        return findings

    ops = _split_operands(clean_rest)
    is_att = "%" in clean_rest
    if mnem_l.startswith("pop") and len(ops) == 1:
        # `pop %reg` overwrites %reg from the stack without reading %reg's prior value.
        m_pop = _X64_REG_RE.search(ops[0])
        if m_pop:
            reg = _canon_x64(m_pop.group(1))
            live.discard(reg)
            stale.pop(reg, None)
        return findings

    if len(ops) >= 2:
        src_ops, dst_op = (ops[:-1], ops[-1]) if is_att else (ops[1:], ops[0])
    elif len(ops) == 1:
        src_ops, dst_op = ops, ""
    else:
        return findings

    # Zeroing idiom (`xor %r, %r` / `sub %r, %r`): overwrites %r without reading its prior value.
    if (
        mnem_l.startswith(("xor", "sub"))
        and len(src_ops) == 1
        and dst_op
        and "(" not in src_ops[0]
        and "[" not in src_ops[0]
        and "(" not in dst_op
        and "[" not in dst_op
    ):
        ms = _X64_REG_RE.search(src_ops[0])
        md = _X64_REG_RE.search(dst_op)
        if ms and md and _canon_x64(ms.group(1)) == _canon_x64(md.group(1)):
            reg = _canon_x64(md.group(1))
            live.discard(reg)
            stale.pop(reg, None)
            return findings

    # Collect locations read by this instruction.
    read_locs: set[str] = set()
    src_is_mem = False
    src_slot_name: str | None = None
    for op in src_ops:
        slot = _extract_x64_slot(op)
        if slot:
            src_slot_name = _slot_name(slot[0], slot[1])
            read_locs.add(src_slot_name)
            src_is_mem = True
        else:
            if "(" in op or "[" in op:
                src_is_mem = True
            for m in _X64_REG_RE.finditer(op):
                read_locs.add(_canon_x64(m.group(1)))

    if dst_op and ("(" in dst_op or "[" in dst_op):
        dst_slot = _extract_x64_slot(dst_op)
        for m in _X64_REG_RE.finditer(dst_op):
            reg = _canon_x64(m.group(1))
            if not (dst_slot and reg in ("rbp", "rsp")):
                read_locs.add(reg)

    for loc in sorted(read_locs):
        if loc in stale:
            findings.append(BinaryFinding("x86-64", func_name, addr, loc, stale[loc], full_insn))

    dst_loc: str | None = None
    if dst_op:
        dst_slot = _extract_x64_slot(dst_op)
        if dst_slot:
            dst_loc = _slot_name(dst_slot[0], dst_slot[1])
        elif "(" not in dst_op and "[" not in dst_op:
            m_dst = _X64_REG_RE.search(dst_op)
            if m_dst:
                dst_loc = _canon_x64(m_dst.group(1))

    if dst_loc is None:
        return findings

    # Fresh TLS base pointer load from %fs:0 / fs:[0] / %gs:0 / gs:[0].
    # Direct field loads like %fs:0x98(%r14) load scalar values and are not TLS pointers.
    is_seg_tls_base = any(_X64_TLS_BASE_RE.search(op) is not None for op in src_ops)
    if is_seg_tls_base:
        live.add(dst_loc)
        stale.pop(dst_loc, None)
        return findings

    # Propagate TLS taint ONLY on:
    # 1. Spill/reload via a live stack slot,
    # 2. Address arithmetic (lea/add/sub) from a live TLS register,
    # 3. Register-to-register mov (or spill to stack) from a live TLS register.
    # NEVER propagate taint when dereferencing a TLS field (e.g. mov 0x10(%rbx), %r12)!
    if src_slot_name and src_slot_name in live and mnem_l.startswith("mov"):
        live.add(dst_loc)
        stale.pop(dst_loc, None)
        return findings
    if mnem_l.startswith("lea") and any(loc in live for loc in read_locs):
        live.add(dst_loc)
        stale.pop(dst_loc, None)
        return findings
    if not src_is_mem and mnem_l.startswith(("mov", "add", "sub")) and any(loc in live for loc in read_locs):
        live.add(dst_loc)
        stale.pop(dst_loc, None)
        return findings

    # Otherwise destination is overwritten with a non-TLS scalar value.
    if mnem_l.startswith(("mov", "lea", "xor", "pop")):
        live.discard(dst_loc)
        stale.pop(dst_loc, None)

    return findings


def _step_arm64(
    func_name: str,
    addr: str,
    mnem: str,
    rest: str,
    live: set[str],
    stale: dict[str, str],
    switch_patterns: Sequence[str],
    tls_call_patterns: Sequence[str],
) -> list[BinaryFinding]:
    findings: list[BinaryFinding] = []
    mnem_l = mnem.lower()
    clean_rest = rest.split("//", 1)[0].split("#", 1)[0].split(";", 1)[0].strip()
    full_insn = f"{mnem} {clean_rest}".strip()

    if mnem_l in ("bl", "blr"):
        target_text = _call_target_text(rest)
        if _matches_any(target_text, tls_call_patterns):
            live.intersection_update({loc for loc in live if loc in _ARM64_CALLEE_SAVED or loc.startswith("slot(")})
            live.add("x0")
            stale.pop("x0", None)
            return findings
        sw = _matches_any(target_text, switch_patterns)
        if sw:
            for loc in list(live):
                if loc in _ARM64_CALLEE_SAVED or loc.startswith("slot("):
                    stale[loc] = sw
            live.clear()
            return findings
        live.intersection_update({loc for loc in live if loc in _ARM64_CALLEE_SAVED or loc.startswith("slot(")})
        for k in list(stale.keys()):
            if k not in _ARM64_CALLEE_SAVED and not k.startswith("slot("):
                stale.pop(k, None)
        return findings

    if mnem_l == "ret" or mnem_l == "b" or mnem_l.startswith("b.") or mnem_l in ("cbz", "cbnz", "tbz", "tbnz", "cmp"):
        return findings

    ops = _split_operands(clean_rest)
    if not ops:
        return findings

    if mnem_l == "mrs" and len(ops) >= 2 and "tpidr" in ops[1].lower():
        m_dst = _ARM64_REG_RE.search(ops[0])
        if m_dst:
            dst = _canon_arm64(m_dst.group(1))
            live.add(dst)
            stale.pop(dst, None)
        return findings

    # Pair store: stp r1, r2, [sp, #off]
    if mnem_l == "stp" and len(ops) >= 3:
        m1, m2 = _ARM64_REG_RE.search(ops[0]), _ARM64_REG_RE.search(ops[1])
        r1 = _canon_arm64(m1.group(1)) if m1 else None
        r2 = _canon_arm64(m2.group(1)) if m2 else None
        mem_slot = _extract_arm64_slot(ops[2])
        read_locs: set[str] = {r for r in (r1, r2) if r}
        for m in _ARM64_REG_RE.finditer(ops[2]):
            r = _canon_arm64(m.group(1))
            if not (mem_slot and r == "x29"):
                read_locs.add(r)
        for loc in sorted(read_locs):
            if loc in stale:
                findings.append(BinaryFinding("arm64", func_name, addr, loc, stale[loc], full_insn))
        if mem_slot:
            base, off = mem_slot
            for idx, reg in enumerate((r1, r2)):
                sname = _slot_name(base, off + idx * 8)
                if reg and reg in live:
                    live.add(sname)
                    stale.pop(sname, None)
                else:
                    live.discard(sname)
                    stale.pop(sname, None)
        return findings

    # Pair load: ldp r1, r2, [sp, #off]
    if mnem_l == "ldp" and len(ops) >= 3:
        m1, m2 = _ARM64_REG_RE.search(ops[0]), _ARM64_REG_RE.search(ops[1])
        r1 = _canon_arm64(m1.group(1)) if m1 else None
        r2 = _canon_arm64(m2.group(1)) if m2 else None
        mem_slot = _extract_arm64_slot(ops[2])
        if mem_slot:
            base, off = mem_slot
            for idx, reg in enumerate((r1, r2)):
                sname = _slot_name(base, off + idx * 8)
                if sname in stale:
                    findings.append(BinaryFinding("arm64", func_name, addr, sname, stale[sname], full_insn))
                if reg:
                    if sname in live:
                        live.add(reg)
                        stale.pop(reg, None)
                    else:
                        live.discard(reg)
                        stale.pop(reg, None)
        else:
            for m in _ARM64_REG_RE.finditer(ops[2]):
                r = _canon_arm64(m.group(1))
                if r in stale:
                    findings.append(BinaryFinding("arm64", func_name, addr, r, stale[r], full_insn))
            for reg in (r1, r2):
                if reg:
                    live.discard(reg)
                    stale.pop(reg, None)
        return findings

    # Single store: str xSrc, [base, #off]
    if mnem_l.startswith("str") and len(ops) >= 2:
        m_src = _ARM64_REG_RE.search(ops[0])
        src_reg = _canon_arm64(m_src.group(1)) if m_src else None
        dst_slot = _extract_arm64_slot(ops[1])
        read_locs = set()
        if src_reg:
            read_locs.add(src_reg)
        for m in _ARM64_REG_RE.finditer(ops[1]):
            r = _canon_arm64(m.group(1))
            if not (dst_slot and r == "x29"):
                read_locs.add(r)
        for loc in sorted(read_locs):
            if loc in stale:
                findings.append(BinaryFinding("arm64", func_name, addr, loc, stale[loc], full_insn))
        if dst_slot:
            sname = _slot_name(dst_slot[0], dst_slot[1])
            if src_reg and src_reg in live:
                live.add(sname)
                stale.pop(sname, None)
            else:
                live.discard(sname)
                stale.pop(sname, None)
        return findings

    # Load / move / arithmetic instructions: dst is ops[0], sources are ops[1:].
    m_dst = _ARM64_REG_RE.search(ops[0])
    dst_reg = _canon_arm64(m_dst.group(1)) if m_dst else None
    read_locs = set()
    src_slot_name: str | None = None
    for op in ops[1:]:
        slot = _extract_arm64_slot(op)
        if slot:
            src_slot_name = _slot_name(slot[0], slot[1])
            read_locs.add(src_slot_name)
        else:
            for m in _ARM64_REG_RE.finditer(op):
                read_locs.add(_canon_arm64(m.group(1)))

    for loc in sorted(read_locs):
        if loc in stale:
            findings.append(BinaryFinding("arm64", func_name, addr, loc, stale[loc], full_insn))

    if dst_reg:
        # Propagate TLS taint ONLY on stack-slot reload or mov/add/sub from a live TLS reg,
        # NEVER on a field dereference like ldr x20, [x19, #16].
        if src_slot_name and src_slot_name in live and mnem_l.startswith("ldr"):
            live.add(dst_reg)
            stale.pop(dst_reg, None)
        elif mnem_l.startswith(("mov", "add", "sub")) and any(loc in live for loc in read_locs):
            live.add(dst_reg)
            stale.pop(dst_reg, None)
        elif mnem_l.startswith(("mov", "ldr", "adr", "eor", "orr")):
            live.discard(dst_reg)
            stale.pop(dst_reg, None)

    return findings


def _analyze_function(
    arch: str,
    func_name: str,
    insns: list[tuple[str, str, str]],
    switch_patterns: Sequence[str],
    tls_call_patterns: Sequence[str],
) -> list[BinaryFinding]:
    """Run fixed-point basic-block worklist analysis over one function."""
    blocks, succs = _build_cfg(arch, insns)
    if not blocks:
        return []

    in_live: dict[int, set[str]] = {bid: set() for bid in range(len(blocks))}
    in_stale: dict[int, dict[str, str]] = {bid: {} for bid in range(len(blocks))}
    visited: set[int] = {0}
    queue: collections.deque[int] = collections.deque([0])
    step_fn = _step_x64 if arch == "x86-64" else _step_arm64

    while queue:
        bid = queue.popleft()
        live = set(in_live[bid])
        stale = dict(in_stale[bid])
        start, end = blocks[bid]
        for idx in range(start, end):
            addr, mnem, rest = insns[idx]
            step_fn(func_name, addr, mnem, rest, live, stale, switch_patterns, tls_call_patterns)

        for nxt in succs[bid]:
            changed = nxt not in visited
            visited.add(nxt)
            if not live.issubset(in_live[nxt]):
                in_live[nxt].update(live)
                changed = True
            for loc, sw in stale.items():
                if loc not in in_stale[nxt]:
                    in_stale[nxt][loc] = sw
                    changed = True
            if changed and nxt not in queue:
                queue.append(nxt)

    # Final pass at fixed point collects deduplicated findings in address order.
    seen: set[tuple[str, str]] = set()
    findings: list[BinaryFinding] = []
    for bid in sorted(visited):
        live = set(in_live[bid])
        stale = dict(in_stale[bid])
        start, end = blocks[bid]
        for idx in range(start, end):
            addr, mnem, rest = insns[idx]
            for f in step_fn(func_name, addr, mnem, rest, live, stale, switch_patterns, tls_call_patterns):
                key = (f.address, f.location)
                if key not in seen:
                    seen.add(key)
                    findings.append(f)

    return findings


def scan_disassembly(
    disasm: str,
    arch: str,
    switch_patterns: Sequence[str] = DEFAULT_SWITCH_PATTERNS,
    tls_call_patterns: Sequence[str] = DEFAULT_TLS_CALL_PATTERNS,
    allowlist: frozenset[str] = DEFAULT_ALLOWLIST,
) -> list[BinaryFinding]:
    """Scan objdump/llvm-objdump disassembly text for stale TLS values across switches."""
    arch_norm = arch.lower()
    if arch_norm in ("x86_64", "x86-64", "amd64", "x64"):
        arch_norm = "x86-64"
    elif arch_norm in ("arm64", "aarch64"):
        arch_norm = "arm64"
    else:
        raise ValueError(f"unsupported architecture: {arch}")

    findings: list[BinaryFinding] = []
    cur_func = ""
    cur_insns: list[tuple[str, str, str]] = []

    def flush() -> None:
        if not cur_func or not cur_insns:
            return
        if cur_func in allowlist or _strip_macho_prefix(cur_func) in allowlist:
            return
        findings.extend(_analyze_function(arch_norm, cur_func, cur_insns, switch_patterns, tls_call_patterns))

    for line in disasm.splitlines():
        m_fn = _FUNC_HEADER_RE.match(line)
        if m_fn:
            flush()
            cur_func = m_fn.group(1)
            cur_insns = []
            continue
        if not cur_func:
            continue
        m_rel = _RELOC_LINE_RE.match(line)
        if m_rel and cur_insns:
            prev_addr, prev_mnem, prev_rest = cur_insns[-1]
            cur_insns[-1] = (prev_addr, prev_mnem, f"{prev_rest} # reloc:{m_rel.group(1)}")
            continue
        m_in = _INSN_LINE_RE.match(line)
        if m_in:
            cur_insns.append((m_in.group(1), m_in.group(2), m_in.group(3)))

    flush()
    return findings


def disassemble_binary(binary_path: pathlib.Path) -> tuple[str, str]:
    """Run llvm-objdump or objdump (-dr) on binary_path and detect architecture."""
    tool = shutil.which("llvm-objdump") or shutil.which("objdump")
    if not tool:
        raise RuntimeError("neither llvm-objdump nor objdump found in PATH")
    proc = subprocess.run([tool, "-dr", str(binary_path)], capture_output=True, text=True, check=True)
    header = proc.stdout[:4096].lower()
    if "aarch64" in header or "arm64" in header:
        arch = "arm64"
    elif "x86-64" in header or "x86_64" in header or "i386:x86-64" in header:
        arch = "x86-64"
    else:
        raise RuntimeError(f"unable to detect x86-64 or arm64 architecture from {tool} output for {binary_path}")
    return arch, proc.stdout


def _is_stacktasks_archive(disasm: str) -> bool:
    """Return True if a std-archive disassembly was compiled for StackTasks (RtMode.Program).

    In RtMode.Program, emit_current_tid (compiler/llvm/llvm_rt_glue.blood) loads
    @__blood_tls_tid and selects between the task id and the slot address using
    a compare/select instruction. In RtMode.Stackless, mutex_self_tid only
    returns &@__blood_tls_tid with no compare or conditional select.
    """
    in_self_tid = False
    for line in disasm.splitlines():
        m_fn = _FUNC_HEADER_RE.match(line)
        if m_fn:
            if in_self_tid:
                return False
            name = m_fn.group(1)
            in_self_tid = "mutex_self_tid" in name
            continue
        if not in_self_tid:
            continue
        m_in = _INSN_LINE_RE.match(line)
        if m_in:
            ml = m_in.group(2).lower()
            if ml.startswith(("cmp", "test", "cmov", "csel", "cbz", "cbnz", "je", "jne")):
                return True
    return False


def discover_binaries(target: pathlib.Path) -> tuple[list[pathlib.Path], bool]:
    """Return (artifact_paths, is_std_store) for a binary file or std-store directory."""
    if target.is_file():
        return [target], False
    if not target.is_dir():
        raise FileNotFoundError(f"binary target does not exist: {target}")
    found = sorted(target.rglob("libblood_std-*.a"))
    if not found:
        raise RuntimeError(f"no libblood_std-*.a archives found under {target}")
    return found, True


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Scan x86-64/arm64 binaries for stale TLS across switches.")
    parser.add_argument(
        "binaries",
        nargs="*",
        type=pathlib.Path,
        help="Compiled ELF/Mach-O binary, .a archive, or std-store directory",
    )
    parser.add_argument("--disasm", type=pathlib.Path, help="Pre-disassembled text file")
    parser.add_argument("--arch", choices=("x86-64", "arm64"), help="Architecture (required with --disasm)")
    parser.add_argument("--allow", action="append", default=[], help="Allowlist function name")
    args = parser.parse_args(argv)

    allowlist = DEFAULT_ALLOWLIST | frozenset(args.allow)
    if args.disasm is not None:
        if not args.arch:
            parser.error("--arch is required when using --disasm")
        findings = scan_disassembly(args.disasm.read_text(encoding="utf-8"), arch=args.arch, allowlist=allowlist)
        for item in findings:
            print(item.format())
        if findings:
            print(f"stask-check binary ({args.arch}): {len(findings)} finding(s)", file=sys.stderr)
            return 1
        print(f"stask-check binary ({args.arch}): ok (0 findings)")
        return 0

    if not args.binaries:
        parser.error("provide at least one binary/std-store path or --disasm")

    total_findings: list[tuple[pathlib.Path, BinaryFinding]] = []
    arches: set[str] = set()
    scanned = 0
    skipped_stackless = 0
    for target in args.binaries:
        files, is_std_store = discover_binaries(target)
        store_scanned = 0
        for path in files:
            arch, disasm = disassemble_binary(path)
            if is_std_store and not _is_stacktasks_archive(disasm):
                skipped_stackless += 1
                continue
            arches.add(arch)
            scanned += 1
            store_scanned += 1
            for f in scan_disassembly(disasm, arch=arch, allowlist=allowlist):
                total_findings.append((path, f))
        if is_std_store and store_scanned == 0:
            raise RuntimeError(f"no StackTasks (RtMode.Program) libblood_std-*.a archive found under {target}")

    for path, item in total_findings:
        print(f"{path.name}: {item.format()}")
    arch_label = ",".join(sorted(arches))
    skip_note = f", skipped {skipped_stackless} stackless" if skipped_stackless else ""
    if total_findings:
        print(
            f"stask-check binary ({arch_label}, {scanned} file(s){skip_note}): {len(total_findings)} finding(s)",
            file=sys.stderr,
        )
        return 1
    print(f"stask-check binary ({arch_label}, {scanned} file(s){skip_note}): ok (0 findings)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
