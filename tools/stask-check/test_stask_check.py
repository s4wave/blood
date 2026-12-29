#!/usr/bin/env python3
"""Deterministic self-tests for tools/stask-check source and binary scanners."""

from __future__ import annotations

import pathlib
import tempfile
import unittest

import check_binary
import check_source


class SourceScannerTests(unittest.TestCase):
    def test_detects_stale_rt_tls_addr_across_jobsys_run(self) -> None:
        src = """
        fn buggy_once(hook_fn: u64, at: u64) {
            let tls: u64 = rt_tls_addr<RtTls>();
            provide { JobSys } { JobSys.run(hook_fn, at) };
            let trap: u64 = rt_load_u64(tls, TLS_JOB_TRAP_CODE);
        }
        """
        findings = check_source.scan_cached_tls_text("std/rt/sample.blood", src)
        self.assertEqual(len(findings), 1)
        self.assertEqual(findings[0].kind, "stale-tls-local")
        self.assertEqual(findings[0].function, "buggy_once")
        self.assertIn("tls", findings[0].message)
        self.assertIn("JobSys.run", findings[0].message)

    def test_detects_stale_rt_tls_addr_across_rt_try_run_masked(self) -> None:
        src = """
        fn pool_rescue_start_commit(hook_fn: u64, at: u64) {
            let tls: u64 = rt_tls_addr<RtTls>();
            let _ = rt_try_run_masked(hook_fn, at);
            rt_store_u64(tls, TLS_PENDING_BOX, 0u64);
        }
        """
        findings = check_source.scan_cached_tls_text("std/rt/sync.blood", src)
        self.assertEqual(len(findings), 1)
        self.assertIn("rt_try_run_masked", findings[0].message)

    def test_detects_self_reassignment_reading_stale_tls(self) -> None:
        src = """
        fn self_reassign(hook_fn: u64, at: u64) {
            let mut tls: u64 = rt_tls_addr<RtTls>();
            provide { JobSys } { JobSys.run(hook_fn, at) };
            tls = tls + 8u64;
        }
        """
        findings = check_source.scan_cached_tls_text("std/rt/self.blood", src)
        self.assertEqual(len(findings), 1)
        self.assertEqual(findings[0].kind, "stale-tls-local")
        self.assertIn("tls", findings[0].message)

    def test_passes_when_tls_is_reloaded_after_switch(self) -> None:
        src = """
        fn clean_once(hook_fn: u64, at: u64) {
            let mut tls: u64 = rt_tls_addr<RtTls>();
            let prev: u64 = rt_load_u64(tls, TLS_PENDING_BOX);
            provide { JobSys } { JobSys.run(hook_fn, at) };
            tls = rt_tls_addr<RtTls>();
            let _ = std.u64.black_box(prev);
            let trap: u64 = rt_load_u64(tls, TLS_JOB_TRAP_CODE);
            rt_store_u64(tls, TLS_PENDING_BOX, prev);
        }
        """
        findings = check_source.scan_cached_tls_text("std/rt/clean.blood", src)
        self.assertEqual(findings, [])

    def test_detects_raw_llvm_threadlocal_call_but_ignores_declare(self) -> None:
        src = """
        fn emit_header() {
            emit("declare ptr @llvm.threadlocal.address.p0(ptr)");
        }
        fn emit_drop_drain() {
            emit("  %tls = call ptr @llvm.threadlocal.address.p0(ptr @__blood_tls)");
        }
        """
        findings = check_source.scan_raw_llvm_tls_text("compiler/llvm/runtime.blood", src)
        self.assertEqual(len(findings), 1)
        self.assertEqual(findings[0].kind, "raw-llvm-threadlocal")
        self.assertEqual(findings[0].function, "emit_drop_drain")

    def test_excludes_test_files_by_default(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            rt_dir = root / "std" / "rt"
            llvm_dir = root / "compiler" / "llvm"
            rt_dir.mkdir(parents=True)
            llvm_dir.mkdir(parents=True)
            (rt_dir / "sample_tests.blood").write_text(
                "fn t() {\n    let tls = rt_tls_addr<RtTls>();\n    JobSys.run(0, 0);\n    rt_load_u64(tls, 0);\n}\n",
                encoding="utf-8",
            )
            (llvm_dir / "ir_tests.blood").write_text(
                'fn t() { emit("%p = call ptr @llvm.threadlocal.address.p0(ptr @x)"); }\n',
                encoding="utf-8",
            )
            self.assertEqual(check_source.scan_repo(root, include_tests=False), [])
            self.assertEqual(len(check_source.scan_repo(root, include_tests=True)), 2)

    def test_allows_explicitly_allowlisted_pinned_routine(self) -> None:
        src = """
        fn rt_tls_addr_call() {
            emit("  %tls = call ptr @llvm.threadlocal.address.p0(ptr @__blood_tls)");
        }
        """
        findings = check_source.scan_raw_llvm_tls_text("compiler/llvm/runtime.blood", src)
        self.assertEqual(findings, [])


class BinaryScannerTests(unittest.TestCase):
    def test_x64_detects_callee_saved_fs_tls_across_switch(self) -> None:
        disasm = """
0000000000001000 <bad_x64_worker>:
    1000: 64 48 8b 1c 25 00 00 00 00  movq %fs:0x0, %rbx
    1009: e8 00 00 00 00              callq 2000 <blood_task_switch>
    100e: 48 8b 43 10                 movq 0x10(%rbx), %rax
    1012: c3                          retq
"""
        findings = check_binary.scan_disassembly(disasm, arch="x86-64")
        self.assertEqual(len(findings), 1)
        self.assertEqual(findings[0].arch, "x86-64")
        self.assertEqual(findings[0].function, "bad_x64_worker")
        self.assertEqual(findings[0].location, "rbx")
        self.assertEqual(findings[0].switch_call, "blood_task_switch")

    def test_x64_detects_macos_gs_tls_and_intel_syntax(self) -> None:
        disasm = """
0000000000001040 <bad_x64_gs_intel>:
    1040: 65 48 8b 1c 25 00 00 00 00  mov rbx, qword ptr gs:[0]
    1049: e8 00 00 00 00              call 2000 <blood_task_switch>
    104e: 48 8b 43 10                 mov rax, qword ptr [rbx + 0x10]
    1052: c3                          ret
"""
        findings = check_binary.scan_disassembly(disasm, arch="x86-64")
        self.assertEqual(len(findings), 1)
        self.assertEqual(findings[0].location, "rbx")

    def test_x64_detects_zero_offset_stack_spill_across_switch(self) -> None:
        disasm = """
0000000000001100 <bad_x64_zero_spill>:
    1100: e8 00 00 00 00              callq 3000 <__tls_get_addr@PLT>
    1105: 48 89 04 24                 movq %rax, (%rsp)
    1109: e8 00 00 00 00              callq 2000 <JobSys_run>
    110e: 48 8b 04 24                 movq (%rsp), %rax
    1112: c3                          retq
"""
        findings = check_binary.scan_disassembly(disasm, arch="x86-64")
        self.assertEqual(len(findings), 1)
        self.assertEqual(findings[0].location, "slot(rsp:0)")
        self.assertEqual(findings[0].switch_call, "JobSys")

    def test_x64_save_field_reload_tls_restore_field_has_zero_false_positives(self) -> None:
        disasm = """
0000000000001200 <fixed_x64_save_restore>:
    1200: 64 48 8b 1c 25 00 00 00 00  movq %fs:0x0, %rbx
    1209: 4c 8b 63 10                 movq 0x10(%rbx), %r12
    120d: e8 00 00 00 00              callq 2000 <JobSys_run>
    1212: e8 00 00 00 00              callq 3100 <rt_tls_addr_call>
    1217: 4c 89 60 10                 movq %r12, 0x10(%rax)
    121b: c3                          retq
"""
        findings = check_binary.scan_disassembly(disasm, arch="x86-64")
        self.assertEqual(findings, [])

    def test_macho_underscore_prefix_allowlist(self) -> None:
        disasm = """
0000000000001300 <_blood_task_switch>:
    1300: d53bd053  mrs x19, tpidr_el0
    1304: 94000010  bl 1344 <_blood_task_switch>
    1308: f9400a60  ldr x0, [x19, #16]
    130c: d65f03c0  ret
"""
        findings = check_binary.scan_disassembly(disasm, arch="arm64")
        self.assertEqual(findings, [])

    def test_arm64_detects_tpidr_el0_across_switch(self) -> None:
        disasm = """
0000000000002000 <bad_arm64_worker>:
    2000: d53bd053  mrs x19, tpidr_el0
    2004: 94000010  bl 2044 <blood_task_switch>
    2008: f9400a60  ldr x0, [x19, #16]
    200c: d65f03c0  ret
"""
        findings = check_binary.scan_disassembly(disasm, arch="arm64")
        self.assertEqual(len(findings), 1)
        self.assertEqual(findings[0].arch, "arm64")
        self.assertEqual(findings[0].location, "x19")

    def test_arm64_save_field_reload_tls_restore_field_has_zero_false_positives(self) -> None:
        disasm = """
0000000000002080 <fixed_arm64_save_restore>:
    2080: d53bd053  mrs x19, tpidr_el0
    2084: f9400a74  ldr x20, [x19, #16]
    2088: 94000010  bl 20c8 <JobSys_run>
    208c: 94000020  bl 2100 <_rt_tls_addr_call>
    2090: f9000814  str x20, [x0, #16]
    2094: d65f03c0  ret
"""
        findings = check_binary.scan_disassembly(disasm, arch="arm64")
        self.assertEqual(findings, [])

    def test_arm64_zero_offset_sp_and_stp_ldp_spill_detection(self) -> None:
        disasm = """
0000000000002100 <bad_arm64_stp_ldp>:
    2100: 94000020  bl 2180 <_tlv_get_addr>
    2104: a90057e0  stp x0, x21, [sp]
    2108: 94000010  bl 2148 <JobSys_run>
    210c: a94057e0  ldp x0, x21, [sp]
    2110: d65f03c0  ret
"""
        findings = check_binary.scan_disassembly(disasm, arch="arm64")
        self.assertEqual(len(findings), 1)
        self.assertEqual(findings[0].location, "slot(sp:0)")

    def test_arm64_detects_loop_carried_stale_tls(self) -> None:
        disasm = """
0000000000002200 <bad_arm64_loop>:
    2200: d53bd053  mrs x19, tpidr_el0
    2204: f9400a60  ldr x0, [x19, #16]
    2208: 94000010  bl 2248 <blood_task_switch>
    220c: b4ffffc0  cbz x0, 2204 <bad_arm64_loop+0x4>
    2210: d65f03c0  ret
"""
        findings = check_binary.scan_disassembly(disasm, arch="arm64")
        self.assertEqual(len(findings), 1)
        self.assertEqual(findings[0].address, "2204")
        self.assertEqual(findings[0].location, "x19")

    def test_arm64_detects_stale_tls_across_if_else_branch_join(self) -> None:
        disasm = """
0000000000002300 <bad_arm64_branch_join>:
    2300: d53bd053  mrs x19, tpidr_el0
    2304: 94000010  bl 2344 <blood_task_switch>
    2308: b4000060  cbz x0, 2314 <bad_arm64_branch_join+0x14>
    230c: d53bd053  mrs x19, tpidr_el0
    2310: 14000001  b 2314 <bad_arm64_branch_join+0x14>
    2314: f9400a60  ldr x1, [x19, #16]
    2318: d65f03c0  ret
"""
        findings = check_binary.scan_disassembly(disasm, arch="arm64")
        self.assertEqual(len(findings), 1)
        self.assertEqual(findings[0].address, "2314")
        self.assertEqual(findings[0].location, "x19")


if __name__ == "__main__":
    unittest.main(verbosity=2)
