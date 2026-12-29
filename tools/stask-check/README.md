# stask-check

Clean-room source and x86-64/arm64 binary scanners that detect cached TLS
addresses kept live across `StackTasks` migration or suspension points.

## Usage

Source scanner (scans `std/rt/` for cached `rt_tls_addr` locals across
suspension calls and `compiler/llvm/` for forbidden raw
`@llvm.threadlocal.address` emissions):

```sh
python3 tools/stask-check/check_source.py --repo .
```

Binary scanner (disassembles an ELF or Mach-O binary via `llvm-objdump` or
`objdump` and checks for TLS pointers in callee-saved registers or stack
slots used after a task-switch call):

```sh
python3 tools/stask-check/check_binary.py path/to/std-store
python3 tools/stask-check/check_binary.py path/to/binary
python3 tools/stask-check/check_binary.py --arch x86-64 --disasm dump.s
python3 tools/stask-check/check_binary.py --arch arm64 --disasm dump.s
```

Self-tests:

```sh
python3 -m unittest discover -s tools/stask-check -p 'test_*.py' -v
```
