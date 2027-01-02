# Linux-to-Windows x64 Cross-Link Kit

Builds a synthetic MSVC-named `LIB` directory on Linux so `blood build --target windows-x64` links clean `x86_64-pc-windows-msvc` PE executables without Visual Studio, a Windows SDK, or runtime MinGW DLL dependencies.

## Prerequisites

- `blood`
- `clang` (16+) and `lld-link`
- MinGW-w64 import libraries (`mingw-w64-x86-64-dev` on Debian/Ubuntu or `mingw-w64-crt` on Arch, typically under `/usr/x86_64-w64-mingw32/lib`)
- `objdump` (from `binutils`) or `llvm-objdump`

## Usage

Pure-Blood packages:

```sh
tools/windows-cross/link-libs.sh build/windows-libs
LIB="$PWD/build/windows-libs" blood build --release --opt 3 --lto thin \
  path/to/package --target windows-x64 -o build/app.exe
tools/windows-cross/check-imports.sh build/app.exe
```

Packages with C FFI sources can also set `BLOOD_CC` to `tools/windows-cross/windows-cc.sh` so C compilation uses MinGW-w64 headers (`MINGW_INCLUDE`, plus optional colon-separated `EXTRA_INCLUDES`) while LLVM IR compilation and `lld-link` linking stay on `x86_64-pc-windows-msvc`:

```sh
LIB="$PWD/build/windows-libs" \
BLOOD_CC="$PWD/tools/windows-cross/windows-cc.sh" \
  blood build --release --opt 3 --lto thin \
  path/to/package --target windows-x64 -o build/app.exe
```

`link-libs.sh` copies `kernel32`, `synchronization`, `bcrypt`, `ws2_32`, and `ucrt` (plus `iphlpapi` and `advapi32` when present, and any extra library names passed as arguments or via `EXTRA_LIBS`), compiles `startup.c` and `stack_probe.s` (`__chkstk` and `___chkstk_ms`) with `ucrt_math.def` into `msvcrt.lib`, and creates empty `legacy_stdio_definitions.lib`, `vcruntime.lib`, and `oldnames.lib` stubs. Set `MINGW_LIB` if the MinGW-w64 `lib*.a` archives live outside `/usr/x86_64-w64-mingw32/lib`.

`check-imports.sh` verifies that each PE binary imports only Windows system DLLs. Pass `--allow DLL` or `ALLOW_DLLS="..."` to permit additional Windows system DLLs (such as `iphlpapi.dll`, `advapi32.dll`, or `user32.dll`). Non-system runtime DLLs (MinGW, MSYS, `libgcc`, `libwinpthread`, `ucrtbase`) are always rejected.

Run `tools/windows-cross/test.sh` to execute the self-tests.
