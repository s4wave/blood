# Linux-to-Windows x64 Cross-Link Kit

Builds a synthetic MSVC-named `LIB` directory on Linux so `blood build --target windows-x64` links clean `x86_64-pc-windows-msvc` PE executables without Visual Studio, a Windows SDK, or runtime MinGW DLL dependencies.

## Prerequisites

- `blood`
- `clang` (16+) and `lld-link`
- MinGW-w64 import libraries and headers (`mingw-w64-x86-64-dev` and `mingw-w64-common` on Debian/Ubuntu, or `mingw-w64-crt` and `mingw-w64-headers` on Arch)
- `objdump` (from `binutils`) or `llvm-objdump`

Both `link-libs.sh` and `windows-cc.sh` search `/usr/x86_64-w64-mingw32/{lib,include}` first and then fall back to `${XDG_DATA_HOME:-$HOME/.local/share}/mingw-w64/usr/x86_64-w64-mingw32/{lib,include}`. On Debian/Ubuntu hosts without root access, unpack the packages into user space once:

```sh
mkdir -p "${XDG_DATA_HOME:-$HOME/.local/share}/mingw-w64" && (
  tmp="$(mktemp -d)" && trap 'rm -rf "$tmp"' EXIT && cd "$tmp"
  apt-get download mingw-w64-x86-64-dev mingw-w64-common
  for pkg in *.deb; do dpkg-deb -x "$pkg" "${XDG_DATA_HOME:-$HOME/.local/share}/mingw-w64"; done
)
```

Set `MINGW_LIB` or `MINGW_INCLUDE` to override auto-discovery with a custom directory. When building external packages with C FFI against a user-space Debian/Ubuntu unpack, set `INCLUDE` to the resolved header directory (`${XDG_DATA_HOME:-$HOME/.local/share}/mingw-w64/usr/share/mingw-w64/include`), since `usr/x86_64-w64-mingw32/include` contains symlinks into `usr/share/mingw-w64/include`.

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

`link-libs.sh` copies `kernel32`, `synchronization`, `bcrypt`, `ws2_32`, and `ucrt` (plus `iphlpapi` and `advapi32` when present, and any extra library names passed as arguments or via `EXTRA_LIBS`), compiles `startup.c` and `stack_probe.s` (`__chkstk` and `___chkstk_ms`) with `ucrt_math.def` into `msvcrt.lib`, and creates empty `legacy_stdio_definitions.lib`, `vcruntime.lib`, and `oldnames.lib` stubs. Set `MINGW_LIB` if the MinGW-w64 `lib*.a` archives live outside `/usr/x86_64-w64-mingw32/lib` and `${XDG_DATA_HOME:-$HOME/.local/share}/mingw-w64/usr/x86_64-w64-mingw32/lib`.

`check-imports.sh` verifies that each PE binary imports only Windows system DLLs. Pass `--allow DLL` or `ALLOW_DLLS="..."` to permit additional Windows system DLLs (such as `iphlpapi.dll`, `advapi32.dll`, or `user32.dll`). Non-system runtime DLLs (MinGW, MSYS, `libgcc`, `libwinpthread`, `ucrtbase`) are always rejected.

Run `tools/windows-cross/test.sh` to execute the self-tests.
