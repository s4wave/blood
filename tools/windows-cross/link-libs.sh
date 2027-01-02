#!/usr/bin/env bash
set -euo pipefail

# Build a synthetic MSVC-named LIB directory for linking x86_64-pc-windows-msvc
# Blood executables on Linux using MinGW-w64 import libraries, clang, and lld-link.
#
# Usage: link-libs.sh OUT_DIR [EXTRA_LIB...]
# Environment:
#   MINGW_LIB   Directory containing MinGW-w64 lib*.a archives
#               (default: /usr/x86_64-w64-mingw32/lib, or
#               ${XDG_DATA_HOME:-$HOME/.local/share}/mingw-w64/usr/x86_64-w64-mingw32/lib)
#   EXTRA_LIBS  Optional space-separated extra MinGW-w64 library names to copy
#               (e.g. "user32 shell32")
#   CLANG       Path to clang (default: clang)
#   LLD_LINK    Path to lld-link (default: lld-link)

out="${1:?usage: link-libs.sh OUT_DIR [EXTRA_LIB...]}"
shift

source_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
system_mingw_lib="/usr/x86_64-w64-mingw32/lib"
user_mingw_root="${XDG_DATA_HOME:-$HOME/.local/share}/mingw-w64"
user_mingw_lib="$user_mingw_root/usr/x86_64-w64-mingw32/lib"
clang_bin="${CLANG:-clang}"
lld_link_bin="${LLD_LINK:-lld-link}"
compile=("$clang_bin" --driver-mode=cl --target=x86_64-pc-windows-msvc /nologo /O1 /Zl /c)

if [ -n "${MINGW_LIB:-}" ]; then
    mingw="$MINGW_LIB"
    if [ ! -f "$mingw/libucrt.a" ]; then
        echo "error: MinGW-w64 import libraries not found in $mingw (expected libucrt.a)" >&2
        exit 1
    fi
elif [ -f "$system_mingw_lib/libucrt.a" ]; then
    mingw="$system_mingw_lib"
elif [ -f "$user_mingw_lib/libucrt.a" ]; then
    mingw="$user_mingw_lib"
else
    echo "error: MinGW-w64 import libraries not found (expected libucrt.a in $system_mingw_lib or $user_mingw_lib)" >&2
    echo "hint: set MINGW_LIB=/path/to/mingw/lib, install mingw-w64-x86-64-dev, or unpack it into $user_mingw_root" >&2
    exit 1
fi

mkdir -p "$out"

# Required Windows system import libraries referenced by Blood's link policy.
for name in kernel32 synchronization bcrypt ws2_32 ucrt; do
    if [ ! -f "$mingw/lib$name.a" ]; then
        echo "error: missing required MinGW-w64 import library $mingw/lib$name.a" >&2
        exit 1
    fi
    cp "$mingw/lib$name.a" "$out/$name.lib"
done

# Common optional Windows system import libraries copied when present.
for name in iphlpapi advapi32; do
    if [ -f "$mingw/lib$name.a" ]; then
        cp "$mingw/lib$name.a" "$out/$name.lib"
    fi
done

# Caller-requested extra Windows system import libraries (must exist).
extra_libs=()
if [ -n "${EXTRA_LIBS:-}" ]; then
    read -r -a extra_libs <<< "$EXTRA_LIBS"
fi
for name in "${extra_libs[@]}" "$@"; do
    name="${name%.lib}"
    name="${name%.a}"
    name="${name#lib}"
    if [ ! -f "$mingw/lib$name.a" ]; then
        echo "error: missing requested MinGW-w64 import library $mingw/lib$name.a" >&2
        exit 1
    fi
    cp "$mingw/lib$name.a" "$out/$name.lib"
done

"${compile[@]}" "/Fo$out/startup.obj" -- "$source_dir/startup.c"
"$clang_bin" --target=x86_64-pc-windows-msvc -c "$source_dir/stack_probe.s" -o "$out/stack_probe.obj"
"$lld_link_bin" /lib /machine:x64 "/def:$source_dir/ucrt_math.def" "/out:$out/ucrt_math.lib"
"$lld_link_bin" /lib "/out:$out/msvcrt.lib" "$out/startup.obj" "$out/stack_probe.obj" "$out/ucrt_math.lib"

printf 'static int unused;\n' > "$out/empty.c"
"${compile[@]}" "/Fo$out/empty.obj" -- "$out/empty.c"
for name in legacy_stdio_definitions vcruntime oldnames; do
    "$lld_link_bin" /lib "/out:$out/$name.lib" "$out/empty.obj"
done
rm -f "$out/empty.c" "$out/empty.obj"
