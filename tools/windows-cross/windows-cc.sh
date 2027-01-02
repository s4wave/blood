#!/usr/bin/env bash
set -euo pipefail

# Clang wrapper for BLOOD_CC when cross-compiling Blood packages with C FFI
# sources to x86_64-pc-windows-msvc on Linux using MinGW-w64 headers.
#
# When compiling C sources (-c with a .c input), switches the Clang target to
# x86_64-w64-windows-gnu (same x64 COFF ABI) with UCRT and MinGW-w64 headers.
# All other invocations (LLVM IR compilation, lld-link linking, probes) are
# forwarded to clang unchanged.
#
# Environment:
#   CLANG           Path to clang (default: clang)
#   MINGW_INCLUDE   Directory containing MinGW-w64 C/Win32 headers
#                   (default: /usr/x86_64-w64-mingw32/include, or
#                   ${XDG_DATA_HOME:-$HOME/.local/share}/mingw-w64/usr/x86_64-w64-mingw32/include)
#   EXTRA_INCLUDES  Optional colon-separated extra -isystem include directories

clang_bin="${CLANG:-clang}"
system_mingw_include="/usr/x86_64-w64-mingw32/include"
user_mingw_include="${XDG_DATA_HOME:-$HOME/.local/share}/mingw-w64/usr/x86_64-w64-mingw32/include"

if [ -n "${MINGW_INCLUDE:-}" ]; then
    mingw_include="$MINGW_INCLUDE"
elif [ -d "$system_mingw_include" ]; then
    mingw_include="$system_mingw_include"
elif [ -d "$user_mingw_include" ]; then
    mingw_include="$user_mingw_include"
else
    mingw_include="$system_mingw_include"
fi

has_c_flag=0
has_c_source=0
has_win_msvc=0
for arg in "$@"; do
    case "$arg" in
        -c|-E) has_c_flag=1 ;;
        *.c) has_c_source=1 ;;
        --target=x86_64-pc-windows-msvc) has_win_msvc=1 ;;
    esac
done

if [ "$has_c_flag" = 1 ] && [ "$has_c_source" = 1 ] && [ "$has_win_msvc" = 1 ]; then
    extra=(-D_UCRT -DWIN32_LEAN_AND_MEAN)
    if [ -d "$mingw_include" ]; then
        extra+=(-isystem "$mingw_include")
    fi
    if [ -n "${EXTRA_INCLUDES:-}" ]; then
        IFS=':' read -r -a extra_dirs <<< "$EXTRA_INCLUDES"
        for dir in "${extra_dirs[@]}"; do
            [ -n "$dir" ] && extra+=(-isystem "$dir")
        done
    fi
    args=()
    for arg in "$@"; do
        case "$arg" in
            --target=x86_64-pc-windows-msvc)
                args+=(--target=x86_64-w64-windows-gnu)
                ;;
            -fms-runtime-lib=*)
                ;;
            *)
                args+=("$arg")
                ;;
        esac
    done
    exec "$clang_bin" "${extra[@]}" "${args[@]}"
fi

exec "$clang_bin" "$@"
