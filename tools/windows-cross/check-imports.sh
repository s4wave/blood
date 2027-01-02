#!/usr/bin/env bash
set -euo pipefail

# Verify that cross-compiled Windows PE binaries import only Windows system DLLs.
#
# Usage: check-imports.sh [--allow DLL]... PROGRAM...
# Environment:
#   ALLOW_DLLS  Optional space- or comma-separated extra Windows system DLLs to
#               permit (e.g. "iphlpapi.dll advapi32.dll user32.dll")
#   OBJDUMP     Path to objdump or llvm-objdump (default: objdump)

usage() {
    echo "usage: check-imports.sh [--allow DLL]... PROGRAM..." >&2
    exit 2
}

allow_list=()
if [ -n "${ALLOW_DLLS:-}" ]; then
    normalized="${ALLOW_DLLS//,/ }"
    read -r -a allow_list <<< "$normalized"
fi

programs=()
while [ "$#" -gt 0 ]; do
    case "$1" in
        --allow)
            [ "$#" -ge 2 ] || usage
            allow_list+=("$2")
            shift 2
            ;;
        --allow=*)
            allow_list+=("${1#--allow=}")
            shift
            ;;
        -h|--help)
            usage
            ;;
        --)
            shift
            while [ "$#" -gt 0 ]; do
                programs+=("$1")
                shift
            done
            ;;
        -*)
            echo "error: unknown option: $1" >&2
            usage
            ;;
        *)
            programs+=("$1")
            shift
            ;;
    esac
done

[ "${#programs[@]}" -gt 0 ] || usage

objdump_bin="${OBJDUMP:-}"
if [ -z "$objdump_bin" ]; then
    if command -v objdump >/dev/null 2>&1; then
        objdump_bin="objdump"
    elif command -v llvm-objdump >/dev/null 2>&1; then
        objdump_bin="llvm-objdump"
    else
        echo "error: neither objdump nor llvm-objdump found on PATH" >&2
        exit 1
    fi
fi

# Non-system runtimes are always rejected even if listed in --allow / ALLOW_DLLS.
forbidden_re='^(libgcc.*|libstdc\+\+.*|libwinpthread.*|msys-.*|cygwin.*|.*mingw.*|.*zig.*|ucrtbase)\.dll$'
base_allowed_re='^(kernel32|ws2_32|bcrypt|api-ms-win-(core|crt)-[a-z0-9-]+)\.dll$'

extra_allowed=()
for dll in "${allow_list[@]}"; do
    dll_lc="$(printf '%s' "$dll" | tr '[:upper:]' '[:lower:]')"
    case "$dll_lc" in
        *.dll) ;;
        *) dll_lc="${dll_lc}.dll" ;;
    esac
    if [[ "$dll_lc" =~ $forbidden_re ]]; then
        echo "error: refusing to allow non-system runtime DLL: $dll" >&2
        exit 1
    fi
    extra_allowed+=("$dll_lc")
done

is_allowed() {
    local dll_lc
    dll_lc="$(printf '%s' "$1" | tr '[:upper:]' '[:lower:]')"
    if [[ "$dll_lc" =~ $forbidden_re ]]; then
        return 1
    fi
    if [[ "$dll_lc" =~ $base_allowed_re ]]; then
        return 0
    fi
    local allowed
    for allowed in "${extra_allowed[@]}"; do
        if [ "$dll_lc" = "$allowed" ]; then
            return 0
        fi
    done
    return 1
}

failed=0
for program in "${programs[@]}"; do
    if [ ! -f "$program" ]; then
        echo "error: file not found: $program" >&2
        failed=1
        continue
    fi
    imports="$("$objdump_bin" -p "$program" | sed -n 's/^[[:space:]]*DLL Name:[[:space:]]*//p')"
    if [ -z "$imports" ]; then
        echo "error: $program has no PE DLL imports" >&2
        failed=1
        continue
    fi

    unexpected=()
    while IFS= read -r dll; do
        [ -n "$dll" ] || continue
        if ! is_allowed "$dll"; then
            unexpected+=("$dll")
        fi
    done <<< "$imports"

    if [ "${#unexpected[@]}" -gt 0 ]; then
        echo "error: $program must import only Windows system DLLs, found: ${unexpected[*]}" >&2
        failed=1
        continue
    fi
    echo "ok: $program imports only Windows system DLLs"
done

exit "$failed"
