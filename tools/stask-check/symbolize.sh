#!/bin/sh
# Symbolize `code=0x...` addresses from dump_tasks() / SIGQUIT output.
# Usage: symbolize.sh <binary> [input-file|-]
set -eu

if [ "$#" -lt 1 ] || [ "$#" -gt 2 ]; then
    echo "usage: $0 <binary> [input-file|-]" >&2
    exit 2
fi

bin="$1"
if [ ! -f "$bin" ]; then
    echo "symbolize.sh: binary not found: $bin" >&2
    exit 1
fi

input="${2:--}"
if [ "$input" != "-" ] && [ ! -f "$input" ]; then
    echo "symbolize.sh: input not found: $input" >&2
    exit 1
fi

if [ -n "${STASK_SYMBOLIZER:-}" ]; then
    sym_tool="custom"
elif command -v llvm-symbolizer >/dev/null 2>&1; then
    sym_tool="llvm-symbolizer"
elif command -v addr2line >/dev/null 2>&1; then
    sym_tool="addr2line"
elif command -v atos >/dev/null 2>&1; then
    sym_tool="atos"
else
    echo "symbolize.sh: no symbolizer found (need llvm-symbolizer, addr2line, or atos)" >&2
    exit 1
fi

resolve_addr() {
    addr="$1"
    case "$sym_tool" in
        custom)
            out="$("$STASK_SYMBOLIZER" "$bin" "$addr" 2>/dev/null || true)"
            ;;
        llvm-symbolizer)
            out="$(llvm-symbolizer -e "$bin" -f -C --output-style=GNU "$addr" 2>/dev/null || true)"
            ;;
        addr2line)
            out="$(addr2line -f -C -e "$bin" "$addr" 2>/dev/null || true)"
            ;;
        atos)
            out="$(atos -o "$bin" "$addr" 2>/dev/null || true)"
            ;;
    esac
    first="$(printf '%s\n' "$out" | sed -n '1p')"
    case "$first" in
        ""|"??"|"??:0"|"$addr")
            printf ''
            ;;
        *)
            printf '%s' "$first"
            ;;
    esac
}

process_stream() {
    while IFS= read -r line || [ -n "$line" ]; do
        rest="$line"
        out_line=""
        while :; do
            case "$rest" in
                *code=0x*)
                    prefix="${rest%%code=0x*}"
                    after="${rest#*code=0x}"
                    hex=""
                    tail="$after"
                    while [ -n "$tail" ]; do
                        ch="$(printf '%s' "$tail" | cut -c1)"
                        case "$ch" in
                            [0-9a-fA-F])
                                hex="${hex}${ch}"
                                tail="${tail#?}"
                                ;;
                            *)
                                break
                                ;;
                        esac
                    done
                    if [ -n "$hex" ]; then
                        addr="0x${hex}"
                        sym="$(resolve_addr "$addr")"
                        if [ -n "$sym" ]; then
                            out_line="${out_line}${prefix}code=${addr} (${sym})"
                        else
                            out_line="${out_line}${prefix}code=${addr}"
                        fi
                    else
                        out_line="${out_line}${prefix}code=0x"
                    fi
                    rest="$tail"
                    ;;
                *)
                    out_line="${out_line}${rest}"
                    break
                    ;;
            esac
        done
        printf '%s\n' "$out_line"
    done
}

if [ "$input" = "-" ]; then
    process_stream
else
    process_stream < "$input"
fi
