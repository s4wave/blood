#!/bin/sh
# Unit test for tools/stask-check/symbolize.sh
set -eu

dir="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
script="$dir/symbolize.sh"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT INT TERM

fake_bin="$tmp/app"
printf 'bin' > "$fake_bin"

mock_sym="$tmp/mock-sym.sh"
cat > "$mock_sym" <<'EOF'
#!/bin/sh
case "$2" in
    0xdeadbeef) echo 'worker_loop' ;;
    0x1234abcd) echo 'channel_recv' ;;
    0x0) echo '??' ;;
    *) echo "$2" ;;
esac
EOF
chmod +x "$mock_sym"

in_file="$tmp/dump.txt"
cat > "$in_file" <<'EOF'
stask dump: width=4 started=4 active=2 parked=1 coarse_ms=999
  worker=0 task=0x1000 code=0xdeadbeef age_ms=12
stask stall: worker=1 task=0x2000 code=0x1234abcd stalled_ms=150
  worker=2 task=0x3000 code=0x0 age_ms=0
  worker=3 task=0x4000 code=0xbeef code=0xdeadbeef age_ms=1
EOF

want="$tmp/want.txt"
cat > "$want" <<'EOF'
stask dump: width=4 started=4 active=2 parked=1 coarse_ms=999
  worker=0 task=0x1000 code=0xdeadbeef (worker_loop) age_ms=12
stask stall: worker=1 task=0x2000 code=0x1234abcd (channel_recv) stalled_ms=150
  worker=2 task=0x3000 code=0x0 age_ms=0
  worker=3 task=0x4000 code=0xbeef code=0xdeadbeef (worker_loop) age_ms=1
EOF

got_stdin="$tmp/got_stdin.txt"
STASK_SYMBOLIZER="$mock_sym" sh "$script" "$fake_bin" < "$in_file" > "$got_stdin"
diff -u "$want" "$got_stdin"

got_file="$tmp/got_file.txt"
STASK_SYMBOLIZER="$mock_sym" sh "$script" "$fake_bin" "$in_file" > "$got_file"
diff -u "$want" "$got_file"

if STASK_SYMBOLIZER="$mock_sym" sh "$script" "$tmp/missing" < "$in_file" 2>/dev/null; then
    echo "expected nonzero exit for missing binary" >&2
    exit 1
fi

echo "ok: symbolize.sh"
