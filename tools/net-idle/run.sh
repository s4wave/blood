#!/bin/sh
# Runs the program $1 and prints its CPU time over ten idle seconds, its threads and its memory.
# Fails when it uses more than 1% of a CPU while idle, or does not answer.
set -eu
ulimit -n 21000
out=$(mktemp)
"$1" > "$out" 2>&1 &
pid=$!
trap 'kill $pid 2>/dev/null || true; rm -f "$out"' EXIT
cpu_ms() {
  if [ -r "/proc/$pid/stat" ]; then
    awk -v hz="$(getconf CLK_TCK)" '{ print int(($14 + $15) * 1000 / hz) }' "/proc/$pid/stat"
  else
    ps -o cputime= -p "$pid" | awk -F: '{ s = 0; for (i = 1; i <= NF; i++) s = s * 60 + $i; print int(s * 1000) }'
  fi
}
for _ in $(seq 600); do
  grep -Eq '^(idle|failed)' "$out" && break
  kill -0 "$pid"
  sleep 0.1
done
if ! grep -q '^idle' "$out" || grep -q '^failed' "$out"; then
  echo "the connections were not all made:"
  sort "$out" | uniq -c | sort -rn | head
  exit 1
fi
sleep 2
before=$(cpu_ms); sleep 10; after=$(cpu_ms)
if [ -r "/proc/$pid/status" ]; then threads=$(awk '/^Threads/ { print $2 }' "/proc/$pid/status"); else threads=$(($(ps -M -p "$pid" | wc -l) - 1)); fi
echo "idle for 10 s: $((after - before)) ms of CPU, $threads threads, $(($(ps -o rss= -p "$pid") / 1024)) MiB"
wait "$pid"
trap 'rm -f "$out"' EXIT
grep connections "$out"
[ $((after - before)) -le 100 ]
