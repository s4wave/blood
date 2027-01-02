#!/usr/bin/env bash
set -euo pipefail

dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
check="$dir/check-imports.sh"

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

mock_objdump="$tmp/mock-objdump"
cat > "$mock_objdump" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
[ "${1:-}" = "-p" ] || exit 2
cat "$2"
EOF
chmod +x "$mock_objdump"

make_fixture() {
    local path="$1"
    shift
    : > "$path"
    local dll
    for dll in "$@"; do
        printf '\tDLL Name: %s\n' "$dll" >> "$path"
    done
}

expect_pass() {
    local name="$1"
    shift
    if ! "$@" >/dev/null 2>&1; then
        echo "FAIL ($name): expected success" >&2
        exit 1
    fi
    echo "PASS: $name"
}

expect_fail() {
    local name="$1"
    shift
    if "$@" >/dev/null 2>&1; then
        echo "FAIL ($name): expected failure" >&2
        exit 1
    fi
    echo "PASS: $name"
}

# 1. Valid default Windows system DLLs.
make_fixture "$tmp/valid.exe" \
    KERNEL32.dll \
    WS2_32.dll \
    bcrypt.dll \
    api-ms-win-crt-runtime-l1-1-0.dll \
    api-ms-win-crt-math-l1-1-0.dll \
    api-ms-win-core-synch-l1-2-0.dll
expect_pass "default system DLLs" env OBJDUMP="$mock_objdump" "$check" "$tmp/valid.exe"

# 2. Reject MinGW / MSYS / libgcc / libwinpthread / ucrtbase / unknown DLLs.
for bad_dll in libwinpthread-1.dll libgcc_s_seh-1.dll msys-2.0.dll ucrtbase.dll custom_runtime.dll; do
    make_fixture "$tmp/bad.exe" KERNEL32.dll "$bad_dll"
    expect_fail "reject $bad_dll" env OBJDUMP="$mock_objdump" "$check" "$tmp/bad.exe"
done

# 3. Reject empty import table.
: > "$tmp/empty.exe"
expect_fail "reject empty imports" env OBJDUMP="$mock_objdump" "$check" "$tmp/empty.exe"

# 4. Extended Windows system DLLs require explicit --allow or ALLOW_DLLS.
make_fixture "$tmp/net.exe" KERNEL32.dll WS2_32.dll IPHLPAPI.DLL ADVAPI32.dll USER32.dll
expect_fail "reject extended system DLLs without --allow" env OBJDUMP="$mock_objdump" "$check" "$tmp/net.exe"
expect_pass "accept extended system DLLs with --allow" \
    env OBJDUMP="$mock_objdump" "$check" --allow iphlpapi.dll --allow advapi32 --allow user32.dll "$tmp/net.exe"
expect_pass "accept extended system DLLs with ALLOW_DLLS" \
    env OBJDUMP="$mock_objdump" ALLOW_DLLS="iphlpapi.dll,advapi32.dll user32.dll" "$check" "$tmp/net.exe"

# 5. Forbidden runtime DLLs are rejected even when passed to --allow or ALLOW_DLLS.
make_fixture "$tmp/mingw.exe" KERNEL32.dll libwinpthread-1.dll
expect_fail "refuse --allow for libwinpthread-1.dll" \
    env OBJDUMP="$mock_objdump" "$check" --allow libwinpthread-1.dll "$tmp/mingw.exe"
expect_fail "refuse ALLOW_DLLS for libwinpthread-1.dll" \
    env OBJDUMP="$mock_objdump" ALLOW_DLLS="libwinpthread-1.dll" "$check" "$tmp/mingw.exe"

echo "all windows-cross self-tests passed"
