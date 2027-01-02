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

# 6. MinGW-w64 path resolution in link-libs.sh and windows-cc.sh.
mock_clang="$tmp/mock-clang"
cat > "$mock_clang" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
for arg in "$@"; do
    case "$arg" in
        /Fo*) : > "${arg#/Fo}" ;;
    esac
done
prev=""
for arg in "$@"; do
    if [ "$prev" = "-o" ]; then
        : > "$arg"
    fi
    prev="$arg"
done
printf '%s\n' "$@"
EOF
chmod +x "$mock_clang"

mock_lld="$tmp/mock-lld-link"
cat > "$mock_lld" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
for arg in "$@"; do
    case "$arg" in
        /out:*) : > "${arg#/out:}" ;;
    esac
done
EOF
chmod +x "$mock_lld"

make_mock_mingw() {
    local root="$1"
    mkdir -p "$root/lib" "$root/include"
    local name
    for name in kernel32 synchronization bcrypt ws2_32 ucrt; do
        : > "$root/lib/lib$name.a"
    done
}

# Explicit MINGW_LIB override works and missing override fails.
make_mock_mingw "$tmp/custom-mingw"
expect_pass "link-libs.sh explicit MINGW_LIB" \
    env MINGW_LIB="$tmp/custom-mingw/lib" CLANG="$mock_clang" LLD_LINK="$mock_lld" \
    "$dir/link-libs.sh" "$tmp/out-custom"
expect_fail "link-libs.sh rejects missing MINGW_LIB" \
    env MINGW_LIB="$tmp/no-such-dir" CLANG="$mock_clang" LLD_LINK="$mock_lld" \
    "$dir/link-libs.sh" "$tmp/out-missing"

# User-space fallback via XDG_DATA_HOME when system MinGW-w64 is absent.
xdg_root="$tmp/xdg"
make_mock_mingw "$xdg_root/mingw-w64/usr/x86_64-w64-mingw32"
if [ ! -f "/usr/x86_64-w64-mingw32/lib/libucrt.a" ]; then
    expect_pass "link-libs.sh auto-discovers XDG_DATA_HOME fallback" \
        env -u MINGW_LIB XDG_DATA_HOME="$xdg_root" CLANG="$mock_clang" LLD_LINK="$mock_lld" \
        "$dir/link-libs.sh" "$tmp/out-xdg"
    expect_fail "link-libs.sh fails when neither system nor user-space MinGW-w64 exists" \
        env -u MINGW_LIB XDG_DATA_HOME="$tmp/empty-xdg" CLANG="$mock_clang" LLD_LINK="$mock_lld" \
        "$dir/link-libs.sh" "$tmp/out-none"
fi

# windows-cc.sh include resolution.
cc_out="$(env MINGW_INCLUDE="$tmp/custom-mingw/include" CLANG="$mock_clang" \
    "$dir/windows-cc.sh" --target=x86_64-pc-windows-msvc -c foo.c -o "$tmp/foo.o")"
if ! printf '%s\n' "$cc_out" | grep -qxF "$tmp/custom-mingw/include"; then
    echo "FAIL (windows-cc.sh explicit MINGW_INCLUDE): missing include path" >&2
    exit 1
fi
echo "PASS: windows-cc.sh explicit MINGW_INCLUDE"

if [ ! -d "/usr/x86_64-w64-mingw32/include" ]; then
    cc_out="$(env -u MINGW_INCLUDE XDG_DATA_HOME="$xdg_root" CLANG="$mock_clang" \
        "$dir/windows-cc.sh" --target=x86_64-pc-windows-msvc -c foo.c -o "$tmp/foo.o")"
    if ! printf '%s\n' "$cc_out" | grep -qxF "$xdg_root/mingw-w64/usr/x86_64-w64-mingw32/include"; then
        echo "FAIL (windows-cc.sh XDG_DATA_HOME fallback): missing fallback include path" >&2
        exit 1
    fi
    echo "PASS: windows-cc.sh auto-discovers XDG_DATA_HOME fallback"
fi

echo "all windows-cross self-tests passed"
