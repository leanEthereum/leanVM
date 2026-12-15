#!/bin/sh
# Test check-proved-objects.sh on ARCH (x86_64 or aarch64): an archive of the reference objects
# passes; one whose assembly object has an extra allocatable section named `.debug_planted`, which
# `--strip-debug` would remove from the comparison, fails; one with a changed byte in the code of
# any of the four objects fails.
set -eu

if [ "$#" -ne 1 ]; then
    echo "usage: $0 ARCH" >&2
    exit 64
fi
arch=$1
script_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
check="$script_dir/check-proved-objects.sh"
llvm_bin="$(rustc --print sysroot)/lib/rustlib/$(rustc -vV | sed -n 's/^host: //p')/bin"
llvm_objcopy=${LLVM_OBJCOPY:-$llvm_bin/llvm-objcopy}
llvm_ar=${LLVM_AR:-$llvm_bin/llvm-ar}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

sh "$check" --reference "$tmp/ref" "$arch"
archive() {
    rm -f "$tmp/$1.a"
    (cd "$tmp/$1" && "$llvm_ar" rcs "$tmp/$1.a" proved_sphincs_asm.o proved_sphincs_wrapper.o proved_xmss_wrapper.o proved_vm_asm.o)
}
archive ref
sh "$check" "$tmp/ref.a" "$arch" > /dev/null

expect_fail() {
    if sh "$check" "$tmp/$1.a" "$arch" > "$tmp/$1.log" 2>&1; then
        echo "FAIL: check-proved-objects.sh accepted $2" >&2
        exit 1
    fi
    grep -q "$3" "$tmp/$1.log" || { echo "FAIL: $2: expected '$3' in:" >&2; cat "$tmp/$1.log" >&2; exit 1; }
    echo "PASS: rejects $2"
}

cp -r "$tmp/ref" "$tmp/alloc"
printf '\303' > "$tmp/ret.bin"
"$llvm_objcopy" --add-section .debug_planted="$tmp/ret.bin" \
    --set-section-flags .debug_planted=alloc,code,readonly "$tmp/alloc/proved_sphincs_asm.o"
archive alloc
expect_fail alloc "an allocatable section named .debug_planted" "allocatable debug-named sections: .debug_planted"

# flip NAME OBJECT SECTION: an archive whose OBJECT has the first byte of SECTION changed must fail.
flip() {
    cp -r "$tmp/ref" "$tmp/$1"
    "$llvm_objcopy" -O binary --only-section="$3" "$tmp/$1/$2" "$tmp/text.bin"
    printf '\377' | dd of="$tmp/text.bin" bs=1 seek=0 conv=notrunc 2> /dev/null
    "$llvm_objcopy" --update-section "$3"="$tmp/text.bin" "$tmp/$1/$2"
    archive "$1"
    expect_fail "$1" "a changed byte in $3 of $2" "differ"
}
flip flip proved_sphincs_asm.o .text.memcpy
flip flip_sphincs_wrapper proved_sphincs_wrapper.o .text.sphincs_verify_checked
flip flip_xmss_wrapper proved_xmss_wrapper.o .text.xmss_verify_checked
flip flip_vm proved_vm_asm.o .text.leanvm_verify
echo "check-proved-objects.sh tests passed ($arch)"
