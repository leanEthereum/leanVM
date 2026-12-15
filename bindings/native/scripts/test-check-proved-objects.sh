#!/bin/sh
# Test check-proved-objects.sh on ARCH (x86_64 or aarch64): an archive of the reference objects
# passes; one whose assembly object has an extra allocatable section named `.debug_planted`, which
# `--strip-debug` would remove from the comparison, fails; one with a flipped byte in its code fails,
# and so does one with a flipped byte in the leanVM verifier's code.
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

cp -r "$tmp/ref" "$tmp/flip"
"$llvm_objcopy" -O binary --only-section=.text.memcpy "$tmp/flip/proved_sphincs_asm.o" "$tmp/text.bin"
printf '\377' | dd of="$tmp/text.bin" bs=1 seek=0 conv=notrunc 2> /dev/null
"$llvm_objcopy" --update-section .text.memcpy="$tmp/text.bin" "$tmp/flip/proved_sphincs_asm.o"
archive flip
expect_fail flip "a changed byte in .text.memcpy" "differ"

cp -r "$tmp/ref" "$tmp/vmflip"
"$llvm_objcopy" -O binary --only-section=.text.leanvm_verify "$tmp/vmflip/proved_vm_asm.o" "$tmp/vmtext.bin"
printf '\377' | dd of="$tmp/vmtext.bin" bs=1 seek=0 conv=notrunc 2> /dev/null
"$llvm_objcopy" --update-section .text.leanvm_verify="$tmp/vmtext.bin" "$tmp/vmflip/proved_vm_asm.o"
archive vmflip
expect_fail vmflip "a changed byte in the leanVM verifier's .text.leanvm_verify" "differ"
echo "check-proved-objects.sh tests passed ($arch)"
