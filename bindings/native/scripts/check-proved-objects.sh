#!/bin/sh
# Check that a Linux static bridge archive holds the proved leanSPHINCS and leanXMSS objects that
# bindings/proved_sphincs/build.rs makes from formal/lean_sig_asm/rustc/asm/, and the proved leanVM
# verifier object that bindings/proved_vm/build.rs makes from formal/lean_vm_asm/rustc/vm/asm/:
# assemble the reference objects the same way, then compare each archive member with its reference outside the
# debug sections (code, data, relocations and symbols, byte for byte). The assembler records its
# working directory in the debug line table, so those sections differ between builds.
#
#   check-proved-objects.sh ARCHIVE ARCH          ARCH: x86_64 or aarch64
#   check-proved-objects.sh --reference DIR ARCH  writes the reference objects to DIR
#
# `--strip-debug` selects sections by name, so an input with an allocatable section named
# `.debug*` or `.zdebug*` fails: stripped from both copies, its bytes would escape the comparison.
# Needs clang and LLVM 19 or later's llvm-objcopy (`--set-symbol-visibility`), llvm-ar and
# llvm-readobj, taken from rustup's llvm-tools component, llvm-objcopy and llvm-ar from LLVM_OBJCOPY and
# LLVM_AR when set.
set -eu

usage() {
    echo "usage: $0 ARCHIVE ARCH | --reference DIR ARCH (ARCH: x86_64 or aarch64)" >&2
    exit 64
}

reference=""
target=""
if [ "$#" -eq 3 ] && [ "$1" = --reference ]; then
    reference=$2
    arch=$3
elif [ "$#" -eq 2 ]; then
    target=$1
    arch=$2
else
    usage
fi
case "$arch" in
x86_64) extra=-Wa,-mrelax-relocations=no ;;
aarch64) extra= ;;
*) usage ;;
esac

script_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
asm_dir="$script_dir/../../../formal/lean_sig_asm/rustc/asm"
vm_asm_dir="$script_dir/../../../formal/lean_vm_asm/rustc/vm/asm"
llvm_bin="$(rustc --print sysroot)/lib/rustlib/$(rustc -vV | sed -n 's/^host: //p')/bin"
llvm_objcopy=${LLVM_OBJCOPY:-$llvm_bin/llvm-objcopy}
llvm_ar=${LLVM_AR:-$llvm_bin/llvm-ar}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# The reference objects, renamed and hidden as build.rs does.
clang --target="${arch}-unknown-linux-musl" $extra -c "$asm_dir/signatures-${arch}.s" -o "$tmp/ref_asm.o"
"$llvm_objcopy" \
    --redefine-sym=sphincs_verify=__leanvm_proved_sphincs_verify \
    --redefine-sym=xmss_verify=__leanvm_proved_xmss_verify \
    "$tmp/ref_asm.o"
"$llvm_objcopy" \
    --keep-global-symbol=__leanvm_proved_sphincs_verify \
    --keep-global-symbol=__leanvm_proved_xmss_verify \
    --set-symbol-visibility=__leanvm_proved_sphincs_verify=hidden \
    --set-symbol-visibility=__leanvm_proved_xmss_verify=hidden \
    "$tmp/ref_asm.o"
clang --target="${arch}-unknown-linux-musl" $extra -c "$asm_dir/wrapper-${arch}.s" -o "$tmp/ref_wrapper.o"
"$llvm_objcopy" \
    --redefine-sym=sphincs_verify=__leanvm_proved_sphincs_verify \
    --redefine-sym=sphincs_verify_bool=__leanvm_proved_sphincs_verify_bool \
    --redefine-sym=sphincs_verify_checked=__leanvm_proved_sphincs_verify_checked \
    "$tmp/ref_wrapper.o"
"$llvm_objcopy" \
    --keep-global-symbol=__leanvm_proved_sphincs_verify_bool \
    --keep-global-symbol=__leanvm_proved_sphincs_verify_checked \
    --set-symbol-visibility=__leanvm_proved_sphincs_verify_bool=hidden \
    --set-symbol-visibility=__leanvm_proved_sphincs_verify_checked=hidden \
    "$tmp/ref_wrapper.o"
clang --target="${arch}-unknown-linux-musl" $extra -c "$asm_dir/xmss-wrapper-${arch}.s" -o "$tmp/ref_xmss_wrapper.o"
"$llvm_objcopy" \
    --redefine-sym=xmss_verify=__leanvm_proved_xmss_verify \
    --redefine-sym=xmss_verify_bool=__leanvm_proved_xmss_verify_bool \
    --redefine-sym=xmss_verify_checked=__leanvm_proved_xmss_verify_checked \
    "$tmp/ref_xmss_wrapper.o"
"$llvm_objcopy" \
    --keep-global-symbol=__leanvm_proved_xmss_verify_bool \
    --keep-global-symbol=__leanvm_proved_xmss_verify_checked \
    --set-symbol-visibility=__leanvm_proved_xmss_verify_bool=hidden \
    --set-symbol-visibility=__leanvm_proved_xmss_verify_checked=hidden \
    "$tmp/ref_xmss_wrapper.o"
clang --target="${arch}-unknown-linux-musl" $extra -c "$vm_asm_dir/vm-${arch}.s" -o "$tmp/ref_vm.o"
"$llvm_objcopy" \
    --redefine-sym=leanvm_verify=__leanvm_proved_vm_verify \
    --redefine-sym=memcpy=__leanvm_proved_vm_memcpy \
    --redefine-sym=memset=__leanvm_proved_vm_memset \
    "$tmp/ref_vm.o"
"$llvm_objcopy" \
    --keep-global-symbol=__leanvm_proved_vm_verify \
    --set-symbol-visibility=__leanvm_proved_vm_verify=hidden \
    "$tmp/ref_vm.o"
if [ -n "$reference" ]; then
    mkdir -p "$reference"
    cp "$tmp/ref_asm.o" "$reference/proved_sphincs_asm.o"
    cp "$tmp/ref_wrapper.o" "$reference/proved_sphincs_wrapper.o"
    cp "$tmp/ref_xmss_wrapper.o" "$reference/proved_xmss_wrapper.o"
    cp "$tmp/ref_vm.o" "$reference/proved_vm_asm.o"
    exit 0
fi

archive=$(CDPATH= cd -- "$(dirname -- "$target")" && pwd)/$(basename -- "$target")
mkdir "$tmp/ar"
(cd "$tmp/ar" && "$llvm_ar" x "$archive" proved_sphincs_asm.o proved_sphincs_wrapper.o proved_xmss_wrapper.o proved_vm_asm.o)

# Fails if $1 has an allocatable section named `.debug*` or `.zdebug*`.
no_alloc_debug() {
    bad=$("$llvm_bin/llvm-readobj" --sections "$1" | awk '
        /^ *Name: / { name = $2 }
        /^ *SHF_ALLOC / && name ~ /^\.z?debug/ { print name }')
    if [ -n "$bad" ]; then
        echo "error: $1 has allocatable debug-named sections: $bad" >&2
        exit 1
    fi
}

same() {
    no_alloc_debug "$1"
    no_alloc_debug "$2"
    "$llvm_objcopy" --strip-debug --keep-file-symbols "$1" "$1.nodebug"
    "$llvm_objcopy" --strip-debug --keep-file-symbols "$2" "$2.nodebug"
    cmp "$1.nodebug" "$2.nodebug"
}

same "$tmp/ar/proved_sphincs_asm.o" "$tmp/ref_asm.o"
same "$tmp/ar/proved_sphincs_wrapper.o" "$tmp/ref_wrapper.o"
same "$tmp/ar/proved_xmss_wrapper.o" "$tmp/ref_xmss_wrapper.o"
same "$tmp/ar/proved_vm_asm.o" "$tmp/ref_vm.o"
echo "OK: proved_sphincs_asm.o, proved_sphincs_wrapper.o, proved_xmss_wrapper.o and proved_vm_asm.o in $target match the assembly outside the debug sections"
