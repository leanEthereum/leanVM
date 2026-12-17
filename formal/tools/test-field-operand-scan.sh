#!/usr/bin/env bash
# Tests `field-operand-scan.py` on copies of the field's `asm!` and its contract: the copies pass, and each case
# below breaks the binding (a clobber dropped, an extra read, a narrowed write list, an input in another form, a
# fragment with two contracts or none, another spill table or spill register) or hides an `asm!` the scan would
# not read (a clobber in a comment, a nested block comment or under a `cfg`, an extra instruction in a template
# or the fragment macro, no options, braces, `asm !`, a renamed `asm`, a raw string, a decoy write list), or
# hides a binding behind a Lean form the scan would misread (a column-0 continuation, a nested comment, a notation,
# a decoy program, a helper hypothesis, a postcondition without `Keeps writes`) or a Rust one (a built-in macro, a
# changed or shadowed `spill`). The last case is a routine edit, which passes.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
repo=$(cd "$here/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
files=(crates/field/src/x86_64.rs formal/Bridge/FieldAsm/Code/X64.lean formal/Bridge/FieldAsm/Statement/X64.lean
  crates/field/src/lib.rs)

# `case_ NAME EXPECTED [FILE SED]...`: a copy with each `SED` applied to its `FILE`, in order, exits with `EXPECTED`.
case_() {
  local name=$1 expected=$2 actual=0
  shift 2
  for f in "${files[@]}"; do mkdir -p "$work/$name/$(dirname "$f")" && cp "$repo/$f" "$work/$name/$f"; done
  while [ $# -gt 0 ]; do
    cp "$work/$name/$1" "$work/$name.before"
    sed -i "$2" "$work/$name/$1"
    if cmp -s "$work/$name.before" "$work/$name/$1"; then
      printf '%s: the edit `%s` changed nothing\n' "$name" "$2" >&2
      exit 1
    fi
    shift 2
  done
  python3 -I "$here/field-operand-scan.py" "$work/$name" > "$work/$name.out" 2>&1 || actual=$?
  if [ "$actual" != "$expected" ]; then
    cat "$work/$name.out"
    printf '%s: expected exit %s, got %s\n' "$name" "$expected" "$actual" >&2
    exit 1
  fi
}

case_ clean 0
case_ dropped_clobber 1 "${files[0]}" 's/ out("xmm14") _,//'
case_ read_not_taken 1 "${files[0]}" '0,/in("xmm4") spill(),/s//in("xmm4") spill(), in("xmm9") spill(),/'
case_ narrow_writes 1 "${files[2]}" 's/\.mm7, \.mm8\]/.mm7]/'
case_ no_contract 1 "${files[2]}" '/eMulKAvx : EMulK/d'
case_ spill 1 "${files[2]}" 's/0xc3d8eef5/0xc3d8eef4/'
case_ commented_clobber 1 "${files[0]}" 's| out("xmm14") _,| // out("xmm14") _,\n|'
case_ cfg_clobber 1 "${files[0]}" 's| out("xmm14") _,| #[cfg(any())] out("xmm14") _,|'
case_ extra_instruction 1 "${files[0]}" 's|include_str!("../asm/x86_64/k_mul_avx.s"),|&\n "vpxor %xmm9, %xmm9, %xmm9",|'
case_ no_options 1 "${files[0]}" '0,/options(att_syntax, pure, nomem, nostack, preserves_flags),/s///'
case_ braces 1 "${files[0]}" '0,/asm!(/s//asm! {/'
case_ other_form 1 "${files[2]}" 's/low (xmm s .mm1) = bits b →/& xmm s RegMm.mm6 = 0 →/'
case_ macro_instruction 1 "${files[0]}" \
  '0,/include_str!("..\/asm\/x86_64\/e_mul_avx.s")/s//concat!(&, "vpxor %xmm9, %xmm9, %xmm9")/'
case_ two_contracts 1 "${files[2]}" \
  's/^  kMulAvx : KMul Code.X64.kMulAvx kMulWrites$/&\n  kMulAvx2 : KMul Code.X64.kMulAvx kMulWrites/'
case_ nested_comment 1 "${files[0]}" 's| out("xmm3") _,| /* /* */ out("xmm3") _, // */\n|'
case_ spaced_asm 1 "${files[0]}" '0,/asm!(/s//asm !(/'
case_ renamed_asm 1 "${files[0]}" 's/^use core::arch::asm;$/&\nuse core::arch::asm as run;/'
case_ raw_string 1 "${files[0]}" '0,/in("xmm4") spill(),/s//in("xmm4") pick(spill(), r#"x"#),/'
case_ spill_value 1 "${files[0]}" '0,/in("xmm4") spill(),/s//in("xmm4") single(0),/'
case_ appended_writes 1 "${files[2]}" 's/\.mm3, \.mm5\]$/.mm3] ++ [.mm5]/'
case_ decoy_namespace 1 "${files[2]}" 's/^end FieldAsm.Statement.X64$/namespace Unused\nend Unused\n&/'
case_ abbrev_contract 1 "${files[2]}" 's/^def KMul (code/abbrev KMul (code/'
rs=${files[0]} code=${files[1]} st=${files[2]}
k_writes='s/^abbrev kMulWrites : List RegMm := \[.mm0, .mm1, .mm2, .mm3, .mm5\]$/'
k_no_xmm5='0,/out("xmm3") _, out("xmm5") _,$/s//out("xmm3") _,/'
case_ continuation 1 "$rs" "$k_no_xmm5" "$st" "${k_writes}abbrev kMulWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3]\n|>.concat .mm5/"
case_ nested_lean_comment 1 "$rs" "$k_no_xmm5" "$st" \
  "${k_writes}abbrev kMulWrites : List (RegMm) := [.mm0, .mm1, .mm2, .mm3, .mm5]\n\/- \/- -\/\nabbrev kMulWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3]\n-\//"
case_ notation 1 "$rs" "$k_no_xmm5" "$st" \
  "${k_writes}abbrev kMulWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3]\nlocal notation \"kMulWrites\" => [RegMm.mm0, RegMm.mm1, RegMm.mm2, RegMm.mm3, RegMm.mm5]/"
case_ decoy_program 1 \
  "$rs" '0,/out("xmm5") _, out("xmm6") _, out("xmm7") _, out("xmm8") _,$/s//out("xmm5") _,/' \
  "$rs" '0,/out("xmm3") _, out("xmm5") _,$/s//out("xmm3") _, out("xmm5") _, out("xmm6") _, out("xmm7") _, out("xmm8") _,/' \
  "$code" 's/^end$/\/- \/- -\/\ndef eSquareAvx : Program := field_x64 "k_mul_avx"\ndef kMulAvx : Program := field_x64 "e_square_avx"\n-\/\n&/'
case_ helper_hypothesis 1 "$rs" '0,/in("xmm4") spill(),/s///' \
  "$st" 's/^def KMul (code/abbrev SpillIn (s : MachineData) : Prop := xmm s .mm4 = spill\n\n&/' \
  "$st" 's/bits b → xmm s .mm4 = spill →/bits b → SpillIn s →/'
case_ postcondition 1 "$rs" "$k_no_xmm5" "$st" "${k_writes}abbrev kMulWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3]/" \
  "$st" "s/bits (a \* b) ∧ Keeps writes s s'/bits (a * b) ∧ Keeps (writes.concat .mm5) s s'/"
case_ builtin_macro 1 "$rs" 's|include_str!("../asm/x86_64/k_mul_avx.s"),|concat!(),|' \
  "$rs" '$a macro_rules! concat {\n    () => {\n        include_str!("../asm/x86_64/k_mul_avx.s")\n    };\n}'
case_ spill_body 1 "$rs" 's/(SPILL >> 64)/(SPILL >> 60)/'
case_ spill_shadow 1 "$rs" 's/^pub fn k_mul(a: K, b: K) -> K {$/&\n    let spill = || single(0);/'
case_ inline_notation 1 "$rs" "$k_no_xmm5" "$st" "${k_writes}abbrev kMulWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3]/" \
  "$st" 's/^def low (v : BitVec 128) : BitVec 64 := v.setWidth 64$/& local notation "kMulWrites" => [RegMm.mm0, RegMm.mm5]/'
case_ let_keeps 1 "$rs" "$k_no_xmm5" "$st" "${k_writes}abbrev kMulWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3]/" \
  "$st" 's/^  ∀ \[Host\] (a b : K) (s : MachineData),$/&\n    let Keeps := fun (_ : List RegMm) (_ _ : MachineData) => True;/'
case_ or_post 1 "$rs" "$k_no_xmm5" "$st" "${k_writes}abbrev kMulWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3]/" \
  "$st" "s/fun s' ↦ low (xmm s' .mm0) = bits (a \* b)/fun s' ↦ True ∨ low (xmm s' .mm0) = bits (a * b)/"
case_ vacuous_hypothesis 1 "$st" 's/bits b → xmm s .mm4 = spill →/& (∀ r, xmm s r = 0) →/'
case_ keeps_body 1 "$rs" "$k_no_xmm5" "$st" "${k_writes}abbrev kMulWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3]/" \
  "$st" 's/∀ r ∉ writes,/∀ r ∉ writes ++ [.mm5],/'
case_ runs_body 1 "$st" 's/code.wp Q (fun _ _ => False) s/code.wp Q (fun _ _ => True) s/'
case_ code_continuation 1 "$code" 's/^def eMulAvx : Program := field_x64 "e_mul_avx"$/&\n  |> id/'
case_ outer_macro 1 "${files[3]}" '0,/^mod x86_64;$/s//macro_rules! e_mul_fragment { () => { "" }; }\n&/'
case_ doc_glob 0 "$rs" '1s|.*|//! The products by the fragments `asm/x86_64/*.s`.|'
