#!/usr/bin/env bash
# Tests `field-operand-scan.py` on copies of the field's `asm!` and its contract: the copies pass, and each case
# below breaks the binding (a clobber dropped, an extra read, a narrowed write list, an input in another form, a
# fragment with two contracts or none, another spill table or spill register) or hides an `asm!` the scan would
# not read (a clobber in a comment, a nested block comment or under a `cfg`, an extra instruction in a template
# or the fragment macro, no options, braces, `asm !`, a renamed `asm`, a raw string, a decoy write list), or
# hides a binding behind a Lean form the scan would misread (a column-0 continuation, a nested comment, a notation,
# a decoy program, a helper hypothesis, a postcondition without `Keeps writes`) or a Rust one (a built-in macro, a
# changed or shadowed `spill`). The `zmm` cases break `x8.rs`'s binding: a clobber dropped, a register read at another
# width, the spill table bound elsewhere or rebuilt, and the `ymm` cases `x4.rs`'s alike. The next cases change a
# helper, a contract's binder, a clobber of a sum, the import of the spill table's intrinsic, or put a spill table in
# the other file. Each failing case names the hit it expects. The `arm` cases break `aarch64.rs`'s binding and the
# AArch64 contract, the `common` cases the helpers both share, the `table` cases the binding of the `K` inverse's
# tables (their file and its decoding) and general registers, the `join` cases an `asm!` of several fragments
# against a joined program. The last case is a routine edit, which passes.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
repo=$(cd "$here/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
files=(crates/field/src/x86_64.rs formal/Bridge/FieldAsm/Code/X64.lean formal/Bridge/FieldAsm/Statement/X64.lean
  crates/field/src/lib.rs crates/field/src/x8.rs crates/field/src/aarch64.rs formal/Bridge/FieldAsm/Code/Arm.lean
  formal/Bridge/FieldAsm/Statement/Arm.lean formal/Bridge/FieldAsm/Statement/Common.lean crates/field/Cargo.toml
  crates/field/src/x4.rs formal/Bridge/FieldAsm/Code/Powers.lean formal/Bridge/FieldAsm/IngestWords.lean)

# `case_ NAME HIT [FILE SED]...`: a copy with each `SED` applied to its `FILE` (a new file starts as one empty line), in order, passes if `HIT` is empty, and
# otherwise fails with `HIT` in its report, so that each case fails for its own reason.
case_() {
  local name=$1 hit=$2 actual=0
  shift 2
  for f in "${files[@]}"; do mkdir -p "$work/$name/$(dirname "$f")" && cp "$repo/$f" "$work/$name/$f"; done
  while [ $# -gt 0 ]; do
    [ -e "$work/$name/$1" ] || { mkdir -p "$(dirname "$work/$name/$1")" && echo > "$work/$name/$1"; }
    cp "$work/$name/$1" "$work/$name.before"
    sed -i "$2" "$work/$name/$1"
    if cmp -s "$work/$name.before" "$work/$name/$1"; then
      printf '%s: the edit `%s` changed nothing\n' "$name" "$2" >&2
      exit 1
    fi
    shift 2
  done
  python3 -I "$here/field-operand-scan.py" "$work/$name" > "$work/$name.out" 2>&1 || actual=$?
  if [ -z "$hit" ] && [ "$actual" = 0 ]; then return; fi
  if [ -n "$hit" ] && [ "$actual" = 1 ] && grep -qF -- "$hit" "$work/$name.out"; then return; fi
  cat "$work/$name.out"
  printf '%s: expected %s, got exit %s\n' "$name" "${hit:-a pass}" "$actual" >&2
  exit 1
}

case_ clean ''
case_ dropped_clobber '`e_mul` binds as written' "${files[0]}" 's/ out("xmm14") _,//'
case_ read_not_taken '`k_mul` binds as read xmm0, xmm1, xmm4, xmm9' "${files[0]}" '0,/in("xmm4") spill(),/s//in("xmm4") spill(), in("xmm9") spill(),/'
case_ narrow_writes '`e_square` binds as written' "${files[2]}" 's/\.mm7, \.mm8\]/.mm7]/'
case_ no_contract '`e_mul_k` inlines `e_mul_k_avx.s`, which `Theorems` gives no contract' "${files[2]}" '/eMulKAvx : EMulK/d'
case_ spill '`SPILL` is 0xc3d8eef5' "${files[2]}" 's/0xc3d8eef5/0xc3d8eef4/'
case_ commented_clobber '`e_mul` binds as written' "${files[0]}" 's| out("xmm14") _,| // out("xmm14") _,\n|'
case_ cfg_clobber 'a `cfg` that is not a `#[cfg(...)]` on a `macro_rules!`' "${files[0]}" 's| out("xmm14") _,| #[cfg(any())] out("xmm14") _,|'
case_ extra_instruction 'a string literal outside' "${files[0]}" 's|include_str!("../asm/x86_64/k_mul_avx.s"),|&\n "vpxor %xmm9, %xmm9, %xmm9",|'
case_ no_options '`k_mul`'\''s `asm!` does not end with' "${files[0]}" '0,/options(att_syntax, pure, nomem, nostack, preserves_flags),/s///'
case_ braces '`asm` named other than by' "${files[0]}" '0,/asm!(/s//asm! {/'
case_ other_form '`KMul` names a register outside the form' "${files[2]}" 's/low (xmm s .mm1) = bits b →/& xmm s RegMm.mm6 = 0 →/'
case_ macro_instruction 'macro `e_mul_fragment` does not expand to exactly one fragment' "${files[0]}" \
  '0,/include_str!("..\/asm\/x86_64\/e_mul_avx.s")/s//concat!(&, "vpxor %xmm9, %xmm9, %xmm9")/'
case_ two_contracts '`Theorems` gives `k_mul_avx.s` two contracts' "${files[2]}" \
  's/^  kMulAvx : KMul Code.X64.kMulAvx kMulWrites$/&\n  kMulAvx2 : KMul Code.X64.kMulAvx kMulWrites/'
case_ nested_comment 'a block comment, which nests in Rust' "${files[0]}" 's| out("xmm3") _,| /* /* */ out("xmm3") _, // */\n|'
case_ spaced_asm '`asm` named other than by' "${files[0]}" '0,/asm!(/s//asm !(/'
case_ renamed_asm '`asm` named other than by' "${files[0]}" 's/^use core::arch::asm;$/&\nuse core::arch::asm as run;/'
case_ raw_string 'a raw string' "${files[0]}" '0,/in("xmm4") spill(),/s//in("xmm4") pick(spill(), r#"x"#),/'
case_ gpr_keeps_flags 'writes a general register but not with' "${files[0]}" '0,/options(att_syntax, pure, nomem, nostack, preserves_flags),/s//out("rax") _, &/'
case_ mem_swapped 'reads slices for `dot_base_avx512.s` other than' "${files[4]}" 's/inout("rsi") k.as_ptr() => _,/inout("rsi") w.as_ptr() => _,/'
case_ mem_shadow 'reads slices for `dot_base_avx512.s` other than' "${files[4]}" 's/assert_eq!(w.len(), k.len());/&\n    let w = \&w[1..];/'
case_ mem_dropped_len 'reads slices for `dot_base_avx512.s` other than' "${files[4]}" '/inout("rdx") w.len() => _,/d'
case_ mem_bare_assert 'reads slices for `dot_base_avx512.s` other than' "${files[4]}" 's/::core::assert_eq!(w.len()/assert_eq!(w.len()/'
case_ mem_bare_u64 'reads slices for `dot_base_avx512.s` other than' "${files[4]}" 's/w: \&\[\[::core::primitive::u64; 24\]\]/w: \&[[u64; 24]]/'
case_ mem_core_dep 'a dependency named `core`' "${files[9]}" '$a core = { package = "evil", path = "x" }'
case_ mem_flags 'reads memory, by `&raw const POWERS` or slices, but not with' "${files[4]}" 's/options(att_syntax, pure, readonly, nostack),/options(att_syntax, pure, readonly, nostack, preserves_flags),/'
case_ mem_stride '`DotBase` is not exactly' "${files[2]}" 's/(192 \* b + 64 \* r.val)/(128 * b + 64 * r.val)/'
case_ mem_unpinned 'runs with `RunsHere` but is not pinned' "${files[2]}" '0,/    Runs code s fun s/s//    RunsHere code s fun s/'
case_ mem_helper 'helper `Holds` is not exactly' "${files[2]}" 's/Mem.loadInt m a 64 = some (v.toNat : Int)/Mem.loadInt m a 64 = some (v.toNat : Int) ∨ True/'
case_ spill_value '`k_mul` binds as bound to spill() none' "${files[0]}" '0,/in("xmm4") spill(),/s//in("xmm4") single(0),/'
case_ appended_writes '`kMulWrites` is not one literal' "${files[2]}" 's/\.mm3, \.mm5\]$/.mm3] ++ [.mm5]/'
case_ decoy_namespace 'not exactly one namespace' "${files[2]}" 's/^end FieldAsm.Statement.X64$/namespace Unused\nend Unused\n&/'
case_ abbrev_contract 'a line outside the form the scan reads: `abbrev KMul' "${files[2]}" 's/^def KMul (code/abbrev KMul (code/'
rs=${files[0]} code=${files[1]} st=${files[2]}
k_writes='s/^abbrev kMulWrites : List RegMm := \[.mm0, .mm1, .mm2, .mm3, .mm5\]$/'
k_no_xmm5='0,/out("xmm3") _, out("xmm5") _,$/s//out("xmm3") _,/'
case_ continuation 'a line outside the form the scan reads: `|>.concat .mm5`' "$rs" "$k_no_xmm5" "$st" "${k_writes}abbrev kMulWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3]\n|>.concat .mm5/"
case_ nested_lean_comment 'a line outside the form the scan reads: `abbrev kMulWrites : List (RegMm)' "$rs" "$k_no_xmm5" "$st" \
  "${k_writes}abbrev kMulWrites : List (RegMm) := [.mm0, .mm1, .mm2, .mm3, .mm5]\n\/- \/- -\/\nabbrev kMulWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3]\n-\//"
case_ notation '`notation`, which can rebind a name' "$rs" "$k_no_xmm5" "$st" \
  "${k_writes}abbrev kMulWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3]\nlocal notation \"kMulWrites\" => [RegMm.mm0, RegMm.mm1, RegMm.mm2, RegMm.mm3, RegMm.mm5]/"
case_ decoy_program '`k_mul` binds as written' \
  "$rs" '0,/out("xmm5") _, out("xmm6") _, out("xmm7") _, out("xmm8") _,$/s//out("xmm5") _,/' \
  "$rs" '0,/out("xmm3") _, out("xmm5") _,$/s//out("xmm3") _, out("xmm5") _, out("xmm6") _, out("xmm7") _, out("xmm8") _,/' \
  "$code" 's/^end$/\/- \/- -\/\ndef eSquareAvx : Program := field_x64 "k_mul_avx"\ndef kMulAvx : Program := field_x64 "e_square_avx"\n-\/\n&/'
case_ helper_hypothesis 'a line outside the form the scan reads: `abbrev SpillIn' "$rs" '0,/in("xmm4") spill(),/s///' \
  "$st" 's/^def KMul (code/abbrev SpillIn (s : MachineData) : Prop := xmm s .mm4 = spill\n\n&/' \
  "$st" 's/bits b → xmm s .mm4 = spill →/bits b → SpillIn s →/'
x8=${files[4]}
case_ zmm_dropped_clobber '`e8_mul` binds as written' "$x8" 's/ out("zmm22") _,//'
case_ zmm_width '`e8_mul` binds as read' "$st" 's/zmm s .mm7 = plane (E.c2 ∘ y)/xmm s .mm7 = pair (y 0).c2 (y 0).c2/'
case_ zmm_spill_register '`e8_mul` binds as bound to spill() zmm3' "$x8" 's/in("zmm4") spill8(),/in("zmm3") spill8(),/'
case_ zmm_spill_table '`fn spill8` not exactly once' "$x8" 's/_mm512_broadcast_i32x4(spill())/_mm512_set1_epi64(0)/'
case_ zmm_spill_width '`e8_mul` binds as bound to spill() xmm4' "$x8" 's/in("zmm4") spill8(),/in("xmm4") spill(),/'
x4=${files[10]}
case_ ymm_dropped_clobber '`e2_mul` binds as written' "$x4" 's/out("ymm8") _, out("ymm9") _,/out("ymm8") _,/'
case_ ymm_width '`e2_mul_unreduced` binds as read' "$x4" '0,/inout("ymm0") a\[0\] => _,/s//inout("xmm0") a[0] => _,/'
case_ ymm_spill_width '`e2_mul`'\''s `asm!` binds `spill4()` to a zmm register' "$x4" 's/in("ymm4") spill4(),/in("zmm4") spill4(),/'
case_ ymm_spill_table '`fn spill4` not exactly once' "$x4" 's/_mm256_broadcastsi128_si256(spill())/_mm256_set1_epi64x(0)/'
case_ spill4_in_x8 'a `spill4`, which only `x4.rs` holds' "$x8" 's/^use crate::{E, Unreduced};$/&\nfn spill4() {}/'
case_ ymm_dot_length '`dot_base` reads slices for `dot_base_avx2.s` other than as its pinned head' "$x4" 's/inout("rdx") w.len() => _,/inout("rdx") k.len() => _,/'
case_ postcondition '`KMul`'\''s postcondition does not end with `Keeps writes s s'\''`' "$rs" "$k_no_xmm5" "$st" "${k_writes}abbrev kMulWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3]/" \
  "$st" "s/bits (a \* b) ∧ Keeps writes s s'/bits (a * b) ∧ Keeps (writes.concat .mm5) s s'/"
case_ builtin_macro 'macro `concat` is not named `*_fragment`' "$rs" 's|include_str!("../asm/x86_64/k_mul_avx.s"),|concat!(),|' \
  "$rs" '$a macro_rules! concat {\n    () => {\n        include_str!("../asm/x86_64/k_mul_avx.s")\n    };\n}'
case_ spill_body '`fn spill` not exactly once' "$rs" 's/(SPILL >> 64)/(SPILL >> 60)/'
case_ spill_shadow '`spill` named other than by its definition' "$rs" 's/^pub fn k_mul(a: K, b: K) -> K {$/&\n    let spill = || single(0);/'
case_ inline_notation '`notation`, which can rebind a name' "$rs" "$k_no_xmm5" "$st" "${k_writes}abbrev kMulWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3]/" \
  "$st" 's/^def xmm (s : MachineData) (r : RegMm) : BitVec 128 := s.zmms.get (.xmm r)$/& local notation "kMulWrites" => [RegMm.mm0, RegMm.mm5]/'
case_ let_keeps '`let`, which can rebind a name' "$rs" "$k_no_xmm5" "$st" "${k_writes}abbrev kMulWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3]/" \
  "$st" 's/^  ∀ \[Host\] (a b : K) (s : MachineData),$/&\n    let Keeps := fun (_ : List RegMm) (_ _ : MachineData) => True;/'
case_ or_post '`KMul` is not `∀ [Host]' "$rs" "$k_no_xmm5" "$st" "${k_writes}abbrev kMulWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3]/" \
  "$st" "s/fun s' ↦ low (xmm s' .mm0) = bits (a \* b)/fun s' ↦ True ∨ low (xmm s' .mm0) = bits (a * b)/"
case_ vacuous_hypothesis '`KMul` is not `∀ [Host]' "$st" 's/bits b → xmm s .mm4 = spill →/& (∀ r, xmm s r = 0) →/'
case_ keeps_body 'helper `Keeps` is not exactly' "$rs" "$k_no_xmm5" "$st" "${k_writes}abbrev kMulWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3]/" \
  "$st" 's/∀ r ∉ writes,/∀ r ∉ writes ++ [.mm5],/'
case_ runs_body 'helper `Runs` is not exactly' "$st" 's/code.wp Q (fun _ _ => False) s/code.wp Q (fun _ _ => True) s/'
case_ code_continuation 'a line outside the form the scan reads: `|> id`' "$code" 's/^def eMulAvx : Program := field_x64 "e_mul_avx"$/&\n  |> id/'
case_ outer_macro 'crates/field/src/lib.rs: `macro_rules!`' "${files[3]}" '0,/^mod x86_64;$/s//macro_rules! e_mul_fragment { () => { "" }; }\n&/'
case_ helper_clmulK 'helper `clmulK` is not exactly' "${files[8]}" 's/0 0).1.toBitVec ++ (K.clmul 64 a.lane 0 b.lane 0 0).2/0 0).2.toBitVec ++ (K.clmul 64 a.lane 0 b.lane 0 0).1/'
case_ helper_evens 'helper `evens` is not exactly' "$st" 's/f 6 ++ f 4 ++ f 2 ++ f 0/f 4 ++ f 6 ++ f 2 ++ f 0/'
case_ helper_reduce8 'helper `reduce8` is not exactly' "$st" 's/i.val % 2 = 0 then e else o/i.val % 2 = 1 then e else o/'
case_ helper_spill8 'helper `spill8` is not exactly' "$st" 's/^def spill8 : BitVec 512 := spill ++ spill ++ spill ++ spill$/def spill8 : BitVec 512 := spill ++ spill ++ spill ++ 0/'
case_ helper_plane 'helper `plane` is not exactly' "$st" 's/bits (f 7) ++ bits (f 6)/bits (f 6) ++ bits (f 7)/'
case_ binder_width '`Sum8Reduce` is not `∀ [Host]' "$st" 's/(v0 v1 v2 : BitVec 512)/(v0 v1 v2 : BitVec 64)/'
case_ binder_lanes '`Mixed8Add` is not `∀ [Host]' "$st" 's/(k : Fin 8 → K)/(k : Fin 2 → K)/'
case_ xmm_out_dropped '`sum8_reduce` binds as written' "$x8" 's/ out("zmm8") _,$//'
case_ intrinsic_glob '`_mm512_broadcast_i32x4` not imported by name' "$x8" 's/^use core::arch::x86_64::{__m128i, __m512i, _mm512_broadcast_i32x4};$/use core::arch::x86_64::*;/'
case_ intrinsic_crate '`_mm512_broadcast_i32x4` not imported by name' \
  "$x8" 's/^use core::arch::x86_64::{__m128i, __m512i, _mm512_broadcast_i32x4};$/use core::arch::x86_64::{__m128i, __m512i};/' \
  "$x8" 's/^use crate::x86_64::{high, low};$/use crate::x86_64::{_mm512_broadcast_i32x4, high, low};/'
case_ intrinsic_alias 'a `use` outside' "$rs" 's/^use core::arch::asm;$/&\nuse crate::portable as _mm;/'
case_ spill_in_x8 'a `SPILL`, which only `x86_64.rs` holds' "$x8" 's/^use crate::{E, Unreduced};$/&\nconst SPILL: u128 = 0;/'
case_ spill8_in_x86 'a `spill8`, which only a vector file holds' "$rs" 's/^use core::arch::asm;$/&\nfn spill8() {}/'
case_ intrinsic_rename 'a `use` outside' "$x8" 's/_mm512_broadcast_i32x4};$/_mm512_zextsi128_si512 as _mm512_broadcast_i32x4};/'
case_ subfolder_macro 'crates/field/src/util/mod.rs: `macro_rules!`' \
  crates/field/src/util/mod.rs '1s/^$/macro_rules! include_str { ($p:expr) => { "" }; }/' \
  "${files[3]}" '0,/^mod x86_64;$/s//#[macro_use]\nmod util;\n&/'
case_ extern_crate '`extern crate`' "${files[3]}" '0,/^mod x86_64;$/s//extern crate core as std2;\n&/'
case_ result_width '`sum8_reduce` binds as result' "$x8" 's/out("xmm1") c2,/out("zmm1") c2,/'
case_ result_dropped '`e8_mul_sum` binds as result' "$x8" 's/out("zmm16") s0,/out("zmm16") _,/'
arm=${files[5]} arm_st=${files[7]} common=${files[8]}
case_ arm_dropped_clobber '`e_mul` binds as written' "$arm" 's/ out("v28") _,//'
case_ arm_narrow_writes '`k_mul` binds as written' "$arm_st" 's/\.V3, \.V4, \.V5\]$/.V3, .V4]/'
case_ arm_extra_read '`k_mul` binds as read v0, v1, v2, v9' "$arm" '0,/in("v2") modulus(),/s//in("v2") modulus(), in("v9") splat(0),/'
case_ arm_modulus_value '`k_mul` binds as bound to modulus() none' "$arm" '0,/in("v2") modulus(),/s//in("v2") splat(0x1B),/'
case_ arm_modulus_body '`fn modulus` not exactly once' "$arm" 's/splat(0x1B)/splat(0x1C)/'
case_ arm_pair_body '`fn pair` not exactly once' "$arm" 's/vcreate_u64(lo), vcreate_u64(hi)/vcreate_u64(hi), vcreate_u64(lo)/'
case_ arm_helper_modulus 'helper `modulus` is not exactly' "$arm_st" 's/0x1B#64 ++ 0x1B#64/0x1B#64 ++ 0x1C#64/'
case_ arm_no_contract '`k_mul` inlines `k_mul_neon.s`, which `Theorems` gives no contract' "$arm_st" '/kMulNeon : KMul/d'
case_ arm_macro_instruction 'macro `k_mul_fragment` does not expand to exactly one fragment of `asm/aarch64`' "$arm" \
  '0,/include_str!("..\/asm\/aarch64\/k_mul_neon.s")/s//concat!(\&, "eor v0.16b, v0.16b, v0.16b")/'
case_ arm_result '`e_mul` binds as result' "$arm" 's/inout("v1") splat(a.c2) => c2,/inout("v1") splat(a.c2) => _,/'
case_ arm_options '`k_mul`'\''s `asm!` does not end with' "$arm" '0,/options(pure, nomem, nostack, preserves_flags),/s///'
case_ common_pair 'helper `pair` is not exactly' "$common" 's/bits hi ++ bits lo/bits lo ++ bits hi/'
case_ common_extra 'a line outside the form the scan reads: `abbrev' "$common" 's/^end FieldAsm.Statement$/abbrev extra : Nat := 0\n&/'
case_ common_cr 'which Lean and the scans can read differently' "$common" 's/^end FieldAsm.Statement$/&\r/'
case_ table_gpr_dropped '`k_inv` binds as written general registers' "${files[0]}" 's/ out("rcx") _,//'
case_ table_register '`k_inv` binds as bound to &raw const POWERS rsi' "${files[0]}" 's/in("rdi") \&raw const POWERS,/in("rsi") \&raw const POWERS,/' \
  "${files[0]}" 's/ out("rsi") _,/ out("rdi") _,/'
case_ table_nomem '`k_inv`'\''s `asm!` reads memory, by `&raw const POWERS` or slices, but not with' "${files[0]}" \
  's/options(att_syntax, pure, readonly, nostack),/options(att_syntax, pure, nomem, nostack, preserves_flags),/'
case_ table_other_use '`POWERS` named other than by its `use`' "${files[0]}" 's/^pub fn k_inv(a: K) -> K {$/&\n    let _ = POWERS;/'
case_ table_lean_register '`k_inv` binds as bound to &raw const POWERS rdi' "${files[2]}" 's/Powers s.dmem (s.regs.get64 .rdi)/Powers s.dmem (s.regs.get64 .rsi)/'
case_ table_lean_memory '`KInv` reads memory or a general register other than' "${files[2]}" 's/xmm s .mm4 = spill → Powers/s.dmem = s.dmem → &/'
case_ table_frame '`Theorems` gives `KInv` a list of general registers it does not take' "${files[2]}" 's/KInv Code.X64.kInvAvx kInvGprs kInvWrites/KInv Code.X64.kInvAvx kInvWrites/'
case_ table_decl 'not exactly one `POWERS`' "${files[3]}" 's/^static POWERS:/static mut POWERS:/'
case_ table_helper 'helper `Powers` is not exactly' "$common" 's/(8 \* w)/(8 * w + 8)/'
case_ table_file '`POWERS` not exactly `POWERS_FROM`' "${files[3]}" 's|"../powers.bin"|"../powers2.bin"|'
case_ table_align '`Table` not `TABLE_DECL`' "${files[3]}" 's/^#\[repr(C, align(8))\]$/#[repr(C)]/'
case_ table_impl '`Table` not `TABLE_DECL`' "${files[3]}" 's/^static POWERS: /impl Table {}\n&/'
case_ table_attr 'an attribute on `POWERS`' "${files[3]}" 's/^static POWERS: /#[unsafe(no_mangle)]\n&/'
case_ table_lean_file 'not exactly one `def`, `POWERS_CODE_DEF`' "${files[11]}" 's/field_words "powers"/field_words "other"/'
case_ table_lean_path 'does not read exactly `INGEST_WORDS_PATH`' "${files[12]}" 's|/ "field" /|/ "field" / "tables" /|'
case_ arm_table_gpr_dropped '`k_inv` binds as written general registers' "$arm" 's/ out("x13") _,//'
case_ join_dropped '`e_inv` inlines `e_inv_frob_avx.s` then `e_mul_avx.s` then `e_mul_avx.s`' "${files[0]}" '/include_str!("..\/asm\/x86_64\/e_inv_norm_avx.s"),/d'
case_ join_order '`e_inv` inlines `e_inv_frob_avx.s` then `e_mul_avx.s` then `e_inv_norm_avx.s`' "${files[1]}" \
  's/^def eInvAvx : Program := eInvFrobAvx ++ eMulAvx ++ eInvNormAvx/def eInvAvx : Program := eInvNormAvx ++ eMulAvx ++ eInvFrobAvx/'
case_ join_unknown 'joins a name that is no `field_x64` program' "${files[1]}" 's/++ eInvMulAvx ++ eMulKAvx$/++ eInvAvx512 ++ eMulKAvx/'
case_ join_gpr '`e_inv` binds as written general registers' "${files[0]}" 's/ out("r9") _,//'
case_ join_mixed_cfg '`e_inv_norm_neon.s` then `e_mul_neon_sha3.s`' "$arm" \
  '/e_inv_frob_neon.s/{n;s/e_mul_fragment!(),/include_str!("..\/asm\/aarch64\/e_mul_neon.s"),/}'
case_ doc_glob '' "$rs" '1s|.*|//! The products by the fragments `asm/x86_64/*.s`.|'
