/-
  Rv64mc.Proof.Layout.AddScaled.Probe

  **One probe of the binary search** (labels 120 to 132, then the word comparison `cmp_loop` or, where the shorter
  monomial is empty, labels 140 to 146): at `mid = base + size / 2`, `x19` left the probe where `self`'s monomial
  there is below `other`'s (`ms[mid] < b`), else the base, at label 117.

  ## Main results

  * `probe`
-/

import Rv64mc.Proof.Layout.AddScaled.Cmp

namespace Rv64mc.Proof.Layout.AddScaled

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Gen.Verifier.Layout.Form.AddScaled (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {top : Word} {m0 : MachineState}
  {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- **A probe** (label 120): `size ≥ 2` elements from `base`, `self`'s monomials `ms` at `ptr` (`x8`), `other`'s
`b` at `pb` (`x11`, its length in `x10`); out at label 117 with `x19` the probe if `ms[mid] < b`, else the base, and
`x14` half the size. -/
theorem probe (F : Fx env p i L top m0) {M : MachineState} {ms : List (List Nat)} {b : List Nat} {ptr pb : Nat}
    (hm : MonosAt M ptr ms) (hb : b = [] ∨ UsizesAt M pb b) {size base : Nat} {r : Reg → Word}
    (hs : 2 ≤ size) (hbs : base + size ≤ ms.length) (h12 : r .x12 = BitVec.ofNat 64 size)
    (h13 : r .x13 = BitVec.ofNat 64 base) (h8 : r .x8 = BitVec.ofNat 64 ptr) (h10 : r .x10 = BitVec.ofNat 64 b.length)
    (h11 : r .x11 = BitVec.ofNat 64 pb)
    (hk : ∀ r', KeepS r r' → r' .x12 = r .x12 → r' .x13 = r .x13 → r' .x14 = BitVec.ofNat 64 (size / 2) →
      r' .x19 = BitVec.ofNat 64 (if ms[base + size / 2]'(by omega) < b then base + size / 2 else base) →
      At p i Q ret top rest 234 r' M) :
    At p i Q ret top rest 240 r M := by
  have hp := F.hp
  have hL := F.hL
  obtain ⟨hp0, hp1, hp2, hp3⟩ := hm
  have hmid : base + size / 2 < ms.length := by omega
  obtain ⟨hlen, q, hq, hmq⟩ := hp3 _ hmid
  have hl : ms.length < 2 ^ 40 := by omega
  have e14 : r .x12 >>> 1 = BitVec.ofNat 64 (size / 2) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ushiftRight, h12, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  have e19 : r .x12 >>> 1 + r .x13 = BitVec.ofNat 64 (base + size / 2) := by
    rw [e14, h13, BitVec.ofNat_add_ofNat, Nat.add_comm]
  have e17 : r .x8 + ((r .x12 >>> 1 + r .x13) <<< 5 + (r .x12 >>> 1 + r .x13) <<< 3) =
      BitVec.ofNat 64 (ptr + 40 * (base + size / 2)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, sh53 (by rw [e19, BitVec.toNat_ofNat]; omega), e19, h8, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have eL : r .x8 + ((r .x12 >>> 1 + r .x13) <<< 5 + (r .x12 >>> 1 + r .x13) <<< 3) + 16#64 =
      BitVec.ofNat 64 (ptr + 40 * (base + size / 2) + 16) := by rw [e17, BitVec.ofNat_add_ofNat]
  have eP : r .x8 + ((r .x12 >>> 1 + r .x13) <<< 5 + (r .x12 >>> 1 + r .x13) <<< 3) + 8#64 =
      BitVec.ofNat 64 (ptr + 40 * (base + size / 2) + 8) := by rw [e17, BitVec.ofNat_add_ofNat]
  have hla : ms[base + size / 2].length < 2 ^ 32 := by
    rcases hmq with e | ⟨-, -, h2, -⟩
    · rw [e]; simp
    · omega
  have hlb : b.length < 2 ^ 32 := by
    rcases hb with rfl | ⟨-, hb1, hb2, -⟩
    · simp
    · omega
  have hML : M.getMem (r .x8 + ((r .x12 >>> 1 + r .x13) <<< 5 + (r .x12 >>> 1 + r .x13) <<< 3) + 16#64) =
      BitVec.ofNat 64 ms[base + size / 2].length := by rw [eL, hlen]
  have hMP : M.getMem (r .x8 + ((r .x12 >>> 1 + r .x13) <<< 5 + (r .x12 >>> 1 + r .x13) <<< 3) + 8#64) =
      BitVec.ofNat 64 q := by rw [eP, hq]
  have hw : ptr + 40 * (base + size / 2) + 40 ≤ 0x78000000 := by omega
  have e19b : r .x12 >>> 1 + BitVec.ofNat 64 base = BitVec.ofNat 64 (base + size / 2) := h13 ▸ e19
  unfold At
  rv_symT hp stop [234, 266]
  · rw [eL, inWindow_iff, BitVec.toNat_ofNat]; omega
  · rw [eL, BitVec.toNat_ofNat]; omega
  all_goals
    try simp only [hML, hMP, h10] at hc_1
    try simp only [hML, hMP, h10] at hc_2
    try simp only [hML, hMP, h10] at hc
    try simp only [hML, hMP, h10] at ⊢
  · -- `self`'s monomial empty, `other`'s not: below
    rw [lt_ofNat (by omega) (by omega)] at hc_1
    have hl0 : ms[base + size / 2].length = 0 := (ofNat_inj (by omega) (by decide)).1 hc_2
    have hlt : ms[base + size / 2] < b := by
      rw [List.eq_nil_of_length_eq_zero hl0]
      obtain ⟨x, xs, hx⟩ := List.exists_cons_of_length_pos (show 0 < b.length by omega)
      rw [hx]; exact List.nil_lt_cons _ _
    refine hk _ (fun x h5 h6 h7 h12 h13 h14 h15 h16 h17 h19 => by
        simp only [updReg, h5, h6, h7, h12, h13, h14, h15, h16, h17, h19, ↓reduceIte])
      (by simp [updReg]) (by simp [updReg]) (by simp [updReg, e14]) ?_
    simp only [updReg, reduceCtorEq, ↓reduceIte, hlt, e19]
  · rw [lt_ofNat (by omega) (by omega)] at hc_1
    exact absurd hc_1 ((ult_ofNat_eq_zero (by omega) (by omega)).1 hc)
  · rw [eP, inWindow_iff, BitVec.toNat_ofNat]; omega
  · rw [eP, BitVec.toNat_ofNat]; omega
  · rw [lt_ofNat (by omega) (by omega)] at hc_1
    have hla0 : ms[base + size / 2].length ≠ 0 := fun e => hc (by rw [e])
    have hlb0 : b.length ≠ 0 := by omega
    have hmq' : UsizesAt M q ms[base + size / 2] :=
      hmq.resolve_left fun e => hla0 (by simp [e])
    have hb' : UsizesAt M pb b := hb.resolve_left fun e => hlb0 (by simp [e])
    refine cmp_loop F hmq' hb' (min ms[base + size / 2].length b.length) 0 _ (by omega) (by omega)
      (by simp [updReg]) (by simp [updReg, h11])
      (by simp only [updReg, reduceCtorEq, ↓reduceIte]; rw [Nat.min_eq_left (by omega)])
      (by simp [updReg]) (by simp [updReg, h10]) fun r'' hK h19 => hk r''
        (KeepS.trans (fun x h5 h6 h7 h12 h13 h14 h15 h16 h17 h19 => by
          simp only [updReg, h5, h6, h7, h12, h13, h14, h15, h16, h17, h19, ↓reduceIte]) hK.keepS)
        (by rw [hK .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide)]; simp [updReg])
        (by rw [hK .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide)]; simp [updReg])
        (by rw [hK .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide)]; simp [updReg, e14]) ?_
    rw [h19, cmpFrom_zero]
    by_cases hlt : ms[base + size / 2] < b <;> simp [hlt, updReg, e19, e19b, h13]
  · rw [le_ofNat (by omega) (by omega)] at hc_1
    exact absurd ((ult_ofNat_eq_zero (by omega) (by omega)).2 (by omega)) hc
  · -- `other`'s monomial empty: not below
    have hl0 : b.length = 0 := (ofNat_inj (by omega) (by decide)).1 hc_2
    have hlt : ¬ ms[base + size / 2] < b := by
      rw [List.eq_nil_of_length_eq_zero hl0]; exact List.not_lt_nil _
    refine hk _ (fun x h5 h6 h7 h12 h13 h14 h15 h16 h17 h19 => by
        simp only [updReg, h5, h6, h7, h12, h13, h14, h15, h16, h17, h19, ↓reduceIte])
      (by simp [updReg]) (by simp [updReg]) (by simp [updReg, e14]) ?_
    simp only [updReg, reduceCtorEq, ↓reduceIte, hlt, h13]
  · rw [eP, inWindow_iff, BitVec.toNat_ofNat]; omega
  · rw [eP, BitVec.toNat_ofNat]; omega
  · rw [le_ofNat (by omega) (by omega)] at hc_1
    have hlb0 : b.length ≠ 0 := fun e => hc (by rw [e])
    have hla0 : ms[base + size / 2].length ≠ 0 := by omega
    have hmq' : UsizesAt M q ms[base + size / 2] :=
      hmq.resolve_left fun e => hla0 (by simp [e])
    have hb' : UsizesAt M pb b := hb.resolve_left fun e => hlb0 (by simp [e])
    refine cmp_loop F hmq' hb' (min ms[base + size / 2].length b.length) 0 _ (by omega) (by omega)
      (by simp [updReg]) (by simp [updReg, h11])
      (by simp only [updReg, reduceCtorEq, ↓reduceIte]; rw [Nat.min_eq_right (by omega)])
      (by simp [updReg]) (by simp [updReg, h10]) fun r'' hK h19 => hk r''
        (KeepS.trans (fun x h5 h6 h7 h12 h13 h14 h15 h16 h17 h19 => by
          simp only [updReg, h5, h6, h7, h12, h13, h14, h15, h16, h17, h19, ↓reduceIte]) hK.keepS)
        (by rw [hK .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide)]; simp [updReg])
        (by rw [hK .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide)]; simp [updReg])
        (by rw [hK .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide)]; simp [updReg, e14]) ?_
    rw [h19, cmpFrom_zero]
    by_cases hlt : ms[base + size / 2] < b <;> simp [hlt, updReg, e19, e19b, h13]

end Rv64mc.Proof.Layout.AddScaled
