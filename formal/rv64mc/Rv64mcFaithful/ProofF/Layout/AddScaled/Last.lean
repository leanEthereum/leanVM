/-
  Rv64mcFaithful.ProofF.Layout.AddScaled.Last

  **The binary search's last comparison** (labels 87 to 105 and 147): `self`'s monomial at the base `x19` against
  `other`'s, the word loop at 97 (`x14` and `x11` the cursors, `x13` the words left, `x12` and `x10` the lengths);
  out at label 148 with `x10` one where `ms[base] < b`, else zero.

  ## Main results

  * `cmp2_loop`, `last_cmp`
-/

import Rv64mcFaithful.ProofF.Layout.AddScaled.Search

namespace Rv64mc.ProofF.Layout.AddScaled

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.GenF.Verifier.Layout.Form.AddScaled (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {top : Word} {m0 : MachineState}
  {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- **The last comparison's word loop** (label 97), `k` words compared: out at label 148 with `x10` one where
`cmpFrom a b k`, else zero. -/
theorem cmp2_loop (F : Fx env p i L top m0) {M : MachineState} {a b : List Nat} {pa pb : Nat}
    (ha : UsizesAt M pa a) (hb : UsizesAt M pb b) :
    ∀ (n k : Nat) (r : Reg → Word), k + n = min a.length b.length → 0 < n →
      r .x14 = BitVec.ofNat 64 (pa + 8 * k) → r .x11 = BitVec.ofNat 64 (pb + 8 * k) → r .x13 = BitVec.ofNat 64 n →
      r .x12 = BitVec.ofNat 64 a.length → r .x10 = BitVec.ofNat 64 b.length →
      (∀ r', KeepL r r' → r' .x10 = (if cmpFrom a b k then 1#64 else 0#64) → At p i Q ret top rest 296 r' M) →
      At p i Q ret top rest 194 r M := by
  intro n
  induction n with
  | zero => intro k r _ h; omega
  | succ n ih =>
    intro k r hkn _ h14 h11 h13 h12 h10 hk
    have hp := F.hp
    have hL := F.hL
    obtain ⟨ha0, ha1, ha2, ha3⟩ := ha
    obtain ⟨hb0, hb1, hb2, hb3⟩ := hb
    have hka : k < a.length := by omega
    have hkb : k < b.length := by omega
    obtain ⟨hak, hma⟩ := ha3 k hka
    obtain ⟨hbk, hmb⟩ := hb3 k hkb
    have e14 : M.getMem (r .x14) = BitVec.ofNat 64 a[k] := by rw [h14, hma]
    have e11 : M.getMem (r .x11) = BitVec.ofNat 64 b[k] := by rw [h11, hmb]
    clear ha3 hb3 hma hmb
    have hcmp : ∀ e : a[k] ≠ b[k], cmpFrom a b k = decide (a[k] < b[k]) := fun e => by
      rw [cmpFrom]; simp only [hka, hkb, and_self, e, ↓reduceDIte, ↓reduceIte]
    have hcmp' : ∀ e : a[k] = b[k], cmpFrom a b k = cmpFrom a b (k + 1) := fun e => by
      rw [cmpFrom]; simp only [hka, hkb, and_self, e, ↓reduceDIte, ↓reduceIte]
    have hla : a.length < 2 ^ 64 := by omega
    have hlb : b.length < 2 ^ 64 := by omega
    unfold At
    rv_symT hp stop [296, 194]
    · rw [h14, inWindow_iff, BitVec.toNat_ofNat]; omega
    · rw [h14, BitVec.toNat_ofNat]; omega
    · rw [h11, inWindow_iff, BitVec.toNat_ofNat]; omega
    · rw [h11, BitVec.toNat_ofNat]; omega
    · -- a word differs
      have hne : a[k] ≠ b[k] := fun e => hc (by rw [e14, e11, e])
      refine hk _ (fun x h10 h11 h12 h13 h14 h15 h16 => by
        simp only [updReg, h10, h11, h12, h13, h14, h15, h16, ↓reduceIte]) ?_
      simp only [updReg, reduceCtorEq, ↓reduceIte, e14, e11, ult_ofNat_eval hak hbk, hcmp hne]
      by_cases h : a[k] < b[k] <;> simp [h]
    · -- equal words, more left
      have he : a[k] = b[k] := (ofNat_inj hak hbk).1 (by rw [← e14, ← e11]; exact hc_1)
      have hdec : (r .x13 + 18446744073709551615#64).toNat = n := by
        rw [Rv64mc.ProofF.Heap.toNat_neg (k := 1) rfl (by rw [h13, BitVec.toNat_ofNat]; omega), h13,
          BitVec.toNat_ofNat]; omega
      have hn0 : n ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [hdec, h0]; rfl))
      refine ih (k + 1) _ (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ fun r'' hK h10' => hk r'' ?_ ?_
      · simp only [updReg, reduceCtorEq, ↓reduceIte, h14, BitVec.ofNat_add_ofNat, Nat.mul_add, Nat.add_assoc]
      · simp only [updReg, reduceCtorEq, ↓reduceIte, h11, BitVec.ofNat_add_ofNat, Nat.mul_add, Nat.add_assoc]
      · simp only [updReg, reduceCtorEq, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        rw [hdec, BitVec.toNat_ofNat]; omega
      · simp only [updReg, reduceCtorEq, ↓reduceIte, h12]
      · simp only [updReg, reduceCtorEq, ↓reduceIte, h10]
      · refine KeepL.trans ?_ hK
        intro x a1 a2 a3 a4 a5 a6 a7
        simp only [updReg, a1, a2, a3, a4, a5, a6, a7, ↓reduceIte]
      · rw [h10', hcmp' he]
    all_goals
      have he : a[k] = b[k] := (ofNat_inj hak hbk).1 (by rw [← e14, ← e11]; exact hc_1)
      have hn0 : n = 0 := by
        have := congrArg BitVec.toNat hc
        rw [Rv64mc.ProofF.Heap.toNat_neg (k := 1) rfl (by rw [h13, BitVec.toNat_ofNat]; omega), h13,
          BitVec.toNat_ofNat] at this
        have : (0#64 : Word).toNat = 0 := rfl
        omega
      have hend : cmpFrom a b k = decide (a.length < b.length) := by
        rw [hcmp' he, cmpFrom]; simp only [show ¬ (k + 1 < a.length ∧ k + 1 < b.length) by omega, ↓reduceDIte]
      refine hk _ (fun x h10 h11 h12 h13 h14 h15 h16 => by
        simp only [updReg, h10, h11, h12, h13, h14, h15, h16, ↓reduceIte]) ?_
      simp only [updReg, reduceCtorEq, ↓reduceIte, h12, h10, ult_ofNat_eval hla hlb, hend]
      by_cases h : a.length < b.length <;> simp [h]

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- **The last comparison** (label 87): `self`'s monomial at the base `x19` against `other`'s `b`; out at label 148
with `x10` one where `ms[base] < b`, else zero. -/
theorem last_cmp (F : Fx env p i L top m0) {M : MachineState} {ms : List (List Nat)} {b : List Nat} {ptr pb : Nat}
    (hm : MonosAt M ptr ms) (hb : b = [] ∨ UsizesAt M pb b) {base : Nat} {r : Reg → Word}
    (hbs : base < ms.length) (h19 : r .x19 = BitVec.ofNat 64 base) (h8 : r .x8 = BitVec.ofNat 64 ptr)
    (h10 : r .x10 = BitVec.ofNat 64 b.length) (h11 : r .x11 = BitVec.ofNat 64 pb)
    (hk : ∀ r', KeepL r r' → r' .x10 = (if ms[base] < b then 1#64 else 0#64) → At p i Q ret top rest 296 r' M) :
    At p i Q ret top rest 174 r M := by
  have hp := F.hp
  have hL := F.hL
  obtain ⟨hp0, hp1, hp2, hp3⟩ := hm
  obtain ⟨hlen, q, hq, hmq⟩ := hp3 _ hbs
  have hl : ms.length < 2 ^ 40 := by omega
  have e14 : r .x8 + (r .x19 <<< 5 + r .x19 <<< 3) = BitVec.ofNat 64 (ptr + 40 * base) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, sh53 (by rw [h19, BitVec.toNat_ofNat]; omega), h19, h8, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have eL : r .x8 + (r .x19 <<< 5 + r .x19 <<< 3) + 16#64 = BitVec.ofNat 64 (ptr + 40 * base + 16) := by
    rw [e14, BitVec.ofNat_add_ofNat]
  have eP : r .x8 + (r .x19 <<< 5 + r .x19 <<< 3) + 8#64 = BitVec.ofNat 64 (ptr + 40 * base + 8) := by
    rw [e14, BitVec.ofNat_add_ofNat]
  have hla : ms[base].length < 2 ^ 32 := by
    rcases hmq with e | ⟨-, -, h2, -⟩
    · rw [e]; simp
    · omega
  have hlb : b.length < 2 ^ 32 := by
    rcases hb with rfl | ⟨-, hb1, hb2, -⟩
    · simp
    · omega
  have hML : M.getMem (r .x8 + (r .x19 <<< 5 + r .x19 <<< 3) + 16#64) = BitVec.ofNat 64 ms[base].length := by
    rw [eL, hlen]
  have hMP : M.getMem (r .x8 + (r .x19 <<< 5 + r .x19 <<< 3) + 8#64) = BitVec.ofNat 64 q := by rw [eP, hq]
  have hw : ptr + 40 * base + 40 ≤ 0x78000000 := by omega
  unfold At
  rv_symT hp stop [296, 194]
  · rw [eL, inWindow_iff, BitVec.toNat_ofNat]; omega
  · rw [eL, BitVec.toNat_ofNat]; omega
  all_goals
    try simp only [hML, hMP, h10] at hc_1
    try simp only [hML, hMP, h10] at hc
    try simp only [hML, hMP, h10] at ⊢
  · -- `self`'s monomial empty, `other`'s not
    rw [lt_ofNat (by omega) (by omega)] at hc_1
    have hl0 : ms[base].length = 0 := (ofNat_inj (by omega) (by decide)).1 hc
    have hlt : ms[base] < b := by
      rw [List.eq_nil_of_length_eq_zero hl0]
      obtain ⟨x, xs, hx⟩ := List.exists_cons_of_length_pos (show 0 < b.length by omega)
      rw [hx]; exact List.nil_lt_cons _ _
    refine hk _ (fun x a1 a2 a3 a4 a5 a6 a7 => by simp only [updReg, a1, a2, a3, a4, a5, a6, a7, ↓reduceIte]) ?_
    simp only [updReg, reduceCtorEq, ↓reduceIte, ult_ofNat_eval (show ms[base].length < 2 ^ 64 by omega)
      (show b.length < 2 ^ 64 by omega), hc_1, hlt]
  · rw [eP, inWindow_iff, BitVec.toNat_ofNat]; omega
  · rw [eP, BitVec.toNat_ofNat]; omega
  · rw [lt_ofNat (by omega) (by omega)] at hc_1
    have hla0 : ms[base].length ≠ 0 := fun e => hc (by rw [e])
    have hlb0 : b.length ≠ 0 := by omega
    have hmq' : UsizesAt M q ms[base] := hmq.resolve_left fun e => hla0 (by simp [e])
    have hb' : UsizesAt M pb b := hb.resolve_left fun e => hlb0 (by simp [e])
    refine cmp2_loop F hmq' hb' (min ms[base].length b.length) 0 _ (by omega) (by omega)
      (by simp [updReg]) (by simp [updReg, h11])
      (by simp only [updReg, reduceCtorEq, ↓reduceIte]; rw [Nat.min_eq_left (by omega)])
      (by simp [updReg]) (by simp [updReg, h10]) fun r'' hK h10' => hk r'' (KeepL.trans (fun x a1 a2 a3 a4 a5 a6 a7 =>
        by simp only [updReg, a1, a2, a3, a4, a5, a6, a7, ↓reduceIte]) hK) ?_
    rw [h10', cmpFrom_zero]
    by_cases hlt : ms[base] < b <;> simp [hlt]
  · -- `other`'s monomial empty
    rw [le_ofNat (by omega) (by omega)] at hc_1
    have hl0 : b.length = 0 := (ofNat_inj (by omega) (by decide)).1 hc
    have hlt : ¬ ms[base] < b := by rw [List.eq_nil_of_length_eq_zero hl0]; exact List.not_lt_nil _
    refine hk _ (fun x a1 a2 a3 a4 a5 a6 a7 => by simp only [updReg, a1, a2, a3, a4, a5, a6, a7, ↓reduceIte]) ?_
    simp only [updReg, reduceCtorEq, ↓reduceIte, ult_ofNat_eval (show ms[base].length < 2 ^ 64 by omega)
      (show b.length < 2 ^ 64 by omega), show ¬ ms[base].length < b.length by omega, hlt]
  · rw [eP, inWindow_iff, BitVec.toNat_ofNat]; omega
  · rw [eP, BitVec.toNat_ofNat]; omega
  · rw [le_ofNat (by omega) (by omega)] at hc_1
    have hlb0 : b.length ≠ 0 := fun e => hc (by rw [e])
    have hla0 : ms[base].length ≠ 0 := by omega
    have hmq' : UsizesAt M q ms[base] := hmq.resolve_left fun e => hla0 (by simp [e])
    have hb' : UsizesAt M pb b := hb.resolve_left fun e => hlb0 (by simp [e])
    refine cmp2_loop F hmq' hb' (min ms[base].length b.length) 0 _ (by omega) (by omega)
      (by simp [updReg]) (by simp [updReg, h11])
      (by simp only [updReg, reduceCtorEq, ↓reduceIte]; rw [Nat.min_eq_right (by omega)])
      (by simp [updReg]) (by simp [updReg, h10]) fun r'' hK h10' => hk r'' (KeepL.trans (fun x a1 a2 a3 a4 a5 a6 a7 =>
        by simp only [updReg, a1, a2, a3, a4, a5, a6, a7, ↓reduceIte]) hK) ?_
    rw [h10', cmpFrom_zero]
    by_cases hlt : ms[base] < b <;> simp [hlt]

end Rv64mc.ProofF.Layout.AddScaled
