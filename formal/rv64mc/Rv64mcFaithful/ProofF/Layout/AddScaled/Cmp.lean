/-
  Rv64mcFaithful.ProofF.Layout.AddScaled.Cmp

  **The binary search's word comparison** (labels 133 to 146): `self`'s monomial at the probe `a` (from `x17`) against
  `other`'s `b` (from `x5`), `x16` words left of the shorter, `x15` and `x10` the two lengths. It leaves the probe
  (`x19`) as the new base where `a < b` (`cmpFrom`), else the old base (`x13`), at label 117.

  ## Main results

  * `cmp_loop`
-/

import Rv64mcFaithful.ProofF.Layout.AddScaled.Defs
import Rv64mcFaithful.ProofF.Heap.Step

namespace Rv64mc.ProofF.Layout.AddScaled

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.GenF.Verifier.Layout.Form.AddScaled (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {top : Word} {m0 : MachineState}
  {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

set_option linter.unusedSimpArgs false in
/-- **The word comparison loop** (label 133), `k` words compared already: out at label 117 with `x19` the probe where
`cmpFrom a b k`, else the base. -/
theorem cmp_loop (F : Fx env p i L top m0) {M : MachineState} {a b : List Nat} {pa pb : Nat}
    (ha : UsizesAt M pa a) (hb : UsizesAt M pb b) :
    ∀ (n k : Nat) (r : Reg → Word), k + n = min a.length b.length → 0 < n →
      r .x17 = BitVec.ofNat 64 (pa + 8 * k) → r .x5 = BitVec.ofNat 64 (pb + 8 * k) → r .x16 = BitVec.ofNat 64 n →
      r .x15 = BitVec.ofNat 64 a.length → r .x10 = BitVec.ofNat 64 b.length →
      (∀ r', KeepCmp r r' → r' .x19 = (if cmpFrom a b k then r .x19 else r .x13) →
        At p i Q ret top rest 234 r' M) →
      At p i Q ret top rest 266 r M := by
  intro n
  induction n with
  | zero => intro k r _ h; omega
  | succ n ih =>
    intro k r hkn _ h17 h5 h16 h15 h10 hk
    have hp := F.hp
    have hL := F.hL
    obtain ⟨ha0, ha1, ha2, ha3⟩ := ha
    obtain ⟨hb0, hb1, hb2, hb3⟩ := hb
    have hka : k < a.length := by omega
    have hkb : k < b.length := by omega
    obtain ⟨hak, hma⟩ := ha3 k hka
    obtain ⟨hbk, hmb⟩ := hb3 k hkb
    have hw : pa + 8 * k + 8 ≤ 0x78000000 ∧ pb + 8 * k + 8 ≤ 0x78000000 := by omega
    have e17 : M.getMem (r .x17) = BitVec.ofNat 64 a[k] := by rw [h17, hma]
    have e5 : M.getMem (r .x5) = BitVec.ofNat 64 b[k] := by rw [h5, hmb]
    have hlen := hkn
    clear ha3 hb3 hma hmb
    have hcmp : ∀ e : a[k] ≠ b[k], cmpFrom a b k = decide (a[k] < b[k]) := fun e => by
      rw [cmpFrom]; simp only [hka, hkb, and_self, e, ↓reduceDIte, ↓reduceIte]
    have hcmp' : ∀ e : a[k] = b[k], cmpFrom a b k = cmpFrom a b (k + 1) := fun e => by
      rw [cmpFrom]; simp only [hka, hkb, and_self, e, ↓reduceDIte, ↓reduceIte]
    unfold At
    rv_symT hp stop [234, 266]
    · rw [h17, inWindow_iff, BitVec.toNat_ofNat]; omega
    · rw [h17, BitVec.toNat_ofNat]; omega
    · rw [h5, inWindow_iff, BitVec.toNat_ofNat]; omega
    · rw [h5, BitVec.toNat_ofNat]; omega
    · -- a word differs, `a[k] < b[k]`: the probe is the new base
      have hne : a[k] ≠ b[k] := fun e => hc_1 (by rw [e17, e5, e])
      rw [e17, e5, ult_ofNat_eq_zero hak hbk] at hc
      refine hk _ (fun x h5 h6 h7 h15 h16 h17 h19 => by
        simp only [updReg, h5, h6, h7, h15, h16, h17, h19, ↓reduceIte]) ?_
      simp only [updReg, reduceCtorEq, ↓reduceIte, hcmp hne, decide_eq_true (not_not.1 hc)]
    · -- a word differs, not below: the base stays
      have hne : a[k] ≠ b[k] := fun e => hc_1 (by rw [e17, e5, e])
      rw [e17, e5, ult_ofNat_eq_zero hak hbk] at hc
      refine hk _ (fun x h5 h6 h7 h15 h16 h17 h19 => by
        simp only [updReg, h5, h6, h7, h15, h16, h17, h19, ↓reduceIte]) ?_
      simp only [updReg, reduceCtorEq, ↓reduceIte, hcmp hne, decide_eq_false hc, Bool.false_eq_true]
    · -- equal words, more left: the next word
      have he : a[k] = b[k] := (ofNat_inj hak hbk).1 (by rw [← e17, ← e5]; exact hc_1)
      have hdec : (r .x16 + 18446744073709551615#64).toNat = n := by
        rw [Rv64mc.ProofF.Heap.toNat_neg (k := 1) rfl (by rw [h16, BitVec.toNat_ofNat]; omega), h16,
          BitVec.toNat_ofNat]; omega
      have hn0 : n ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [hdec, h0]; rfl))
      refine ih (k + 1) _ (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ fun r'' hK h19 => hk r''
        ((KeepCmp.refl r |>.upd _ (by simp) |>.upd _ (by simp) |>.upd _ (by simp) |>.upd _ (by simp)
          |>.upd _ (by simp)).trans hK) ?_
      · simp only [updReg, reduceCtorEq, ↓reduceIte, h17, BitVec.ofNat_add_ofNat, Nat.mul_add, Nat.add_assoc]
      · simp only [updReg, reduceCtorEq, ↓reduceIte, h5, BitVec.ofNat_add_ofNat, Nat.mul_add, Nat.add_assoc]
      · simp only [updReg, reduceCtorEq, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        rw [hdec, BitVec.toNat_ofNat]; omega
      · simp only [updReg, reduceCtorEq, ↓reduceIte, h15]
      · simp only [updReg, reduceCtorEq, ↓reduceIte, h10]
      · rw [h19, hcmp' he]; simp only [updReg, reduceCtorEq, ↓reduceIte]
    all_goals
      have he : a[k] = b[k] := (ofNat_inj hak hbk).1 (by rw [← e17, ← e5]; exact hc_1)
      have hn0 : n = 0 := by
        have := congrArg BitVec.toNat hc_2
        rw [Rv64mc.ProofF.Heap.toNat_neg (k := 1) rfl (by rw [h16, BitVec.toNat_ofNat]; omega), h16,
          BitVec.toNat_ofNat] at this
        have : (0#64 : Word).toNat = 0 := rfl
        omega
      have hla : a.length < 2 ^ 64 := by omega
      have hlb : b.length < 2 ^ 64 := by omega
      rw [h15, h10, ult_ofNat_eq_zero hla hlb] at hc
      have hend : cmpFrom a b k = decide (a.length < b.length) := by
        rw [hcmp' he, cmpFrom]; simp only [show ¬ (k + 1 < a.length ∧ k + 1 < b.length) by omega, ↓reduceDIte]
      refine hk _ (fun x h5 h6 h7 h15 h16 h17 h19 => by
        simp only [updReg, h5, h6, h7, h15, h16, h17, h19, ↓reduceIte]) ?_
    · simp only [updReg, reduceCtorEq, ↓reduceIte, hend, decide_eq_true (not_not.1 hc)]
    · simp only [updReg, reduceCtorEq, ↓reduceIte, hend, decide_eq_false hc, Bool.false_eq_true]
end Rv64mc.ProofF.Layout.AddScaled
