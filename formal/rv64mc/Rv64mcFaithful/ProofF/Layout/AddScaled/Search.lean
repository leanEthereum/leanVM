/-
  Rv64mcFaithful.ProofF.Layout.AddScaled.Search

  **The binary search's loop** (labels 117 to 146): from a probe's result (`probe`), the size halved and the base
  moved (labels 117 to 119), until one element is left (out to label 87), by strong induction on the size. The base
  it leaves in `x19` is `Model.partitionLoop` of `self`'s monomials, the predicate `· < b`.

  ## Main results

  * `predAt_lt`, `search_loop`
-/

import Rv64mcFaithful.ProofF.Layout.AddScaled.Probe

namespace Rv64mc.ProofF.Layout.AddScaled

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.GenF.Verifier.Layout.Form.AddScaled (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {top : Word} {m0 : MachineState}
  {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

theorem predAt_lt {ms : List (List Nat)} {b : List Nat} {j : Nat} (h : j < ms.length) :
    Model.predAt ms (fun m => decide (m < b)) j = decide (ms[j] < b) := by
  simp [Model.predAt, List.getElem?_eq_getElem h]

set_option linter.unusedSimpArgs false in
/-- **The binary search's loop** (label 120): `size ≥ 2` elements from `base` left; out at label 87 with `x19`
`partitionLoop ms (· < b) size base`. -/
theorem search_loop (F : Fx env p i L top m0) {M : MachineState} {ms : List (List Nat)} {b : List Nat}
    {ptr pb : Nat} (hm : MonosAt M ptr ms) (hb : b = [] ∨ UsizesAt M pb b) :
    ∀ (size base : Nat) (r : Reg → Word), 2 ≤ size → base + size ≤ ms.length →
      r .x12 = BitVec.ofNat 64 size → r .x13 = BitVec.ofNat 64 base → r .x8 = BitVec.ofNat 64 ptr →
      r .x10 = BitVec.ofNat 64 b.length → r .x11 = BitVec.ofNat 64 pb → r .x27 = 1#64 →
      (∀ r', KeepS r r' →
        r' .x19 = BitVec.ofNat 64 (Model.partitionLoop ms (fun m => decide (m < b)) size base) →
        At p i Q ret top rest 174 r' M) →
      At p i Q ret top rest 240 r M := by
  intro size
  induction size using Nat.strong_induction_on with
  | _ size ih =>
  intro base r hs hbs h12 h13 h8 h10 h11 h27 hk
  have hp := F.hp
  have hL := F.hL
  have hlen : ms.length < 2 ^ 40 := by obtain ⟨-, h1, h2, -⟩ := hm; omega
  refine probe F hm hb hs hbs h12 h13 h8 h10 h11 fun r1 hK1 e12 e13 e14 e19 => ?_
  have hmid : base + size / 2 < ms.length := by omega
  set base' := if ms[base + size / 2] < b then base + size / 2 else base with hb'
  have hb'le : base' ≤ base + size / 2 := by rw [hb']; split <;> omega
  have hpl : Model.partitionLoop ms (fun m => decide (m < b)) size base =
      Model.partitionLoop ms (fun m => decide (m < b)) (size - size / 2) base' := by
    rw [Model.partitionLoop]
    simp only [show 1 < size by omega, ↓reduceIte, predAt_lt hmid, hb']
    by_cases h : ms[base + size / 2] < b <;> simp [h]
  have esub : r1 .x12 - r1 .x14 = BitVec.ofNat 64 (size - size / 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [e12, h12, e14, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show size < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show size / 2 < 2 ^ 64 by omega)]
    omega
  have h27' : r1 .x27 = 1#64 := by rw [hK1 .x27 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide), h27]
  unfold At
  rv_symT hp stop [174, 240]
  · -- one element left: out
    refine hk _ (hK1.trans fun x h5 h6 h7 h12 h13 h14 h15 h16 h17 h19 => by
      simp only [updReg, h5, h6, h7, h12, h13, h14, h15, h16, h17, h19, ↓reduceIte]) ?_
    have hle : size - size / 2 ≤ 1 := by
      rw [esub, h27'] at hc
      exact (le_ofNat (x := size - size / 2) (y := 1) (by omega) (by decide)).1 hc
    simp only [updReg, reduceCtorEq, ↓reduceIte, e19, hpl]
    rw [Model.partitionLoop]
    simp only [show ¬ 1 < size - size / 2 by omega, ↓reduceIte]
  · -- more: the next probe
    have hgt : 1 < size - size / 2 := by
      rw [esub, h27'] at hc
      exact (lt_ofNat (x := 1) (y := size - size / 2) (by decide) (by omega)).1 hc
    refine ih (size - size / 2) (by omega) base' _ (by omega) (by omega)
      (by simp only [updReg, reduceCtorEq, ↓reduceIte, esub]) (by simp only [updReg, reduceCtorEq, ↓reduceIte, e19])
      (by simp only [updReg, reduceCtorEq, ↓reduceIte]
          rw [hK1 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide), h8])
      (by simp only [updReg, reduceCtorEq, ↓reduceIte]
          rw [hK1 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide), h10])
      (by simp only [updReg, reduceCtorEq, ↓reduceIte]
          rw [hK1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide), h11])
      (by simp only [updReg, reduceCtorEq, ↓reduceIte, h27']) fun r' hK' h19 => hk r' ?_ ?_
    · refine KeepS.trans hK1 (KeepS.trans ?_ hK')
      intro x h5 h6 h7 h12 h13 h14 h15 h16 h17 h19
      simp only [updReg, h5, h6, h7, h12, h13, h14, h15, h16, h17, h19, ↓reduceIte]
    · rw [h19, hpl]

end Rv64mc.ProofF.Layout.AddScaled
