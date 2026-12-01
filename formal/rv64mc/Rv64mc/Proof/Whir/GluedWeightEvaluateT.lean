/-
  Rv64mc.Proof.Whir.GluedWeightEvaluateT

  `GluedWeight::evaluate` is safe (`specT`): from the result's slot (`a0`, 24 bytes) and the weight (`a1`, 56 bytes)
  in windows, aligned and owned, the point `x` (`a2`, `a3`) `OwnSlice`, and, by the weight's tag, an `Ood` weight's
  point `OwnSlice` or a `Queries` weight's two slices `SliceN`, it returns writing at most the slot, or ends the run
  with `a0 = 2`. Safety only: the partial contract's value (`GluedWeightEvaluate.ok`) rests on `induced_weight`'s
  partial contract, which no proof gives (`InducedWeightT` is safety only), so it is owed with it.

  ## Main definitions

  * `PreT`, `specT`

  ## Main results

  * `total`
-/

import Rv64mc.Proof.Whir.InducedWeightT
import Rv64mc.Proof.Multilinear.EqEvalSafeT
import Rv64mc.Gen.Tmpl.Verifier.Whir.GluedWeight.Evaluate

namespace Rv64mc.Proof.Whir.GluedWeightEvaluateT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Whir.InducedWeightT (SliceN)
open Rv64mc.Gen.Verifier.Whir.GluedWeight.Evaluate (Link tmpl)

/-- The total precondition: the slot (`a0`, 24 bytes) and the weight (`a1`, 56 bytes) in windows, 8-byte aligned,
    owned; the point (`a2`, `a3`) `OwnSlice`; an `Ood` weight (tag the niche `-1`) its point (`a1 + 16`, `a1 + 24`)
    `OwnSlice`; a `Queries` weight its queries (`a1 + 8`, `a1 + 16`, 8-byte elements) and weights (`a1 + 32`,
    `a1 + 40`, 16-byte elements) `SliceN`. -/
def PreT (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  InWin env (regs .x10) 24 ∧ (regs .x10).toNat % 8 = 0 ∧ env.Owned m (regs .x2) (regs .x10) 24 ∧
    InWin env (regs .x11) 56 ∧ (regs .x11).toNat % 8 = 0 ∧ env.Owned m (regs .x2) (regs .x11) 56 ∧
    OwnSlice env m (regs .x2) (regs .x12) (regs .x13).toNat ∧
    (m.getMem (regs .x11) = 18446744073709551615#64 →
      OwnSlice env m (regs .x2) (m.getMem (regs .x11 + 16#64)) (m.getMem (regs .x11 + 24#64)).toNat) ∧
    (m.getMem (regs .x11) ≠ 18446744073709551615#64 →
      SliceN env (m.getMem (regs .x11 + 8#64)) (m.getMem (regs .x11 + 16#64)) 8 ∧
        SliceN env (m.getMem (regs .x11 + 32#64)) (m.getMem (regs .x11 + 40#64)) 16)

/-- **The total contract of `GluedWeight::evaluate`**: from `PreT` it returns, writing at most the slot
    (`SretOut`), or ends the run with `a0 = 2`. -/
def specT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (fun _ _ _ _ => True) (SretOut Layouts.ResultE.byteSize) (Stop := AbortStop)

set_option rv_sym.heap true in
/-- **`GluedWeight::evaluate` is safe.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needI needE : Nat} (hnI : needI ≤ need) (hnE : 16 + needE ≤ need)
    (hiw : InducedWeightT.specT env p L.inducedWeight.idx needI)
    (heq : Multilinear.EqEvalOwnT.specT env p L.eqEval.idx needE) : specT env p i need := by
  have heq' := Multilinear.EqEvalSafeT.eqSafe heq
  rv_autoT hp with [hL] using [hiw, heq']
  · have hlay := env.layout
    have h16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rcases hpre_15 hc with h0 | ⟨⟨ho1, ho2⟩, hw, ha⟩
    · exact .inl h0
    · refine .inr ⟨⟨?_, ho2⟩, hw, ha⟩
      rw [Tactic.next_setMem (Tactic.ne_of_toNat (by rw [h16]; omega)),
        Tactic.next_setMem (Tactic.ne_of_toNat (by rw [h8]; omega))]
      rw [hpre_2] at ho1
      omega
  · exact (hpre_16 hc).1
  · exact (hpre_16 hc).2

end Rv64mc.Proof.Whir.GluedWeightEvaluateT

/-- info: 'Rv64mc.Proof.Whir.GluedWeightEvaluateT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.GluedWeightEvaluateT.total
