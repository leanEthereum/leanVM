/-
  Rv64mc.Proof.Whir.VerifyWhirT.MidV

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 6c3: between the two pushes (template steps 555 to 573,
  program counters 1110 to 1148): two `E::mul`s, `RawVec<GluedClaim>::grow_one` when full, `glued`'s pointer
  reloaded.

  ## Main definitions

  * `KC`

  ## Main results

  * `p2_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.MidU

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Proof.Runtime.GrowOneT (GrowOneSpecT)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **Before the second push** (step 574): the stack pointer, `glued`'s length `x25` (one more than `x9`) below its
    capacity, its pointer `x20`, `x27` read from `sp + 0x130`, `KM`, `GM`. -/
def KC (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (R : Reg → Word)
    (X : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ R .x25 = vecLen X (top + 18446744073709551320#64) ∧
    R .x25 = R .x9 + 1#64 ∧ R .x20 = vecPtr X (top + 18446744073709551320#64) ∧
    R .x27 = X.getMem (top + 18446744073709551216#64) ∧
    (vecLen X (top + 18446744073709551320#64)).toNat < (vecCap X (top + 18446744073709551320#64)).toNat ∧
    KM env ret top regs m lv X ∧ GM env top m X

set_option rv_sym.heap true in
/-- **Room for the second claim** (steps 555 to 573). -/
theorem p2_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needG : Nat} (hnM : 704 + needM ≤ need) (hnG : 704 + needG ≤ need)
    (hmu : Field.EMulT.specT env p L.mul.idx needM)
    (hgo : GrowOneSpecT env Layouts.GluedClaim.byteAlign Layouts.GluedClaim.byteSize p
      L.rawVecGluedClaim_GrowOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hok : ∀ R X, KC env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1148, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, KB env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1110, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨h2, h25, h259, h26, h20, h27, hK, hG⟩
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hB := hK.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 (And.intro h25 (And.intro h26 h20))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hK (And.intro hG (And.intro h259 h27)))
  clear hK hG h259 h27
  rv_symT hp stop [1148] with [hL, hlim] using [hmu, hgo]
  all_goals
    obtain ⟨hK, hG, h259, h27⟩ := hX.down
    have hlay := env.layout
    obtain ⟨K1, G1⟩ := kg_call0 hK hG hO0 hlim htr hro hret1_14 hret1_18 hret1_15 keep1_1
    obtain ⟨K2, G2⟩ := kg_call0 K1 G1 hO0 hlim htr hro hret2_14 hret2_18 hret2_15 keep2_1
    have e912 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
    have kf : ∀ c : Word, 18446744073709550912 ≤ c.toNat → m2.getMem (top + c) = M.getMem (top + c) := fun c h =>
      by
        have e := fr_toNat' (top := top) h (by omega)
        rw [keep2_1 _ (Tactic.le_of_toNat (by omega)), keep1_1 _ (Tactic.le_of_toNat (by omega))]
    obtain ⟨p2, l2, c2⟩ := ghdr_eq kf
    have hle := hG.1.1.2.2
    obtain ⟨⟨-, ⟨-, -, hb2, hb2'⟩, -⟩, -⟩ := G2.1
    have h9 : vecLen M (top + 18446744073709551320#64) = R .x9 + 1#64 := h25 ▸ h259
  · refine hok _ _ ⟨rfl, l2.symm, h9, p2.symm, by rw [kf _ (by decide)]; exact h27, ?_, K2, G2⟩
    rw [l2, c2]
    exact Nat.lt_of_le_of_ne hle fun h => hc (BitVec.eq_of_toNat_eq h)
  all_goals try rw [show Layouts.GluedClaim.byteSize = 80 from rfl]
  · exact hb2.imp id fun ⟨_, h, _⟩ => h
  · exact hb2'
  · exact hb2
  · exact hb2'
  · obtain ⟨K3, G3, l3, c3⟩ := kg_grow K2 G2 hO0 hlim htr hro hret3_14 hret3_23 hret3_15 (fun a ha => by
      simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq,
        Runtime.GrowOne.rvPtrAt_eq, BitVec.add_assoc, BitVec.reduceAdd] at ha
      exact ha) keep3_1 ⟨hret3_16, hret3_17, hret3_18⟩ ⟨hret3_19, hret3_20, hret3_21, hret3_22⟩
    obtain ⟨-, -, -, pY, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 m3
    simp only [BitVec.reduceAdd] at pY
    have k3 : m3.getMem (top + 18446744073709551216#64) = m2.getMem (top + 18446744073709551216#64) :=
      keep3_1 _ (Tactic.le_of_toNat (by rw [e912]; tn)) fun ho => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq,
          Runtime.GrowOne.rvPtrAt_eq, BitVec.add_assoc, BitVec.reduceAdd] at ho
        rcases ho with h | h <;> exact absurd ((BitVec.add_right_inj top).1 h) (by decide)
    refine hok _ _ ⟨rfl, by rw [l3, l2]; rfl, h9, by rw [pY]; rfl, by rw [k3, kf _ (by decide)]; exact h27, ?_, K3,
      G3⟩
    rw [l3, l2, hc, ← c2]
    exact c3

end Rv64mc.Proof.Whir.VerifyWhirT
