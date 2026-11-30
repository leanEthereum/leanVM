/-
  Rv64mc.Proof.Bus.BusBalBC.Total

  **`verify_bus_balance` never aborts, with its claims** (`totalBC`): `specBC` from the parts' statements, part A
  with the claims (`PartAC`), parts B and C over the join parameter `J := JCl m (regs .x11) top` (`PartBG`,
  `PartCG`, `keepJ_JCl`), the error paths over the `Err` tag (`ErrStmtG`, `errCont_of`), the result's stores and the
  epilogue with the claims (`OkStmtC`, `FinStmtC`). The heap use is `bbB` (`withinC`).

  ## Main results

  * `totalBC`, `withinC`
-/

import Rv64mc.Proof.Bus.BusBalBC.Defs
import Rv64mc.Proof.Bus.BusBalB.PDLower

namespace Rv64mc.Proof.Bus.BusBalBC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalB (PreB FInvB bbB)
open Rv64mc.Proof.Bus.BusBalT (Ctx Out)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

/-- **`verify_bus_balance` never aborts, with its claims**: `specBC`, from the statements of its parts. -/
theorem totalBC (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1152 ≤ need) (hA : PartAC env p i need) (hB : PartBG env p i need)
    (hC : PartCG env p i need) (hE : ErrStmtG env p i need) (hO : OkStmtC env p i need)
    (hF : FinStmtC env p i need) : specBC env p i need := by
  rv_autoT hp stop [28] with [(by omega : env.stackLimit.toNat + 1152 ≤ top.toNat)]
  have hCt : Ctx env top regs m := hpre_2 ▸ hpre_6
  have hCB : BusBalB.CtxB env top regs m := hpre_2 ▸ hpre_9
  have hfin := hF hk hpre_3 hpre_10 hpre_11 hpre_2
  have herr := errCont_of hE (F := FInvBC env _ top regs m)
    (fun _ _ h ht => ⟨⟨h, fun hne => absurd ht hne⟩, fun hne => absurd ht hne⟩) hpre_3 hpre_11 hCt hfin
  have hJ := keepJ_JCl (m := m) (la := regs .x11) (top := top) (by omega)
  refine hA hpre_3 hpre_10 hpre_11 hCt hCB herr
    (hB hJ hpre_3 hpre_10 hpre_11 hCt hCB herr
    (hC hJ hpre_3 hpre_10 hpre_11 hCt hCB herr
      (hO hpre_3 hpre_10 hpre_11 hCt hCB hfin))) _ _
    ⟨⟨rfl, rfl, rfl, rfl, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
  iterate 3 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hCt.tT.frameF hCt.tO (by rv_closeT) hpre_5 (by omega)).1
  · exact (hCt.tT.frameF hCt.tO (by rv_closeT) hpre_5 (by omega)).2.1
  · exact (hCt.tT.frameF hCt.tO (by rv_closeT) hpre_5 (by omega)).2.2
  · have hT := hCt.hT
    have hG := hCB.gr
    unfold Transcript.TranscriptOkB.Ground at hG ⊢
    repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    exact hG
  · have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
    repeat rw [BusBalT.next_slot hlim (by decide)]
    exact Nat.le_refl _

/-- **`verify_bus_balance`'s heap use** under the fourth contract: `NEXT` at most `bbB` bytes higher. -/
theorem withinC {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specBC env p i need)
    (hl : ∀ hE, specBC (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostBC env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + bbB) Out :=
  HoldsT.within (Pre := PreB) (B := fun _ _ => bbB) h hl fun _ _ _ _ _ h hE => BusBalB.PD.preB_lower h hE

end Rv64mc.Proof.Bus.BusBalBC

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.totalBC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.totalBC

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.withinC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.withinC
