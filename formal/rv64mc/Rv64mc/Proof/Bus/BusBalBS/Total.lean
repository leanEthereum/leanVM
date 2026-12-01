/-
  Rv64mc.Proof.Bus.BusBalBS.Total

  **`verify_bus_balance` never aborts, its claims apart from their buffer** (`totalBS`): `specBS` from the parts'
  statements, part A with the claims apart (`PartAS`), parts B and C over the join parameter
  `J := JCl m (regs .x11) top ∧ SP top 4` (`BusBalBC.PartBG`, `PartCG`, `keepJ_and`), the error paths over the `Err`
  tag (`BusBalBC.ErrStmtG`, `errCont_of`), the result's stores and the epilogue with the claims apart (`OkStmtS`,
  `FinStmtS`). The heap use is `bbB` (`withinS`), as under `BusBalBC.specBC`.

  ## Main results

  * `totalBS`, `withinS`
-/

import Rv64mc.Proof.Bus.BusBalBS.Defs
import Rv64mc.Proof.Bus.BusBalBC.Total

namespace Rv64mc.Proof.Bus.BusBalBS

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalB (PreB FInvB bbB)
open Rv64mc.Proof.Bus.BusBalT (Ctx Out)
open Rv64mc.Proof.Bus.BusBalBC
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

/-- **`verify_bus_balance` never aborts, its claims apart from their buffer**: `specBS`, from the statements of its
    parts. -/
theorem totalBS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1152 ≤ need) (hA : PartAS env p i need) (hB : PartBG env p i need)
    (hC : PartCG env p i need) (hE : ErrStmtG env p i need) (hO : OkStmtS env p i need)
    (hF : FinStmtS env p i need) : specBS env p i need := by
  rv_autoT hp stop [28] with [(by omega : env.stackLimit.toNat + 1152 ≤ top.toNat)]
  have hCt : Ctx env top regs m := hpre_2 ▸ hpre_6
  have hCB : BusBalB.CtxB env top regs m := hpre_2 ▸ hpre_9
  have hfin := hF hk hpre_3 hpre_10 hpre_11 hpre_2
  have herr := errCont_of hE (F := FInvBS env _ top regs m)
    (fun _ _ h ht => ⟨⟨⟨h, fun hne => absurd ht hne⟩, fun hne => absurd ht hne⟩, fun hne => absurd ht hne⟩)
    hpre_3 hpre_11 hCt hfin
  have hJ := keepJ_and (keepJ_JCl (m := m) (la := regs .x11) (top := top) (by omega)) (keepJ_SP (n := 4) (by omega))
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

/-- **`verify_bus_balance`'s heap use** under the fifth contract: `NEXT` at most `bbB` bytes higher. -/
theorem withinS {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specBS env p i need)
    (hl : ∀ hE, specBS (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostBS env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + bbB) Out :=
  HoldsT.within (Pre := PreB) (B := fun _ _ => bbB) h hl fun _ _ _ _ _ h hE => BusBalB.PD.preB_lower h hE

end Rv64mc.Proof.Bus.BusBalBS

/-- info: 'Rv64mc.Proof.Bus.BusBalBS.totalBS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBS.totalBS

/-- info: 'Rv64mc.Proof.Bus.BusBalBS.withinS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBS.withinS
