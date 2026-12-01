/-
  Rv64mc.Proof.Bus.BusBalB.PDTotal

  **`verify_bus_balance` (index 48) never aborts** (`totalB`, of `specB`), from its four parts' statements: the
  prologue's thirteen saved registers as `BusBalT.total`'s, then `PartA`, `PartB`, `PartC` (hypotheses) and part D
  (`okB`, `finB`, `errB`) in order. `within` is the heap use, from `preB_lower` (`PDLower`).

  ## Main results

  * `totalB`, `within`
-/

import Rv64mc.Proof.Bus.BusBalB.PDOk
import Rv64mc.Proof.Bus.BusBalB.PDFin
import Rv64mc.Proof.Bus.BusBalB.PDErr
import Rv64mc.Proof.Bus.BusBalB.PDLower

namespace Rv64mc.Proof.Bus.BusBalB.PD

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx Out)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

/-- **`verify_bus_balance` never aborts**: `specB`, from the statements of parts A, B and C. -/
theorem totalB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1152 ≤ need) (hA : PartA env p i need) (hB : PartB env p i need)
    (hC : PartC env p i need) : specB env p i need := by
  rv_autoT hp stop [28] with [(by omega : env.stackLimit.toNat + 1152 ≤ top.toNat)]
  have hCt : Ctx env top regs m := hpre_2 ▸ hpre_6
  have hCB : CtxB env top regs m := hpre_2 ▸ hpre_9
  have hfin := finB env p i L hp hn hk hpre_3 hpre_10 hpre_11 hpre_2
  have herr := errB env p i L hp hn hpre_3 hpre_11 hCt hfin
  refine hA hpre_3 hpre_10 hpre_11 hCt hCB hfin herr
    (hB hpre_3 hpre_10 hpre_11 hCt hCB hfin herr
    (hC hpre_3 hpre_10 hpre_11 hCt hCB hfin herr
      (okB env p i L hp hn hpre_3 hpre_10 hpre_11 hCt hCB hfin))) _ _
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

/-- **`verify_bus_balance`'s heap use**: `NEXT` at most `bbB` bytes higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostB env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + bbB) Out :=
  HoldsT.within (Pre := PreB) (B := fun _ _ => bbB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Bus.BusBalB.PD

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PD.totalB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PD.totalB
