/-
  Rv64mc.Proof.Keccak.VerifyLayerT.Iota

  The checked branch's parts of `verify_layer`'s total proof (`VerifyLayerT`): the projected sum (`p68`, `E::sum`
  over the outer range), the segments' `eq_kernel` (`p86`), the segment count (`p112`), the loop over the segments
  (`loopA`, `loopB`), `kappa`'s sum (`p260`) and the product check (`p274`).

  ## Main definitions

  * `Saved1`, `K86`

  ## Main results

  * `p68`
-/

import Rv64mc.Proof.Keccak.VerifyLayerT.Head

namespace Rv64mc.Proof.Keccak.VerifyLayerT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (HdrV)
open Rv64mc.Gen.Verifier.Keccak.VerifyLayer (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- The projected sum (instructions 34 to 42): `E::sum` over the outer range, its iterator at `sp + 0xa0`. -/
theorem p68 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hnR : 720 + needR ≤ need)
    (hsr : Field.ESumRangeT.SumSafeT env p L.sumMapRangeUsizeVerifyLayerClosure0.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, Kp top regs R ∧ BaseM env ret top regs m M ∧ ProdV env top M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 86, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Kp top regs R ∧ BaseM env ret top regs m M ∧ ProdV env top M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 68, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hV⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hCl := claim_keep hB hC (by omega)
  have hmu := tabW_of_vec hCl.2.2.1 hnM
  have hpr := tabW_of_vec hV hnM
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpr
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hCl (And.intro hmu hpr))))
  clear hB hV hCl hmu hpr
  rv_symT hp stop [86] with [hL, hlim] using [hsr]
  all_goals obtain ⟨hB, hV, -, hmu, hpr⟩ := hX.down
  · simp (disch := first | decide | omega | (apply claim_out hC hlim hnx; decide)) only [
      Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, getMem_setMem_frame]
    exact hmu
  · simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
      MachineState.getMem_setMem_eq]
    exact hpr
  have hB4 := base_slot' (v := 47#64) (base_slot' (v := 0#64) (base_slot' (v := top + 18446744073709550936#64)
    (base_slot' (v := regs .x15) hB hC.tO hlim hnx (a := top + 18446744073709551056#64) (by tn) (by tn))
    hC.tO hlim hnx (a := top + 18446744073709551064#64) (by tn) (by tn)) hC.tO hlim hnx
    (a := top + 18446744073709551072#64) (by tn) (by tn)) hC.tO hlim hnx (a := top + 18446744073709551080#64)
    (by tn) (by tn)
  obtain ⟨hB1, rd⟩ := base_none hB4 hC hlim hret1_14 hret1_16 hret1_15 keep1_1 keep1_2
  have hn4 : (env.next M).toNat ≤ (env.next m1).toNat := by
    have := hret1_14.1
    simp (disch := first | exact hlim | decide) only [next_setMem_frame] at this
    exact this
  exact hok _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hB1, vec_keep3 hV hn4
    (by kept rd) (by kept rd) (by kept rd)⟩

end Rv64mc.Proof.Keccak.VerifyLayerT
