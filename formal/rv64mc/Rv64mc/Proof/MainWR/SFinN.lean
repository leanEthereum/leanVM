/-
  Rv64mc.Proof.MainWR.SFinN

  `main`'s part `SFinW` on an input that does not decode (`sFinWN`), with no contract of `verify_execution` but its
  total one: `MainT.sFin`'s run, where the leftover check passing would put the decoder at `St.done` with no word left
  and so give `decodeInput words = some v` (`Tracks.done_nil`). So `main` takes `halt` (a stop), and the call of
  `verify_execution` and the verdict after it are never reached.

  ## Main results

  * `sFinWN`
-/

import Rv64mc.Proof.MainW.SFin

namespace Rv64mc.Proof.MainWR

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.WalkT (Inv Goes Ctx)
open Rv64mc.Proof.MainT (sp I237 veSealed)
open Rv64mc.Proof.MainW (SFinW X254W)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`SFinW` on an input that does not decode**: `halt` on the input left over; the rest is unreachable. -/
theorem sFinWN (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needV : Nat} (hnV : 416 + needV ≤ need) (hveT : WalkT.specT env p L.verifyExecution.idx needV)
    (hhalt : Aborts env p L.halt.idx 0) (words : List Word) (hnd : decodeInput words = none) :
    SFinW env words p i need := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  clear houts
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hCT := hC.mctx
  obtain ⟨hnm, hheap⟩ := hCT.numsS
  have hlay := env.layout
  have htop := hW.top_le
  obtain ⟨M0, ⟨hF, -⟩, v, -, ⟨pos, hDA⟩, -⟩ := id hI
  have hdec : R .x8 ≠ 0#64 := fun h0 => by
    have ht := hDA.2.2.2.2
    rw [hDA.len_eq_zero.1 h0] at ht
    rw [Tracks.done_nil ht] at hnd
    cases hnd
  have hR : R .x2 = top + 18446744073709551200#64 := hF.1
  have hMem := hF.2.1
  have hst : env.Static M := hMem.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hMem.1.2.1
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
  have hcode : M.code = m.code := hMem.2.1
  have hW' : Windows env (top + 18446744073709551200#64) M := (hW.after hMem.2.1 hMem.1.1).callee (by omega)
  have hve' := veSealed hveT (top := top)
  clear hF hDA hI
  rv_introT hR
  rv_symT hp stop [508] with [hL, hlim] using [hhalt, hve']
  all_goals exact absurd hc hdec

end Rv64mc.Proof.MainWR

/-- info: 'Rv64mc.Proof.MainWR.sFinWN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainWR.sFinWN
