/-
  Rv64mc.Proof.WalkW.Exits

  `walk`'s three exits through drop glue for its functional contract: `WalkT.e236`, `e192` and `e712` (`Drops.lean`)
  re-run with the exit's `RetW` carried. Each drop glue writes nothing at or above `sp` (`MemOk.call_below`), and the
  result is at or above `top` (`Ctx.hS`), so the result's tag, and with it `RetW`, is kept (`RetW.keep_above`).

  ## Main results

  * `RetW.keep`, `RetW.keep_above`, `e236W`, `e192W`, `e712W`
-/

import Rv64mc.Proof.WalkW.Defs
import Rv64mc.Proof.WalkT.Drops

namespace Rv64mc.Proof.WalkW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open LeanVM.Protocol.Compile Rv64mc.Proof.WalkT
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env} {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {regs : Reg → Word}
  {M X : MachineState}

/-- **`RetW` kept** by a memory with the result's tag word unchanged. -/
theorem RetW.keep (h : RetW bc pi pf regs M)
    (hk : X.getMem (regs .x10 + BitVec.ofNat 64 Layouts.ResultSummary.tagOffset) =
      M.getMem (regs .x10 + BitVec.ofNat 64 Layouts.ResultSummary.tagOffset)) : RetW bc pi pf regs X := by
  unfold RetW Spec.Walk.ResultOkAt at *
  rw [hk]
  exact h

/-- **`RetW` kept** by a memory unchanged from `top - F` up, the result at or above `top`. -/
theorem RetW.keep_above {top : Word} {F : Nat} (h : RetW bc pi pf regs M) (hS : top.toNat ≤ (regs .x10).toNat)
    (hk : ∀ a : Word, top.toNat - F ≤ a.toNat → X.getMem a = M.getMem a) : RetW bc pi pf regs X :=
  h.keep (hk _ (by simp only [Layouts.ResultSummary.tagOffset, BitVec.add_zero]; omega))

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The `Layout`'s drop** (labels 236 to 239): from `X236W`, the drop glue of `Layout` (70), then `X201W`. -/
theorem e236W (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD : Nat} (hnD : 1264 + needD ≤ need)
    (hdl : Runtime.DropLayoutT.SpecT env p L.dropGlueLayout.idx needD) : E236W env p i need := by
  intro bc pi pf Q ret top rest regs m hstop hstk hal hW h2 hC _ _ houts R M hI
  have g201 : Goes env p i Q ret top rest regs m 402 (X201W bc pi pf) := houts (402, X201W) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR, hM⟩, lm, hLay⟩, hRet⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR houts
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have ea : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
  have hst : env.Static M := hM.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  have hd := dropPre (s := top + 18446744073709550352#64) hLay (.inr ⟨by omega, by omega⟩) (by omega)
    ⟨.inr (by omega), by omega⟩
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := hd
  rv_introT hR'
  rv_symT hp stop [402] with [hL, hlim] using [hdl]
  rotate_right
  · obtain ⟨hM1, hk1⟩ := hM.call_below slots (by omega) hlim esp hret1_14 keep1_1 hret1_16 hret1_15
    exact g201 _ _ ⟨⟨rfl, hM1⟩, hRet.keep_above hC.hS hk1⟩
  exacts [d1.1, d1.2, d2, d4, d5, d6, d7, d8]

/-- **The bus forms' drop** (labels 192 to 196): from `X192W`, the drop glue of `Vec<Vec<Form>>` (69), then
    `X236W`. -/
theorem e192W (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD : Nat} (hnD : 1264 + needD ≤ need)
    (hdv : Runtime.DropSliceT.DropSliceSpecT env 24 p L.dropGlueVecVecForm.idx needD) : E192W env p i need := by
  intro bc pi pf Q ret top rest regs m hstop hstk hal hW h2 hC _ _ houts R M hI
  have g236 : Goes env p i Q ret top rest regs m 472 (X236W bc pi pf) := houts (472, X236W) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨⟨hR, hM⟩, lm, hLay⟩, hBf⟩, hRet⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR houts
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have ea : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
  have hst : env.Static M := hM.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  rv_introT hR'
  rv_symT hp stop [472] with [hL, hlim] using [hdv]
  rotate_right
  · obtain ⟨hM1, hk1⟩ := hM.call_below slots (by omega) hlim esp hret1_14 keep1_1 hret1_16 hret1_15
    refine g236 _ _ ⟨⟨⟨rfl, hM1⟩, lm, hLay.keep hret1_14.1 (fun b hb => hret1_14.getMem_below_next hnx hb id)
      (fun b h1 h2 => hk1 b (by omega)) (by omega)⟩, hRet.keep_above hC.hS hk1⟩
  exact hBf

/-- **The stack claims' drop** (labels 712 to 716): from `X712W`, the drop glue of `Vec<(StackWeight, E)>` (68),
    then `X192W`. -/
theorem e712W (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD : Nat} (hnD : 1264 + needD ≤ need)
    (hdv : Runtime.DropT.DropSpecT env p L.dropGlueVecTStackWeightEE.idx needD) : E712W env p i need := by
  intro bc pi pf Q ret top rest regs m hstop hstk hal hW h2 hC _ _ houts R M hI
  have g192 : Goes env p i Q ret top rest regs m 384 (X192W bc pi pf) := houts (384, X192W) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨⟨hR, hM⟩, lm, hLay⟩, hBf⟩, hRet⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR houts
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have ea : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
  have hst : env.Static M := hM.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  rv_introT hR'
  rv_symT hp stop [384] with [hL, hlim] using [hdv]
  obtain ⟨hM1, hk1⟩ := hM.call_below slots (by omega) hlim esp hret1_14 keep1_1 hret1_16 hret1_15
  have k78 := hk1 (top + 18446744073709550472#64) (by tn)
  have k80 := hk1 (top + 18446744073709550480#64) (by tn)
  refine g192 _ _ ⟨⟨⟨⟨rfl, hM1⟩, lm, hLay.keep hret1_14.1 (fun b hb => hret1_14.getMem_below_next hnx hb id)
    (fun b h1 h2 => hk1 b (by omega)) (by omega)⟩, ?_⟩, hRet.keep_above hC.hS hk1⟩
  rw [k78, k80]
  exact hBf.mono hret1_14.1

end Rv64mc.Proof.WalkW

/-- info: 'Rv64mc.Proof.WalkW.e236W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkW.e236W

/-- info: 'Rv64mc.Proof.WalkW.e192W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkW.e192W

/-- info: 'Rv64mc.Proof.WalkW.e712W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkW.e712W
