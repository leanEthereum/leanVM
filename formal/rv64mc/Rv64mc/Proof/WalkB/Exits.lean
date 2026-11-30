/-
  Rv64mc.Proof.WalkB.Exits

  `walk`'s three exits through drop glue with no abort accepted (`PartB`): the `Layout`'s drop (`e236B`, `X236` to
  `X201`), the bus forms' drop (`e192B`, `X192` to `X236`) and the stack claims' drop (`e712B`, `X712` to `X192`).
  `WalkT`'s proofs (`WalkT/Drops.lean`) never read the abort hypothesis: the drop glues' contracts have no stopping
  set, so these are those proofs over `PartB`. The epilogue from `X201` is `WalkT.ret_ok`, which needs no abort
  hypothesis either.

  ## Main results

  * `e236B`, `e192B`, `e712B`
-/

import Rv64mc.Proof.WalkB.Defs
import Rv64mc.Proof.WalkT.Drops

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The `Layout`'s drop with no abort** (labels 236 to 239): from `X236`, the drop glue of `Layout` (70), then
    `X201`. -/
theorem e236B (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD : Nat} (hnD : 1264 + needD ≤ need)
    (hdl : Runtime.DropLayoutT.SpecT env p L.dropGlueLayout.idx needD) : E236B env p i need := by
  intro Q ret top rest regs m hstk hal hW h2 hC hCB houts R M hI
  have g201 : Goes env p i Q ret top rest regs m 402 X201 := houts (402, X201) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨hR, hM⟩, lm, hLay⟩ := hI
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
  · exact g201 _ _ ⟨rfl, (hM.call_below slots (by omega) hlim esp hret1_14 keep1_1 hret1_16 hret1_15).1⟩
  exacts [d1.1, d1.2, d2, d4, d5, d6, d7, d8]
/-- **The bus forms' drop with no abort** (labels 192 to 196): from `X192`, the drop glue of `Vec<Vec<Form>>` (69),
    then `X236`. -/
theorem e192B (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD : Nat} (hnD : 1264 + needD ≤ need)
    (hdv : Runtime.DropSliceT.DropSliceSpecT env 24 p L.dropGlueVecVecForm.idx needD) : E192B env p i need := by
  intro Q ret top rest regs m hstk hal hW h2 hC hCB houts R M hI
  have g236 : Goes env p i Q ret top rest regs m 472 X236 := houts (472, X236) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR, hM⟩, lm, hLay⟩, hBf⟩ := hI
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
    refine g236 _ _ ⟨⟨rfl, hM1⟩, lm, hLay.keep hret1_14.1 (fun b hb => hret1_14.getMem_below_next hnx hb id)
      (fun b h1 h2 => hk1 b (by omega)) (by omega)⟩
  exact hBf

/-- **The stack claims' drop with no abort** (labels 712 to 716): from `X712`, the drop glue of
    `Vec<(StackWeight, E)>` (68), then `X192`. -/
theorem e712B (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD : Nat} (hnD : 1264 + needD ≤ need)
    (hdv : Runtime.DropT.DropSpecT env p L.dropGlueVecTStackWeightEE.idx needD) : E712B env p i need := by
  intro Q ret top rest regs m hstk hal hW h2 hC hCB houts R M hI
  have g192 : Goes env p i Q ret top rest regs m 384 X192 := houts (384, X192) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR, hM⟩, lm, hLay⟩, hBf⟩ := hI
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
  refine g192 _ _ ⟨⟨⟨rfl, hM1⟩, lm, hLay.keep hret1_14.1 (fun b hb => hret1_14.getMem_below_next hnx hb id)
    (fun b h1 h2 => hk1 b (by omega)) (by omega)⟩, ?_⟩
  rw [k78, k80]
  exact hBf.mono hret1_14.1

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.e236B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.e236B

/-- info: 'Rv64mc.Proof.WalkB.e192B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.e192B

/-- info: 'Rv64mc.Proof.WalkB.e712B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.e712B
