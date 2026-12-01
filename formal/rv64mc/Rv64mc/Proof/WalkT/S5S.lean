/-
  Rv64mc.Proof.WalkT.S5S

  `walk`'s part `S5` (template labels 285 to 524) from `I285s`: the head and the column claims' loop (`s5ab`), the
  public input's point (`partC`) and its two claims (`partD`), to `I524a` (`s5sa`) or, forgetting `I524a`'s extra
  conjuncts, to `I524` (`s5s`), or `X192`, or the run ends. The callees' contracts are the hypotheses: `halves` and
  `committed` by the second contracts `hvSafe` and `cmSafe` (`S5Halves`, `S7Committed`), the others by their total
  contracts.

  ## Main results

  * `s5sa`, `s5s`
-/

import Rv64mc.Proof.WalkT.S5O
import Rv64mc.Proof.WalkT.S5C
import Rv64mc.Proof.WalkT.S5D2

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.CloneT (CloneSpecT)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

/-- **`S5` from `I285s` to `I524a`.** -/
theorem s5sa (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needR needS needH needM needF needB needE needG : Nat} (hn : 1264 ≤ need)
    (hnC : 1264 + needC ≤ need) (hnR : 1264 + needR ≤ need) (hnS : 1264 + needS ≤ need)
    (hnH : 1264 + needH ≤ need) (hnM : 1264 + needM ≤ need) (hnF : 1264 + needF ≤ need)
    (hnB : 1264 + needB ≤ need) (hnE : 1264 + needE ≤ need) (hnG : 1264 + needG ≤ need)
    (hcl : CloneSpecT env 16 p L.clone.idx needC)
    (hdr : Runtime.DoReserveT.DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR)
    (hsa : Transcript.SampleT.specT env p L.sample.idx needS)
    (hhv : HoldsT env p L.halves.idx needH (HvSafePre env) (fun _ _ _ _ => True) Rv64mc.Spec.Hash.DigestHalves.Out)
    (hcm : HoldsT env p L.committed.idx needM (CmPre env) (fun _ _ _ _ => True) Rv64mc.Spec.Layout.Committed.Out)
    (hfe : Runtime.FromElemT.FromElemSpecT env p L.fromElemGlobal.idx needF)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needB)
    (hme : Multilinear.MultilinearEvalKT.specT env p L.multilinearEvalK.idx needE)
    (hgo : Runtime.GrowOneT.GrowOneSpecT env 8 48 p L.rawVecColumnClaim_GrowOne.idx needG) :
    S5sa env p i need := by
  intro Q ret top rest regs m hstop hstk hal hW _ hC houts
  have gE : Goes env p i Q ret top rest regs m 1048 I524a := houts (1048, I524a) (by simp)
  have g192 : Goes env p i Q ret top rest regs m 384 X192 := houts (384, X192) (by simp)
  exact s5ab env p i L hp hL hn hnC hnR hcl hdr hstop hstk hal hW hC g192 fun c0 q0 rq rn Ms hH hRS =>
    partC env p i L hp hL hnS hnH hnM hnF hnB hnC hnE hsa hhv hcm hfe hpb hcl hme hstop hstk hal hW hC hH g192
      (partD env p i L hp hL hnG hnC hnE hgo hcl hme hstop hstk hal hW hC hH hRS g192 gE)

/-- **`S5` from `I285s` to `I524`** (`S5s`), from `s5sa`. -/
theorem s5s (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needR needS needH needM needF needB needE needG : Nat} (hn : 1264 ≤ need)
    (hnC : 1264 + needC ≤ need) (hnR : 1264 + needR ≤ need) (hnS : 1264 + needS ≤ need)
    (hnH : 1264 + needH ≤ need) (hnM : 1264 + needM ≤ need) (hnF : 1264 + needF ≤ need)
    (hnB : 1264 + needB ≤ need) (hnE : 1264 + needE ≤ need) (hnG : 1264 + needG ≤ need)
    (hcl : CloneSpecT env 16 p L.clone.idx needC)
    (hdr : Runtime.DoReserveT.DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR)
    (hsa : Transcript.SampleT.specT env p L.sample.idx needS)
    (hhv : HoldsT env p L.halves.idx needH (HvSafePre env) (fun _ _ _ _ => True) Rv64mc.Spec.Hash.DigestHalves.Out)
    (hcm : HoldsT env p L.committed.idx needM (CmPre env) (fun _ _ _ _ => True) Rv64mc.Spec.Layout.Committed.Out)
    (hfe : Runtime.FromElemT.FromElemSpecT env p L.fromElemGlobal.idx needF)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needB)
    (hme : Multilinear.MultilinearEvalKT.specT env p L.multilinearEvalK.idx needE)
    (hgo : Runtime.GrowOneT.GrowOneSpecT env 8 48 p L.rawVecColumnClaim_GrowOne.idx needG) :
    S5s env p i need := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts
  refine s5sa env p i L hp hL hn hnC hnR hnS hnH hnM hnF hnB hnE hnG hcl hdr hsa hhv hcm hfe hpb hme hgo hstop hstk hal
    hW h2 hC fun o ho => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl
  · exact fun R M h => houts (1048, I524) (by simp) R M h.1
  · exact houts (384, X192) (by simp)

end Rv64mc.Proof.WalkT

/-- info: 'Rv64mc.Proof.WalkT.s5sa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkT.s5sa

/-- info: 'Rv64mc.Proof.WalkT.s5s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkT.s5s
