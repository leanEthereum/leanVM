/-
  Rv64mc.Proof.WalkC.S5E

  `walk`'s combined part `S5` to the strengthened join `I524E` (`WalkC.S524Defs`): `S5Inner.s5bE` (the head and the
  rows' loop, to label 382) with its tail supplied, `c1C` (`sample`, `halves`, `committed(0)`), `c2C` (`from_elem`,
  the challenge stored, `clone`, the first `multilinear_eval::<K>`), `d1C` (the first public claim pushed), `d2aC`
  (the second clone and `multilinear_eval::<K>`), `d2bC` (the second public claim pushed, to `I524E`).

  The callees' contracts are hypotheses in their `Table` forms: the no-abort ones as `WalkB`'s parts take them
  (`Table/BoolB3d.lean`), the functional ones as `c1C`, `c2C` take them, and `clone`'s second functional contract
  `CloneEFP.CloneSpecP` (which gives `CloneEF.CloneSpecF`, `cloneF_of`).

  ## Main results

  * `cloneF_of`, `s5E`
-/

import Rv64mc.Proof.WalkC.S5Inner
import Rv64mc.Proof.WalkC.S5TFF

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Ctx)
open Rv64mc.Proof.WalkB (CtxB)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

/-- **`clone`'s second functional contract gives its first.** -/
theorem cloneF_of {p : Lprog (Op Reg) Reg} {j need : Nat} (h : Runtime.CloneEFP.CloneSpecP env p j need) :
    Runtime.CloneEF.CloneSpecF env p j need := fun es =>
  Isa.TContract.mono (h es) (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hP⟩, hc⟩ => ⟨⟨ha, hf, hs, hP.1⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)

/-- **`S5` functionally and with no abort, to `I524E`**: from `I285C`, the head, the rows' loop, the public input's
    two claims, to `I524E` at label 524, or `X192C`. -/
theorem s5E (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR needK needS needH needCm needF needE needG : Nat} (hn : 1264 ≤ need)
    (hnR : 1264 + needR ≤ need) (hnK : 1264 + needK ≤ need) (hnS : 1264 + needS ≤ need)
    (hnH : 1264 + needH ≤ need) (hnCm : 1264 + needCm ≤ need) (hnF : 1264 + needF ≤ need)
    (hnE : 1264 + needE ≤ need) (hnG : 1264 + needG ≤ need)
    (hdr : HoldsT env p L.doReserveAndHandleGlobal.idx needR (Runtime.GrowAmortizedB.GrowPreB env)
      (fun regs m r' m' => Runtime.DoReserveB.DoReservePostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.GrowAmortizedB.gaBudget regs m) GrowOut)
    (hcl : HoldsT env p L.clone.idx needK (Runtime.CloneB.ClonePreB env 16)
      (fun regs m r' m' => Runtime.CloneT.ClonePostT env 16 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.CloneB.cloneBudget 16 regs m) SretVecOut)
    (hF6 : Runtime.CloneEFP.CloneSpecP env p L.clone.idx needK)
    (hsa : HoldsT env p L.sample.idx needS (Transcript.SampleT.PreT env)
      (fun r m r' m' => Transcript.SampleB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Sample.Out)
    (hsaF : Sample.spec env p L.sample.idx needS)
    (hhv : HoldsT env p L.halves.idx needH (WalkT.HvSafePre env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) Rv64mc.Spec.Hash.DigestHalves.Out)
    (hhvF : Rv64mc.Spec.Hash.DigestHalves.spec env p L.halves.idx needH)
    (hcmF : Layout.CommittedT.specT env p L.committed.idx needCm)
    (hcmW : HoldsT env p L.committed.idx needCm (WalkB.CmPreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) Spec.Layout.Committed.Out)
    (hfe : HoldsT env p L.fromElemGlobal.idx needF (Runtime.FromElemB.FromElemPreB env)
      (fun regs m r' m' => Runtime.CloneT.ClonePostT env 16 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.FromElemB.feBudget regs m) SretVecOut)
    (hfeF : Runtime.FromElemEW.FnT env p L.fromElemGlobal.idx needF)
    (hme : HoldsT env p L.multilinearEvalK.idx needE (Multilinear.MultilinearEvalKB.PreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + Multilinear.MultilinearEvalKB.mlkBudget)
      (Rv64mc.Spec.Whir.SretOut 24))
    (hmeF : Multilinear.MultilinearEvalKW.FnT env p L.multilinearEvalK.idx needE)
    (hgo : HoldsT env p L.rawVecColumnClaim_GrowOne.idx needG
      (Runtime.GrowOneB.GrowOnePreB env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize)
      (fun regs m r' m' => Runtime.GrowOneB.GrowOnePostB env Layouts.ColumnClaim.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat +
          Runtime.GrowOneB.growOneBudget Layouts.ColumnClaim.byteSize regs m) GrowOut) :
    PartC env p i need 570 I285C [(1048, I524E), (384, X192C)] := by
  intro bc pi pf Q ret top rest regs m hstk hal hW h2 hC hCB hAl _ houts
  have gE := houts (1048, I524E) (by simp)
  have g192 := houts (384, X192C) (by simp)
  have hclF := cloneF_of hF6
  exact s5bE p i L hp hL hn hnR hnK hdr hcl hF6 bc pi pf hstk hal hW hC hCB g192
    fun c0 q0 rq rn Ms La bcL hH hRS hSB =>
      c1C p i L hp hL hnS hnH hnCm hsa hsaF hhv hhvF hcmF hcmW bc pi pf hstk hal hW h2 hC hAl hH hSB g192
        (c2C p i L hp hL hnF hnK hnE hfe hfeF hcl hclF hme hmeF bc pi pf hstk hal hW hC hCB hH hSB
          (d1C p i L hp hL hnG hgo bc pi pf hstk hal hW hC hCB hH hSB
            (d2aC p i L hp hL hnK hnE hcl hclF hme hmeF bc pi pf hstk hal hW hC hCB hH hSB
              (d2bC p i L hp hL hnG hgo bc pi pf hstk hal hW hC hCB hAl hH hRS hSB gE))))

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.s5E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.s5E
