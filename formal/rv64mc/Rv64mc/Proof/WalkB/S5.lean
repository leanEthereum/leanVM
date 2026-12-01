/-
  Rv64mc.Proof.WalkB.S5

  **`walk`'s part `S5X` with no abort** (template labels 285 to 524, `DefsX.S5X`): from `I285X`, the head and the
  column claims' loop (`s5bB`, to `I382B` or `X192`), then the public input's point and its two claims (`c1B`,
  `c2B`, `d1B`, `d2aB`, `d2bB`), to `I524X` or `X192`. The callees' contracts are the hypotheses, each the statement
  of a `Table` theorem: `clone` (`BoolB1a3.cloneEW`), `do_reserve_and_handle` (`BoolB1a.doReserveW`),
  `Sponge::sample` (`BoolB1c.sampleW`), `Digest::halves` (`BoolB3b.digestHalvesW`), `committed`
  (`BoolB3b.committedW` and `LayoutLeafT.committed`), `from_elem` (`BoolB1a3.fromElemEW`), `multilinear_eval::<K>`
  (`BoolB1bI.multilinearEvalKW`), `grow_one<ColumnClaim>` (`BoolB1a2.growOneColumnClaimW`). No abort is accepted:
  the range's `panic_bounds_check` (the public point empty) is refuted, every allocation is within `cS5`.

  ## Main results

  * `s5X`
-/

import Rv64mc.Proof.WalkB.S5TE

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Goes X192)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

/-- **`S5X`**: `walk`'s part `S5` with no abort, from `I285X` to `I524X` or `X192`. -/
theorem s5X (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needR needS needH needM needF needE needG : Nat} (hn : 1264 ≤ need)
    (hnC : 1264 + needC ≤ need) (hnR : 1264 + needR ≤ need) (hnS : 1264 + needS ≤ need)
    (hnH : 1264 + needH ≤ need) (hnM : 1264 + needM ≤ need) (hnF : 1264 + needF ≤ need)
    (hnE : 1264 + needE ≤ need) (hnG : 1264 + needG ≤ need)
    (hcl : HoldsT env p L.clone.idx needC (Runtime.CloneB.ClonePreB env 16)
      (fun regs m r' m' => Runtime.CloneT.ClonePostT env 16 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.CloneB.cloneBudget 16 regs m) SretVecOut)
    (hdr : HoldsT env p L.doReserveAndHandleGlobal.idx needR (Runtime.GrowAmortizedB.GrowPreB env)
      (fun regs m r' m' => Runtime.DoReserveB.DoReservePostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.GrowAmortizedB.gaBudget regs m) GrowOut)
    (hsa : HoldsT env p L.sample.idx needS (Transcript.SampleT.PreT env)
      (fun r m r' m' => Transcript.SampleB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Sample.Out)
    (hhv : HoldsT env p L.halves.idx needH (WalkT.HvSafePre env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) Rv64mc.Spec.Hash.DigestHalves.Out)
    (hcmF : Layout.CommittedT.specT env p L.committed.idx needM)
    (hcmW : HoldsT env p L.committed.idx needM (CmPreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) Spec.Layout.Committed.Out)
    (hfe : HoldsT env p L.fromElemGlobal.idx needF (Runtime.FromElemB.FromElemPreB env)
      (fun regs m r' m' => Runtime.CloneT.ClonePostT env 16 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.FromElemB.feBudget regs m) SretVecOut)
    (hme : HoldsT env p L.multilinearEvalK.idx needE (Multilinear.MultilinearEvalKB.PreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + Multilinear.MultilinearEvalKB.mlkBudget)
      (Rv64mc.Spec.Whir.SretOut 24))
    (hgo : HoldsT env p L.rawVecColumnClaim_GrowOne.idx needG
      (Runtime.GrowOneB.GrowOnePreB env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize)
      (fun regs m r' m' => Runtime.GrowOneB.GrowOnePostB env Layouts.ColumnClaim.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat +
          Runtime.GrowOneB.growOneBudget Layouts.ColumnClaim.byteSize regs m) GrowOut) :
    S5X env p i need := by
  intro Q ret top rest regs m hstk hal hW _ hC hCB houts
  have gE : Goes env p i Q ret top rest regs m 1048 I524X := houts (1048, I524X) (by simp)
  have g192 : Goes env p i Q ret top rest regs m 384 X192 := houts (384, X192) (by simp)
  exact s5bB p i L hp hL hn hnC hnR hcl hdr hstk hal hW hC hCB g192 fun c0 q0 rq rn Ms La bc hH hRS hSB =>
    c1B p i L hp hL hnS hnH hnM hsa hhv hcmF hcmW hstk hal hW hC hH hSB g192
      (c2B p i L hp hL hnF hnC hnE hfe hcl hme hstk hal hW hC hCB hH hSB
        (d1B p i L hp hL hnG hgo hstk hal hW hC hCB hH hSB g192
          (d2aB p i L hp hL hnC hnE hcl hme hstk hal hW hC hCB hH hSB g192
            (d2bB p i L hp hL hnG hgo hstk hal hW hC hCB hH hRS hSB gE))))

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.s5X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.s5X
