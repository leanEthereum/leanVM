/-
  LeanVM.Compiler.Complete.ExecBody

  The block induction of one instance's tracked walk: every placed block runs tracked, given each
  control statement's tracked run from its blocks'.
-/

module

public import LeanVM.Compiler.Complete.ExecIte

/-!
# The block induction

`Run.lean`'s structural induction, tracked: a block is a statement then a block (`tl_cons`) or
empty (`tl_nil`); an instruction (`ts_op`) and a return (`ts_ret`) are tracked by A1's statements;
a branch runs tracked given its two blocks, a chain given its arms' blocks, and the calls, a loop
helper's closing call, a fused dispatch and `main`'s end as given (`Hite`, `Hchain`, `Hcall`,
`Hloop`, `Hdisp`, `Hhalt`).
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec

@[expose] public section

namespace IW

variable (X : IW) (ck : List (Opcode → ℕ)) (kret khalt : Prop)

/-- **What the block induction rests on**, at one instance. -/
structure BodyHyps : Prop where
  ok : X.Ok
  drain : DrainStmt
  op : OpTrackedStmt
  head : HeadTrackedStmt
  jump : JumpTrackedStmt
  ret : kret → ∃ rpc rfp, retRegs X.L (addressOfIndex X.fp) = some ⟨g ^ rpc, g ^ rfp⟩ ∧
    rpc < X.C.ops.size ∧ rfp < maxCells
  /-- The bump pointer once every callee ran is the instance's end. -/
  fnx : X.nxtOf X.bufs.length (calls X.es).length =
    X.I.cur + (X.I.t.total X.W.fsB - X.I.t.block X.W.fsB X.W.core.loop)
  /-- The returned values' cells. -/
  frets : ∀ k (hk : k < X.vs.length), cellP X.pf.locs X.vs[k] = some (2 + X.tf.core.params.length + k)
  ite : ∀ (h : List LHint) (c bdest sfp : Cell) (zero : List PStmt) (hasElse : Bool) (edest one : Cell)
    (nonzero : List PStmt), X.TL ck X.Fin kret khalt zero → X.TL ck X.Fin kret khalt nonzero →
    X.TS ck X.Fin kret khalt (.ite h c bdest sfp zero hasElse edest one nonzero)
  chain : ∀ (h : List LHint) (join x entry one sfp : Cell) (firsts : List ℕ)
    (stages : List (List (List PStmt))), (∀ st ∈ stages, ∀ pa ∈ st, X.TL ck X.Fin kret khalt pa) →
    X.TS ck X.Fin kret khalt (.chain h join x entry one sfp firsts stages)
  call : ∀ (h : List LHint) (c : CallSite), X.TS ck X.Fin kret khalt (.call h c)
  loop : ∀ (h : List LHint) (callee : String) (nfp entry oc one : Cell) (args : List Cell)
    (consts : List (ℕ × ℕ × ℕ)), X.TS ck X.Fin kret khalt (.loopNext h callee nfp entry oc one args consts)
  disp : ∀ (h : List LHint) (callees : List String) (nfp joinCell x entry one : Cell) (first : ℕ)
    (args rets : List Cell), X.TS ck X.Fin kret khalt (.dispatch h callees nfp joinCell x entry one first args rets)
  halt : ∀ (h : List LHint) (one dest : Cell), X.TS ck X.Fin kret khalt (.halt h one dest)

variable {X ck kret khalt}

mutual
/-- **A placed statement runs tracked.** -/
theorem stmt_tracked (H : X.BodyHyps ck kret khalt) : ∀ s : PStmt, X.TS ck X.Fin kret khalt s
  | .op h o => ts_op X H.ok H.op ck X.Fin kret khalt h o
  | .ite h c bdest sfp zero hasElse edest one nonzero =>
      H.ite h c bdest sfp zero hasElse edest one nonzero (block_tracked H zero) (block_tracked H nonzero)
  | .chain h join x entry one sfp firsts stages =>
      H.chain h join x entry one sfp firsts stages (stages_tracked H stages)
  | .call h c => H.call h c
  | .loopNext h callee nfp entry oc one args consts => H.loop h callee nfp entry oc one args consts
  | .dispatch h callees nfp joinCell x entry one first args rets =>
      H.disp h callees nfp joinCell x entry one first args rets
  | .ret h one => ts_ret X H.ok H.head H.jump ck kret khalt H.ret H.fnx H.frets h one
  | .halt h one dest => H.halt h one dest

/-- **A placed block runs tracked.** -/
theorem block_tracked (H : X.BodyHyps ck kret khalt) : ∀ ps : List PStmt, X.TL ck X.Fin kret khalt ps
  | [] => tl_nil X H.ok H.drain ck X.Fin kret khalt
  | s :: ss => tl_cons X H.ok H.drain (stmt_tracked H s) (block_tracked H ss)

/-- The arms' blocks of a chain's stages run tracked. -/
theorem stages_tracked (H : X.BodyHyps ck kret khalt) :
    ∀ sts : List (List (List PStmt)), ∀ st ∈ sts, ∀ pa ∈ st, X.TL ck X.Fin kret khalt pa
  | [] => fun _ h => nomatch h
  | st :: sts => fun st' hst => by
      rcases List.mem_cons.mp hst with h | h
      · rw [h]; exact arms_tracked H st
      · exact stages_tracked H sts st' h

/-- A stage's arms' blocks run tracked. -/
theorem arms_tracked (H : X.BodyHyps ck kret khalt) :
    ∀ pas : List (List PStmt), ∀ pa ∈ pas, X.TL ck X.Fin kret khalt pa
  | [] => fun _ h => nomatch h
  | pa :: pas => fun pa' hpa => by
      rcases List.mem_cons.mp hpa with h | h
      · rw [h]; exact block_tracked H pa
      · exact arms_tracked H pas pa' h
end

end IW

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.IW.block_tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.IW.block_tracked
