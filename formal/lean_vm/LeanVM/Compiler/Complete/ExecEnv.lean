/-
  LeanVM.Compiler.Complete.ExecEnv

  An instance's walk in its run (`IW.Env`): what `FnTrackedStmt` gives of the instance, its
  callees and the run, and the statement its calls, loop helper's closing call and dispatches
  are proved from (`CtlStmt`).
-/

module

public import LeanVM.Compiler.Complete.ExecBody
public import LeanVM.Compiler.Complete.ExecFin

/-!
# An instance's walk in its run

`IW.Env X ck`: the instance `X` is a running instance of a run of an accepted program, with the
hypotheses of `FnTrackedStmt` (B, C, D/E, its memory covering the honest writes, the run moded,
exact, its pops the streams), its
function checked (`modedB`), its callees counted by `ck` running (`KidsRunP`), each entered
callee tracked at any place (`FnTrackedStmt`'s callee hypothesis), and (but `main`) its return
registers within the program and the cells.

`CtlStmt`: at such an instance, a chain of matches (given its arms' blocks), a call, a loop
helper's closing call and a fused dispatch run tracked, and a loop helper's bump pointer once its
callees ran is its end; with these `FnTrackedStmt` holds (`fn_tracked_of`, `ExecFn.lean`).
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec

@[expose] public section

namespace IW

/-- **An instance's walk in its run**, its callees counted by `ck`. -/
structure Env (X : IW) (ck : List (Opcode → ℕ)) : Prop where
  hB : HintTableStmt
  hC : ReserveStmt
  hD : HintWordsStmt
  comp : ∃ (p : List TracedFn) (a : Assembled), compileTraced p = .ok a ∧
    X.W.p = withConstTable p ∧ compileChecked X.W.p = .ok (X.W.fns, X.W.slots) ∧
    a.size = 2 ^ X.W.logSize ∧
    LeanVM.Prover.Exec.Ctx.of (a.program X.W.logSize X.W.hl) (advOf a X.streams) = .ok X.C
  main : X.T.name = "main"
  honest : ∃ rd, HonestAt X.W.core X.W.fsB X.W.hdrB X.W.cellsB X.hdr X.T X.W.cellB rd [] []
  /-- The memory covers the honest writes. -/
  covers : LeanVM.Guest.Memory.Covers X.W.core X.W.fsB X.W.hdrB X.W.cellsB X.hdr X.T X.L
  log28 : logMem (X.T.total X.W.fsB) ≤ 28
  total28 : X.T.total X.W.fsB < 2 ^ 28
  moded : X.T.Moded X.W.core
  exact : X.T.Exact X.W.core X.rd
  streamsOf : StreamsOf (X.T.pops X.W.core X.rd) X.streams
  heapRuns : HeapRunsIn X.W.core X.T X.U
  dynBufs : DynBufsPow X.W.core X.T
  inst : X.I ∈ honestInsts X.W.core X.W.fsB X.W.hdrB X.hdr X.T
  fnOf : X.W.fnOf X.f = some (X.tf, X.pf)
  hoist : hoistFn (sigOf X.tf).1 X.pf.fn = .ok X.l
  checked : modedB X.tf X.pf = true
  node : X.I.t = .node X.f X.σ X.bufs X.kids
  walk : walk X.σ X.tf.core.body = .ret X.es X.vs
  /-- The frame on the memory: its header, cells and callee frames. -/
  frame : FrameOK X.L (loopTable X.W.p) X.tf X.pf.fn.frameSize X.fp
    (X.W.famB X.tf X.pf X.fp X.I.kidFps X.I.hdr X.σ) X.σ X.es X.I.kidFps X.I.hdr
  loopFn : loopFnB (loopTable X.W.p) X.tf = true
  loopOk : loopB (loopTable X.W.p) X.tf X.pf = true
  kidsValid : Tree.KidsValid X.W.core X.rd X.σ (calls X.es) X.kids
  ckLen : ck.length = (calls X.es).length
  kidsRun : World.KidsRunP (World.withL X.W X.L) X.σ X.es X.I.kidFps ck
  /-- Each entered callee is tracked at any place. -/
  kids : ∀ (i : ℕ) (k : Tree) (J : Memory.Inst), X.kids[i]? = some k →
    J ∈ honestInsts X.W.core X.W.fsB X.W.hdrB X.hdr X.T → J.t = k → X.I.kidFps[i]? = some J.fp →
    (∃ g σ' bufs' kids', k = .node g σ' bufs' kids') →
    ∀ pre' pops', InstTracked X.W X.T X.L X.C J (X.id ++ [i]) pre' pops'
  /-- Its return registers (but `main`'s). -/
  ret : X.f ≠ "main" → ∃ rpc rfp, retRegs X.L (addressOfIndex X.fp) = some ⟨g ^ rpc, g ^ rfp⟩ ∧
    rpc < X.C.ops.size ∧ rfp < maxCells

end IW

/-- **The calls run tracked** at every instance in its run: a chain of matches (given its arms'
blocks and its tables among the function's), a call, a loop helper's closing call, a fused
dispatch (its table among the function's); and a loop helper's bump pointer once its callees ran
is its end. -/
def CtlStmt : Prop :=
  ∀ (X : IW) (ck : List (Opcode → ℕ)), X.Ok → X.Env ck →
    (∀ (h : List LHint) (join x entry one sfp : Cell) (firsts : List ℕ)
      (stages : List (List (List PStmt))),
      (∀ t ∈ tablesOf [.chain h join x entry one sfp firsts stages], t ∈ tablesOf X.pf.fn.body) →
      (∀ st ∈ stages, ∀ pa ∈ st, X.TL ck X.Fin (X.f ≠ "main") (X.f = "main") pa) →
      X.TS ck X.Fin (X.f ≠ "main") (X.f = "main") (.chain h join x entry one sfp firsts stages)) ∧
    (∀ (h : List LHint) (c : CallSite), c ∈ callSites X.pf.fn.body →
      X.TS ck X.Fin (X.f ≠ "main") (X.f = "main") (.call h c)) ∧
    (∀ (h : List LHint) (callee : String) (nfp entry oc one : Cell) (args : List Cell)
      (consts : List (ℕ × ℕ × ℕ)), callee ∈ loopNexts X.pf.fn.body →
      X.TS ck X.Fin (X.f ≠ "main") (X.f = "main") (.loopNext h callee nfp entry oc one args consts)) ∧
    (∀ (h : List LHint) (callees : List String) (nfp joinCell x entry one : Cell) (first : ℕ)
      (args rets : List Cell), (callees, nfp, x) ∈ dispatchSites X.pf.fn.body →
      (first, callees.map some) ∈ tablesOf X.pf.fn.body →
      X.TS ck X.Fin (X.f ≠ "main") (X.f = "main")
        (.dispatch h callees nfp joinCell x entry one first args rets)) ∧
    (X.W.core.loop X.f = true → (∀ c ∈ (calls X.es).getLast?, c.taken = false) →
      X.nxtOf X.bufs.length (calls X.es).length =
        X.I.cur + (X.I.t.total X.W.fsB - X.I.t.block X.W.fsB X.W.core.loop))

end
end LeanVM.Compiler.Complete
