/-
  Guest.CoreMode.Fam.RefDefs

  A node's reference run and what is proved of it (`Ref`, `Ref.Ok`), without its existence
  (`ref_exists`, `Ref.lean`), which waits for `main`'s budget.
-/

module

public import Guest.Executor
public import Guest.Memory.GuestExtra
public import Guest.Data.NameStrings
public import Guest.Exact.Every
public import Guest.Complete

namespace LeanVM.Guest.EndExec

open LeanVM.Node LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
  LeanVM.Node Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash Common
open LeanVM.Guest.End (hdrOf bytecode work publicInputOf)
open LeanVM.Prover.Exec (Advice)

@[expose] public section

/-- **A node and its reference run**: the IV, statement and witness; the memory `rd0` on which the function level's tree is
valid; the honest tree `T`; the words `X` its hints write beyond its frames' cells; the run's
steps. -/
structure Ref where
  iv : Digest256
  s : NodeStatement
  w : NodeWitness
  rd0 : Reader
  T : Tree
  X : List Write
  n : ℕ

/-- The header of the node's statement digest. -/
abbrev Ref.hdr (r : Ref) : E × E := hdrOf (statementDigest r.iv r.s)

/-- The reference memory's log-size. -/
noncomputable abbrev Ref.κ (r : Ref) : ℕ := logMem (r.T.total BytecodeLevel.fs)

/-- **The reference memory**: the honest memory of `T` extended by `X`. -/
noncomputable abbrev Ref.img (r : Ref) : MemoryImage r.κ :=
  honestX coreProgram BytecodeLevel.fs BytecodeLevel.H BytecodeLevel.C r.hdr r.T r.X

/-- The node's public input. -/
abbrev Ref.input (r : Ref) : PublicInput := publicInputOf (statementDigest r.iv r.s)

/-- The guest's advice on the node. -/
abbrev Ref.adv (r : Ref) : Advice := honestAdvice r.iv r.s r.w

/-- **The reference execution.** -/
noncomputable abbrev Ref.exec (r : Ref) : Execution guestProgram := ⟨r.κ, r.img, r.n⟩

/-- **What is proved of a node's reference run.** -/
structure Ref.Ok (r : Ref) : Prop where
  rel : NodeRelation bytecode r.iv r.s r.w
  lim : GuestLimits r.s r.w
  kids : ChildrenOk bytecode r.iv r.w
  /-- `T` re-chooses the temporaries of a tree valid on `rd0`, placed, its loads and heap hints in
  its data, every node exact on `rd0`. -/
  tree : ∃ (t : Tree) (ν : ℕ → FnId → Val → V → E), t.Valid coreProgram r.rd0 [] [] ∧
    t.BufsOk coreProgram ∧ t.Placed coreProgram BytecodeLevel.fs BytecodeLevel.cert (0, t.block BytecodeLevel.fs coreProgram.loop) ∧
    t.LoadsIn coreProgram BytecodeLevel.fs BytecodeLevel.cert (fun i => i < 2) (0, t.block BytecodeLevel.fs coreProgram.loop) ∧
    t.HintsIn coreProgram BytecodeLevel.fs BytecodeLevel.cert (fun i => i < 2) (0, t.block BytecodeLevel.fs coreProgram.loop) ∧
    t.Every (ExactAt coreProgram r.rd0) ∧
    r.T = t.retemp coreProgram BytecodeLevel.fs ν (0, t.block BytecodeLevel.fs coreProgram.loop)
  name : r.T.name = fn_idx% «main»
  honest : ∃ rd, HonestAt coreProgram BytecodeLevel.fs BytecodeLevel.H BytecodeLevel.C r.hdr r.T BytecodeLevel.cert rd [] [] ∧
    HonestX coreProgram BytecodeLevel.fs BytecodeLevel.H BytecodeLevel.C r.hdr r.T rd [] [] r.X
  valid : ValidExecution guestProgram r.input r.exec
  size : r.exec.committedSize ≤ 2 ^ 30
  /-- The extension holds each heap word the tree's hints write, as `rd0` does. -/
  hintWords : ∀ a ∈ hintWords coreProgram BytecodeLevel.fs BytecodeLevel.H r.hdr r.T, ∃ v, r.rd0 a = some v ∧
    r.img.read a = some v
  /-- The extension holds each value only hints read, at its hint-only cell. -/
  extra : ∀ I ∈ honestInsts coreProgram BytecodeLevel.fs BytecodeLevel.H r.hdr r.T, ∀ f σ bufs kids, I.t = .node f σ bufs kids →
    ∀ v ∈ (I.t.events coreProgram).flatMap Ev.uses, ∀ c, (refExtra f).lookup v.idx = some c →
      I.fp + c < 2 ^ 30 ∧ r.img.read (Common.Parameters.addressOfIndex (I.fp + c)) = some (σ v)
  /-- The tree pops the honest pushes, stream by stream. -/
  pops : SameStreams (r.T.pops coreProgram r.rd0) (Hints.honestPushes bytecode r.iv r.s r.w)

end

end LeanVM.Guest.EndExec
