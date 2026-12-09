/-
  LeanVM.Guest.CoreMode.Fam.RefDefs

  A node's reference run and what is proved of it (`Ref`, `Ref.Ok`), without its existence
  (`ref_exists`, `Ref.lean`), which waits for `main`'s budget.
-/

module

public import LeanVM.Guest.Executor
public import LeanVM.Guest.Memory.GuestExtra
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Exact.Every
public import LeanVM.Guest.Complete
public import LeanVM.Guest.LogicKeccak
public import LeanVM.Guest.Mode.KInvLive

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Node
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.End (hdrOf bytecode work publicInputOf)
open LeanVM.Prover.Exec (Advice)

@[expose] public section

/-- **A node and its reference run**: the IV, statement and witness; the honest tree `T`; the words
`X` its hints write beyond its frames' cells; the run's steps and its `KECCAK` table. -/
structure Ref where
  iv : Digest256
  s : NodeStatement
  w : NodeWitness
  T : Tree
  X : List Write
  n : ℕ
  rows : List (Registers K × Vector UInt8 18)

/-- The header of the node's statement digest. -/
abbrev Ref.hdr (r : Ref) : E × E := hdrOf (statementDigest r.iv r.s)

/-- The reference memory's log-size. -/
noncomputable abbrev Ref.κ (r : Ref) : ℕ := logMem (r.T.total B2C.fs)

/-- **The reference memory**: the honest memory of `T` extended by `X`. -/
noncomputable abbrev Ref.img (r : Ref) : MemoryImage r.κ :=
  honestX coreProgram B2C.fs B2C.H B2C.C r.hdr r.T r.X

/-- **The completeness reader of the reference**: its memory, every `KECCAK` atom holding
(`Reader.freeOf`). B1's tree is valid on it. -/
noncomputable abbrev Ref.rd0 (r : Ref) : Reader := Reader.freeOf r.img.read

/-- The node's public input. -/
abbrev Ref.input (r : Ref) : PublicInput := publicInputOf (statementDigest r.iv r.s)

/-- The guest's advice on the node. -/
abbrev Ref.adv (r : Ref) : Advice := honestAdvice r.iv r.s r.w

/-- **The executor's run on the advice takes the hinted values `V`** (`Mode.RunFree`, from its initial state). -/
def Ref.RunFree (r : Ref) (C : Prover.Exec.Ctx) (V : ℕ → Vector UInt8 18) : Prop :=
  ∀ m, Prover.Exec.initMem r.adv r.input = .ok m → Mode.RunFree C (Prover.Exec.initSt C r.adv m) V

/-- **The reference execution.** -/
noncomputable abbrev Ref.exec (r : Ref) : Execution guestProgram := ⟨r.κ, r.img, r.n, r.rows⟩

/-- **The table reader of the reference**: its memory and its `KECCAK` table's rows, as the soundness
side reads an execution (`KeccakTable.tableReader`). -/
noncomputable abbrev Ref.rdT (r : Ref) : Reader := KeccakTable.tableReader guestProgram r.img r.rows

theorem Ref.rdT_free (r : Ref) : r.rdT.free = false := KeccakTable.tableReader_free _ _ _

theorem Ref.rdT_rows (r : Ref) : r.rdT.rows ≤ 2 ^ 30 := KeccakTable.tableReader_rows _ _ _

/-- The completeness and the table reader read the same memory. -/
theorem Ref.rd0_read (r : Ref) : r.rd0.read = r.rdT.read := rfl

/-- **What is proved of a node's reference run.** -/
structure Ref.Ok (r : Ref) : Prop where
  rel : NodeRelation bytecode r.iv r.s r.w
  lim : GuestLimits r.s r.w
  kids : ChildrenOk bytecode r.iv r.w
  /-- `T` re-chooses the temporaries of a tree valid on `rd0`, placed, its loads and heap hints in
  its data, every node exact on `rd0`. -/
  tree : ∃ (t : Tree) (ν : ℕ → FnId → Val → V → E), t.Valid coreProgram r.rd0 [] [] ∧
    t.BufsOk coreProgram ∧ t.Placed coreProgram B2C.fs B2C.cert (0, t.block B2C.fs coreProgram.loop) ∧
    t.LoadsIn coreProgram B2C.fs B2C.cert (fun i => i < 2) (0, t.block B2C.fs coreProgram.loop) ∧
    t.HintsIn coreProgram B2C.fs B2C.cert (fun i => i < 2) (0, t.block B2C.fs coreProgram.loop) ∧
    t.Every (ExactAt coreProgram r.rd0) ∧
    r.T = t.retemp coreProgram B2C.fs ν (0, t.block B2C.fs coreProgram.loop)
  name : r.T.name = fn_idx% «main»
  honest : ∃ rd, HonestAt coreProgram B2C.fs B2C.H B2C.C r.hdr r.T B2C.cert rd [] [] ∧
    HonestX coreProgram B2C.fs B2C.H B2C.C r.hdr r.T rd [] [] r.X
  valid : ValidExecution guestProgram r.input r.exec
  /-- The tree is valid on the table reader of the reference memory. -/
  validT : r.T.Valid coreProgram r.rdT [] []
  size : r.exec.committedSize ≤ 2 ^ 30
  /-- The extension holds each heap word the tree's hints write, as `rd0` does. -/
  hintWords : ∀ a ∈ hintWords coreProgram B2C.fs B2C.H r.hdr r.T, ∃ v, r.rd0 a = some v ∧
    r.img.read a = some v
  /-- The extension holds each value only hints read, at its hint-only cell. -/
  extra : ∀ I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, ∀ f σ bufs kids, I.t = .node f σ bufs kids →
    ∀ v ∈ (I.t.events coreProgram).flatMap Ev.uses, ∀ c, (refExtra f).lookup v.idx = some c →
      I.fp + c < 2 ^ 30 ∧ r.img.read (Parameters.addressOfIndex (I.fp + c)) = some (σ v)
  /-- The tree pops the honest pushes, stream by stream. -/
  pops : SameStreams (r.T.pops coreProgram r.rd0) (Hints.honestPushes bytecode r.iv r.s r.w)
  /-- **The reference's tokens**: a token map, the `KECCAK` outputs and hinted values, the reference run typed
  by them on the executor's tables of the guest's advice (`Mode.RefTok`), the executor's run taking those values
  (`Ref.RunFree`). -/
  tok : ∃ (τ : ℕ → Option ℕ) (S : ℕ → KeccakState) (V : ℕ → Vector UInt8 18), ∀ C,
    Prover.Exec.Ctx.of guestProgram r.adv = .ok C → Mode.RefTok guestProgram C r.img τ r.n S V ∧ r.RunFree C V

/-- The reference's rows are a `KECCAK` table of its memory, the one `Ref.rdT` reads. -/
theorem Ref.Ok.table {r : Ref} (h : r.Ok) : KeccakTable guestProgram r.img r.rows :=
  KeccakTable.ofValid h.valid

end

end LeanVM.Guest.EndExec
