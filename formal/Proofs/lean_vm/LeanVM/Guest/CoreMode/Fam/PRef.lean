/-
  LeanVM.Guest.CoreMode.Fam.PRef

  The honest run the residual families speak of, at any placement: a valid tree of the guest's core
  IR placed from `main`'s frame, its honest instances' frames and headers, and a memory of at most
  `2^28` words covering its honest writes.
-/

module

public import LeanVM.Compiler.Frame
public import LeanVM.Guest.Memory.HonestX
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.CoreMode.Fam.SlotPops
public meta import LeanVM.Guest.CoreRef
import Mathlib.Tactic.NormNum

/-!
# The honest run at a placement

`PRef`: the frame sizes `fs`, callee headers `H`, frame cells `C` and value cells `cert` of a
placement, `main`'s header `hdr`, a tree `T`, and a memory `img`. `PRef.Ok`: `T` is `main`'s, honest
on some reader (`HonestAt`: valid, placed, its frames' cells consistent), every function's frame has
its two header words, and `img`, of at most `2^28` words, covers the honest writes (`Covers`), so `T`
is valid on it (`Covers.valid`) and every frame cell reads back there; a node's parameters are its
frame's cells from `Compiler.argBase`, and a callee's header names its caller's frame, or keeps the caller's at a
loop helper's last call; and the offsets into claim tables its nodes pop are whole slots (`SlotQ`).

The families' soundness is stated at the honest instances of such a run (`honestInsts`), so that it
holds at any placement that provides these facts, as the back end's does (`Compiled.Cpl.ref_of_run`:
the compiler's own checks give the parameters' cells and the headers).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

/-- **An honest run at a placement**: frame sizes, callee headers, frame cells, value cells,
`main`'s header, the tree and a memory. -/
structure PRef where
  fs : FnId → ℕ
  H : Inst → ℕ → E × E
  C : Inst → List (ℕ × E)
  cert : FnId → V → ℕ
  hdr : E × E
  T : Tree
  κ : ℕ
  img : MemoryImage κ

/-- **What the families need of an honest run.** -/
structure PRef.Ok (r : PRef) : Prop where
  /-- A memory of at most `2^28` words. -/
  log28 : r.κ ≤ 28
  /-- The tree is `main`'s. -/
  name : r.T.name = fn_idx% «main»
  /-- The tree is honest on some reader, placed from word `0`. -/
  honest : ∃ rd, HonestAt coreProgram r.fs r.H r.C r.hdr r.T r.cert rd [] []
  /-- The memory covers the honest writes. -/
  covers : Covers coreProgram r.fs r.H r.C r.hdr r.T r.img
  /-- Every function's frame has its two header words. -/
  fs2 : ∀ f fn, coreProgram.find? f = some fn → 2 ≤ r.fs f
  /-- The words allocated are words of the memory. -/
  total : r.T.total r.fs ≤ 2 ^ r.κ
  /-- The memory has at least `2^23` words. -/
  log23 : 23 ≤ r.κ
  /-- A node's parameter `k` is in its frame's cell `Compiler.argBase + k`. -/
  params : ∀ I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, ∀ f σ bufs kids, I.t = .node f σ bufs kids →
    ∀ fn, coreProgram.find? f = some fn →
      ∀ k (hk : k < fn.params.length), (Compiler.argBase + k, σ fn.params[k]) ∈ r.C I
  /-- A callee's header: a loop helper's last call keeps its caller's, another call names its caller's frame. -/
  kidHdr : ∀ I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, ∀ f σ bufs kids, I.t = .node f σ bufs kids →
    ∀ fn, coreProgram.find? f = some fn → ∀ es vs, walk σ fn.body = .ret es vs → ∀ i c, (calls es)[i]? = some c →
      (fn.loop = true ∧ i + 1 = (calls es).length → r.H I i = I.hdr) ∧
      (¬ (fn.loop = true ∧ i + 1 = (calls es).length) → (r.H I i).2 = ofK (addressOfIndex I.fp))
  /-- The slots' offsets and gaps the nodes pop are whole slots, as an honest run hints them. -/
  slots : r.T.Every SlotQ

namespace PRef.Ok

variable {r : PRef} (hr : r.Ok)
include hr

/-- **The tree is valid on the memory.** -/
theorem valid : r.T.Valid coreProgram r.img.read [] [] := by
  obtain ⟨rd, hH⟩ := hr.honest
  exact Covers.valid hH.toHonest hr.covers

/-- Every function's frame has a word. -/
theorem fs_pos : ∀ f fn, coreProgram.find? f = some fn → 1 ≤ r.fs f :=
  fun f fn hf ↦ le_trans (by norm_num) (hr.fs2 f fn hf)

/-- **A node's parameter reads back** in its frame's cell `Compiler.argBase + k`. -/
theorem param_read {I : Inst} (hI : I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T) {f : FnId} {σ : Val}
    {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node f σ bufs kids) {fn : Fn} (hf : coreProgram.find? f = some fn)
    {k : ℕ} (hk : k < fn.params.length) :
    r.img.read (addressOfIndex I.fp * addressOfIndex (Compiler.argBase + k)) = some (σ fn.params[k]) := by
  obtain ⟨rd, hH⟩ := hr.honest
  exact hr.covers.read_C hH.toHonest hI (hr.params I hI f σ bufs kids ht fn hf k hk)

/-- **A node's frame is within the memory.** -/
theorem frame_le {I : Inst} (hI : I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T) {f : FnId} {σ : Val}
    {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node f σ bufs kids) : I.fp + r.fs f ≤ 2 ^ r.κ := by
  obtain ⟨rd, hH⟩ := hr.honest
  have h2 := hH.cells.two_le I hI
  have hw := honest_within_node hI ht (by omega)
  have ht' : I.t.name = f := by rw [ht]; rfl
  rw [ht'] at hw
  exact le_trans hw hr.total

/-- **A node's frame is within `2^28` words.** -/
theorem frame_le28 {I : Inst} (hI : I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T) {f : FnId} {σ : Val}
    {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node f σ bufs kids) : I.fp + r.fs f ≤ 2 ^ 28 :=
  le_trans (hr.frame_le hI ht) (Nat.pow_le_pow_right (by norm_num) hr.log28)

/-- **An honest instance's hinted offsets into claim tables are whole slots.** -/
theorem slotQ {I : Inst} (hI : I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T) : I.t.Every SlotQ :=
  every_insts r.T _ r.hdr hr.slots I hI

end PRef.Ok

end

end LeanVM.Guest.EndExec
