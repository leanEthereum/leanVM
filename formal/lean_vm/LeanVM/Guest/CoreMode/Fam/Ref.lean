/-
  LeanVM.Guest.CoreMode.Fam.Ref

  The honest run the residual families speak of: a valid tree of the guest's core IR placed from
  `main`'s frame, its honest instances' frames and headers, and a memory of at most `2^28` words
  covering its honest writes.
-/

module

public import LeanVM.Guest.Memory.HonestX
public import LeanVM.Guest.CoreData

/-!
# The honest run

`Ref`: the frame sizes `fs`, callee headers `H`, frame cells `C` and value cells `cert` of a
placement, `main`'s header `hdr`, a tree `T`, and a memory `img`. `Ref.Ok`: `T` is `main`'s, honest
on some reader (`HonestAt`: valid, placed, its frames' cells consistent), every frame has a word past
its header, and `img`, of at most `2^28` words, covers the honest writes (`Covers`), so `T` is valid
on it (`Covers.valid`) and every frame cell reads back there.

The families' soundness is stated at the honest instances of such a run (`honestInsts`). The back
end's executor theorem instantiates it with the world's frame sizes, headers and cells (`W.fsB`,
`W.hdrB`, `W.cellsB`, `W.cellB`) and an image covering the honest one.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

/-- **An honest run**: a placement (frame sizes, callee headers, frame cells, value cells), `main`'s
header, the tree and a memory. -/
structure Ref where
  fs : String → ℕ
  H : Inst → ℕ → E × E
  C : Inst → List (ℕ × E)
  cert : String → V → ℕ
  hdr : E × E
  T : Tree
  κ : ℕ
  img : MemoryImage κ

/-- **What the families need of an honest run.** -/
structure Ref.Ok (r : Ref) : Prop where
  /-- A memory of at most `2^28` words. -/
  log28 : r.κ ≤ 28
  /-- The tree is `main`'s. -/
  name : r.T.name = "main"
  /-- The tree is honest on some reader, placed from word `0`. -/
  honest : ∃ rd, HonestAt coreProgram r.fs r.H r.C r.hdr r.T r.cert rd [] []
  /-- The memory covers the honest writes. -/
  covers : Covers coreProgram r.fs r.H r.C r.hdr r.T r.img
  /-- Every frame has its two header words. -/
  fs2 : ∀ f, 2 ≤ r.fs f

namespace Ref.Ok

variable {r : Ref} (hr : r.Ok)
include hr

/-- **The tree is valid on the memory.** -/
theorem valid : r.T.Valid coreProgram r.img.read [] [] := by
  obtain ⟨rd, hH⟩ := hr.honest
  exact Covers.valid hH.toHonest hr.covers

/-- The memory has fewer than `2^64` words. -/
theorem lt_64 : r.κ < 64 := by have := hr.log28; omega

/-- Every frame has a word. -/
theorem fs_pos (f : String) : 1 ≤ r.fs f := le_trans (by norm_num) (hr.fs2 f)

end Ref.Ok

end

end LeanVM.Guest.EndExec
