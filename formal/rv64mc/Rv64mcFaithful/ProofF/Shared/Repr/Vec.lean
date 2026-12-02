/-
  Rv64mcFaithful.ProofF.Shared.Repr.Vec

  **`Vec<T>` in the faithful image's memory, with the heap blocks it owns** (`waves.md` section 2.2, owned by track
  T). A `Vec` header is `(cap, ptr, len)` at `GenF.Layouts.Vec`'s offsets; its buffer holds `cap` elements of `sz`
  bytes from `ptr`, the first `len` the represented list. It owns its buffer's block (`alignSize (sz * cap)` bytes at
  `ptr`, what `RawVec` asks the allocator for) when `cap ≠ 0`, and nothing when `cap = 0` (the pointer dangles); an
  element may own blocks of its own (`Vec<Vec<E>>`), listed after the buffer's. The blocks owned are a list, so that
  a caller can name them in a live set (`live' ~ bufs ++ live.diff own`), hand them to a callee or free them.

  Elements are given by a predicate on the element's address (`ElemAt`). The plain element types (`E`, `K`, `u64`,
  `usize`, `Option<E>`) own nothing (`PVecAtH`); their predicates read `GenF.Layouts`' offsets, never a literal.

  ## Main definitions

  * `BufH`: the buffer's block, or none when the capacity is zero
  * `VecAtH`, `PVecAtH`: a `Vec` of elements owning blocks, of plain elements
  * `EAtH`, `OptEAtH`: an `E` (two `K` limbs) and an `Option<E>` at an address
  * `EVecAtH`, `KVecAtH`, `U64VecAtH`, `UsizeVecAtH`, `OptEVecAtH`

  ## Main results

  * `BufH.nil`, `VecAtH.nil`: an empty `Vec` with capacity zero owns nothing
  * `VecAtH.cap_zero`: capacity zero owns no buffer
-/

import Rv64mc.GenF.Layouts
import Rv64mc.Heap.Llff
import Rv64mc.CoreH.Holds

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Rv64mc.Heap.Llff
open Rv64mc.GenF (Layouts.Vec.cap Layouts.Vec.ptr Layouts.Vec.len)

/-- **A buffer of `n` bytes at `ptr` owning `buf`**: no block when `n = 0`, else exactly the one block at `ptr` of
`alignSize n` bytes. -/
def BufH (ptr : Word) (n : Nat) (buf : List Hole) : Prop :=
  (n = 0 ∧ buf = []) ∨ (0 < n ∧ ∃ b : Hole, buf = [b] ∧ b.addr = ptr.toNat ∧ b.size = alignSize n)

/-- **A `Vec` header at `a` holding `xs`, owning exactly `bs`**: capacity `cap ≥ xs.length`, the buffer of
`sz * cap` bytes at `ptr` (`BufH`, its block first in `bs`), element `k` at `ptr + sz k` given by `ElemAt` with the
blocks `ebs[k]` it owns, listed after the buffer's in order. -/
def VecAtH {α : Type} (sz : Nat) (ElemAt : MachineState → Word → α → List Hole → Prop) (M : MachineState)
    (a : Word) (xs : List α) (bs : List Hole) : Prop :=
  ∃ (cap : Nat) (ptr : Word) (buf : List Hole) (ebs : List (List Hole)),
    M.getMem (a + BitVec.ofNat 64 Layouts.Vec.cap) = BitVec.ofNat 64 cap ∧
    M.getMem (a + BitVec.ofNat 64 Layouts.Vec.ptr) = ptr ∧
    M.getMem (a + BitVec.ofNat 64 Layouts.Vec.len) = BitVec.ofNat 64 xs.length ∧
    xs.length ≤ cap ∧ cap < 2 ^ 64 ∧ ptr.toNat + sz * cap < 2 ^ 64 ∧ BufH ptr (sz * cap) buf ∧
    ebs.length = xs.length ∧
    (∀ k (h : k < xs.length) (h' : k < ebs.length), ElemAt M (ptr + BitVec.ofNat 64 (sz * k)) xs[k] ebs[k]) ∧
    bs = buf ++ ebs.flatten

/-- **A `Vec` of plain elements**: each element owns nothing. -/
def PVecAtH {α : Type} (sz : Nat) (ElemAt : MachineState → Word → α → Prop) (M : MachineState) (a : Word)
    (xs : List α) (bs : List Hole) : Prop :=
  VecAtH sz (fun M a x eb => ElemAt M a x ∧ eb = []) M a xs bs

/-- **An `E` at `a`**: its limbs `c0`, `c1` at `GenF.Layouts.E`'s offsets. -/
def EAtH (M : MachineState) (a : Word) (e : Word × Word) : Prop :=
  M.getMem (a + BitVec.ofNat 64 GenF.Layouts.E.c0) = e.1 ∧ M.getMem (a + BitVec.ofNat 64 GenF.Layouts.E.c1) = e.2

/-- **An `Option<E>` at `a`**: the tag word (`None`'s or `Some`'s), and for `Some e` the `E` at its field. -/
def OptEAtH (M : MachineState) (a : Word) : Option (Word × Word) → Prop
  | none => M.getMem (a + BitVec.ofNat 64 GenF.Layouts.OptionE.tagOffset) =
      BitVec.ofNat 64 GenF.Layouts.OptionE.None.tag
  | some e => M.getMem (a + BitVec.ofNat 64 GenF.Layouts.OptionE.tagOffset) =
      BitVec.ofNat 64 GenF.Layouts.OptionE.Some.tag ∧ EAtH M (a + BitVec.ofNat 64 GenF.Layouts.OptionE.Some.f0) e

/-- **A `Vec<E>`**. -/
def EVecAtH (M : MachineState) (a : Word) (es : List (Word × Word)) (bs : List Hole) : Prop :=
  PVecAtH GenF.Layouts.E.byteSize EAtH M a es bs

/-- **A `Vec<K>`**: each `K` one word. -/
def KVecAtH (M : MachineState) (a : Word) (ks : List Word) (bs : List Hole) : Prop :=
  PVecAtH GenF.Layouts.K.byteSize (fun M a k => M.getMem a = k) M a ks bs

/-- **A `Vec<u64>`**. -/
def U64VecAtH (M : MachineState) (a : Word) (ws : List Word) (bs : List Hole) : Prop :=
  PVecAtH 8 (fun M a w => M.getMem a = w) M a ws bs

/-- **A `Vec<usize>`**, its elements as numbers below `2^64`. -/
def UsizeVecAtH (M : MachineState) (a : Word) (ns : List Nat) (bs : List Hole) : Prop :=
  PVecAtH 8 (fun M a n => n < 2 ^ 64 ∧ M.getMem a = BitVec.ofNat 64 n) M a ns bs

/-- **A `Vec<Option<E>>`**. -/
def OptEVecAtH (M : MachineState) (a : Word) (os : List (Option (Word × Word))) (bs : List Hole) : Prop :=
  PVecAtH GenF.Layouts.OptionE.byteSize OptEAtH M a os bs

theorem BufH.nil (ptr : Word) : BufH ptr 0 [] := .inl ⟨rfl, rfl⟩

/-- **Capacity zero owns no buffer.** -/
theorem BufH.zero {ptr : Word} {buf : List Hole} (h : BufH ptr 0 buf) : buf = [] := by
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · omega

/-- **An empty `Vec` with capacity zero** (any dangling pointer below `2^64`) holds `[]` and owns nothing. -/
theorem VecAtH.nil {α : Type} {sz : Nat} {ElemAt : MachineState → Word → α → List Hole → Prop}
    {M : MachineState} {a : Word} (hc : M.getMem (a + BitVec.ofNat 64 Layouts.Vec.cap) = 0#64)
    (hl : M.getMem (a + BitVec.ofNat 64 Layouts.Vec.len) = 0#64) : VecAtH sz ElemAt M a ([] : List α) [] :=
  ⟨0, _, [], [], hc, rfl, hl, le_refl _, by decide, by simp; exact BitVec.isLt _, by simpa using BufH.nil _, rfl,
    fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩

/-- **A `Vec` of capacity zero owns only what its elements own**: none, since it holds no element. -/
theorem VecAtH.cap_zero {α : Type} {sz : Nat} {ElemAt : MachineState → Word → α → List Hole → Prop}
    {M : MachineState} {a : Word} {xs : List α} {bs : List Hole} (h : VecAtH sz ElemAt M a xs bs)
    (hc : M.getMem (a + BitVec.ofNat 64 Layouts.Vec.cap) = 0#64) : xs = [] ∧ bs = [] := by
  obtain ⟨cap, ptr, buf, ebs, hcap, -, -, hle, hlt, -, hbuf, hlen, -, rfl⟩ := h
  have h0 : cap = 0 := by
    rw [hc] at hcap
    have := congrArg BitVec.toNat hcap
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt hlt] at this
    exact this.symm
  subst h0
  have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
  have he : ebs = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hx]; rfl)
  subst hx he
  have hb : buf = [] := BufH.zero (by simpa using hbuf)
  subst hb
  exact ⟨rfl, rfl⟩

end Rv64mc.ProofF.Shared
