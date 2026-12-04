/-
  Rv64mcFaithful.ProofF.Shared.Contracts.Runtime

  **Track T's frozen contracts of the `Vec` runtime** (`waves.md` 2.3, wave T3's functions, frozen in T2): two
  `concat`s and `vec![o; n]` for `Option<E>`. Each allocates its result's buffer, one block of
  `alignSize (size * n)` bytes (none for `n = 0`: the code skips the allocation), and returns it, so each is a
  `ContractTH` (`alloc`) owning nothing: the live set grows by that block alone (`live' ~ bufs ++ live`), which is
  new (`b ∉ live`), its peak and drift the block's size; it stops only without `Room` for that size. `RawVec`'s
  `capacity_overflow` (a byte size past `isize::MAX`) is excluded by the `Pre` (`… ≤ 2 ^ 63 - 1`), which every
  caller shows from its arguments' own buffers in the heap. Everything the code reads or writes after its
  allocation (`sret`, the inputs' headers and elements) is `OffFree`: a free hole may be handed out.

  * `ConcatVecEC`: `[a, b].concat()` on two `Vec<E>`s (the image's code is specialized to two): `sret` in `a0`,
    the two headers at `a1` and `a1 + 24`; the result `xs ++ ys`. Legacy `Spec/Runtime/ConcatVec.lean`.
  * `ConcatSliceEC`: `[&[E]]::concat`: `sret` in `a0`, the slices (`&[E]`, 16 bytes each) from `a1`, their count
    in `a2`; the result the slices' elements in order. Legacy `Spec/Runtime/ConcatSlice.lean`.
  * `FromElemOptEC`: `vec![o; n]`: `sret` in `a0`, the element's address in `a1`, `n` in `a2`; the result `n`
    copies of `o`. Legacy `Spec/Runtime/FromElemOpt.lean`.

  ## Main definitions

  * `allocP`, `ConcatVecEC`, `SliceEAt`, `ConcatSliceEC`, `FromElemOptEC`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Transcript
import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap.Llff LeanVM.Parameters

/-- A `&[E]`'s size and its length's offset, a `Vec`'s header size, an `E`'s size (`GenF.Layouts`). -/
abbrev sliceB : Nat := GenF.Layouts.SliceE.byteSize
abbrev sliceLen : Nat := GenF.Layouts.SliceE.len
abbrev vecB : Nat := GenF.Layouts.Vec.byteSize
abbrev eB : Nat := GenF.Layouts.E.byteSize

/-- **A result buffer's peak and drift**: its block, none for no bytes. -/
def allocP (bytes : Nat) : Nat := if bytes = 0 then 0 else alignSize bytes

/-- `sret`'s 24 bytes writable, 8-aligned, and safe from the callee's allocation (`OffFree`: outside the heap or
inside a block in use). -/
def SretOk (env : EnvH) (live : List Hole) (regs : Reg → Word) : Prop :=
  DstOk env (regs .x2) (regs .x10) vecB ∧ (regs .x10).toNat % 8 = 0 ∧ OffFree env live (regs .x10) vecB

/-- The result: a new buffer, the live set grown by it alone, the `Vec<E>` of `es` at `sret`. -/
def FreshEVec (live : List Hole) (regs : Reg → Word) (m' : MachineState) (live' : List Hole)
    (es : List (Word × Word)) : Prop :=
  ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧ EVecAtH m' (regs .x10) es bufs

/-- The result's bytes of `[a, b].concat()`: the two headers' lengths, read at `a1`'s two `Vec`s. -/
def concatBytes (regs : Reg → Word) (m : MachineState) : Nat :=
  GenF.Layouts.E.byteSize * ((m.getMem (regs .x11 + BitVec.ofNat 64 GenF.Layouts.Vec.len)).toNat +
    (m.getMem (regs .x11 + BitVec.ofNat 64 (GenF.Layouts.Vec.byteSize + GenF.Layouts.Vec.len))).toNat)

/-- **`<[Vec<E>] as Concat<E>>::concat`** on two vectors: for `xs` at `a1` owning `bx` and `ys` at `a1 + 24` owning
`by'`, their blocks in use, the headers readable and apart from `sret`, a new `Vec<E>` of `xs ++ ys` at `sret`, its
capacity its length. -/
def ConcatVecEC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (xs ys : List (Word × Word)) (bx by' : List Hole), ContractTH env p i need
    (fun live own _ regs m => own = [] ∧ (regs .x11).toNat % 8 = 0 ∧ EVecAtH m (regs .x11) xs bx ∧
      EVecAtH m (regs .x11 + BitVec.ofNat 64 GenF.Layouts.Vec.byteSize) ys by' ∧
      (∀ b ∈ bx ++ by', b ∈ live) ∧ ReadOk env (regs .x2) (regs .x11) (2 * vecB) ∧
      OffFree env live (regs .x11) (2 * vecB) ∧
      SretOk env live regs ∧
      Apart (regs .x10) vecB (regs .x11) (2 * vecB) ∧ eB * (xs.length + ys.length) ≤ 2 ^ 63 - 1)
    (fun live _ _ regs _ _ m' live' => FreshEVec live regs m' live' (xs ++ ys) ∧
      m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (xs ++ ys).length)
    (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + vecB)
    (fun regs m => allocP (concatBytes regs m)) (fun regs m => allocP (concatBytes regs m))

/-- **The `&[E]` at `a` is `xs`**: F's `ESliceH` (`Contracts/Multilinear.lean`) of the pointer and length words the
slice holds (`GenF.Layouts.SliceE`): the length, the elements' limbs, and, when nonempty, the pointer 8-aligned, in a
window and off the callee's stack. One slice predicate for the campaign. -/
def SliceEAt (env : EnvH) (sp : Word) (M : MachineState) (a : Word) (xs : List E) : Prop :=
  Contracts.ESliceH env sp (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.SliceE.ptr))
    (M.getMem (a + BitVec.ofNat 64 sliceLen)) xs M

/-- **`<[&[E]] as Concat<E>>::concat`**: for the slices `ss` from `a1` (count in `a2`), each `SliceEAt`, each
nonempty one apart from `sret` (an empty slice's pointer is never constrained: it may dangle), a new `Vec<E>` of
`ss.flatten`'s limbs at `sret`, its capacity its length. -/
def ConcatSliceEC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ss : List (List E), ContractTH env p i need
    (fun live own _ regs m => own = [] ∧ ss ≠ [] ∧ (regs .x11).toNat % 8 = 0 ∧ regs .x12 = BitVec.ofNat 64 ss.length ∧
      ReadOk env (regs .x2) (regs .x11) (sliceB * ss.length) ∧ OffFree env live (regs .x11) (sliceB * ss.length) ∧
      (∀ k (h : k < ss.length), SliceEAt env (regs .x2) m (regs .x11 + BitVec.ofNat 64 (sliceB * k)) ss[k] ∧
        (ss[k] = [] ∨
          Apart (m.getMem (regs .x11 + BitVec.ofNat 64 (sliceB * k))) (eB * ss[k].length) (regs .x10) vecB ∧
            OffFree env live (m.getMem (regs .x11 + BitVec.ofNat 64 (sliceB * k))) (eB * ss[k].length))) ∧
      SretOk env live regs ∧ Apart (regs .x10) vecB (regs .x11) (sliceB * ss.length) ∧
      eB * ss.flatten.length ≤ 2 ^ 63 - 1)
    (fun live _ _ regs _ _ m' live' => FreshEVec live regs m' live' (ss.flatten.map Model.limbs) ∧
      m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 ss.flatten.length)
    (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + vecB)
    (fun regs m => allocP (eB * (((List.range (regs .x12).toNat).map fun k =>
      (m.getMem (regs .x11 + BitVec.ofNat 64 (sliceB * k + sliceLen))).toNat).sum)))
    (fun regs m => allocP (eB * (((List.range (regs .x12).toNat).map fun k =>
      (m.getMem (regs .x11 + BitVec.ofNat 64 (sliceB * k + sliceLen))).toNat).sum)))

/-- **`<Option<E> as SpecFromElem>::from_elem`** (`vec![o; n]`): for the element `o` at `a1`, readable and apart
from `sret`, `n = a2` with `24 n` at most `isize::MAX`, a new `Vec<Option<E>>` of `n` copies of `o` at `sret`. -/
def FromElemOptEC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ o : Option (Word × Word), ContractTH env p i need
    (fun live own _ regs m => own = [] ∧ (regs .x11).toNat % 8 = 0 ∧ OptEAtH m (regs .x11) o ∧
      ReadOk env (regs .x2) (regs .x11) GenF.Layouts.OptionE.byteSize ∧
      OffFree env live (regs .x11) GenF.Layouts.OptionE.byteSize ∧ SretOk env live regs ∧
      Apart (regs .x10) vecB (regs .x11) GenF.Layouts.OptionE.byteSize ∧
      GenF.Layouts.OptionE.byteSize * (regs .x12).toNat ≤ 2 ^ 63 - 1)
    (fun live _ _ regs _ _ m' live' => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
      OptEVecAtH m' (regs .x10) (List.replicate (regs .x12).toNat o) bufs)
    (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + vecB)
    (fun regs _ => allocP (GenF.Layouts.OptionE.byteSize * (regs .x12).toNat))
    (fun regs _ => allocP (GenF.Layouts.OptionE.byteSize * (regs .x12).toNat))

end Rv64mc.ProofF.Shared
