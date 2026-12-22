module

public import Bridge.ProverAsm.Statement.TranscriptTier.Layout
public import Bridge.Elf.X64.Spec.Got

/-!
# The growth of a `Vec`

A `Vec` grows through `RawVecInner::reserve::do_reserve_and_handle::<Global>`, called as
`do_reserve_and_handle(&mut vec.buf, len, additional)` (RDI, RSI, RDX) when fewer than `additional`
elements are free. `vec.buf` is a `RawVecInner`: 16 bytes, the capacity and the pointer (`VecHdr`);
its block is `size · capacity` bytes for elements of `size` bytes (`VecHdr.block`). Each crate that
grows a `Vec` has its own copy of the function (`sym`). A copy whose crate grows `Vec`s of several
element types takes the element's alignment and size as arguments, in RCX and R8 (`layoutArgs`);
a copy whose crate grows one element type has them in its code.

The capacity becomes at least `len + additional`, the first `len` elements move with the block, and
the block is the old one regrown by `realloc` or a new one from `malloc` (both through their GOT
slots, `reserveGot`), aligned to the element's alignment `align`. If `len + additional` or the new
size overflows, or the allocation fails, the run reaches `raw_vec::handle_error`, a stop entry
(`SpecOrStop`).

The function is code of the pinned prover, like Rust's allocation entries (`RustAllocSpec`,
`Runtime/Alloc.lean`): its contract `ReserveSpecFor` is not a hypothesis of an end theorem but a
statement the proofs discharge, from the code and the allocator's contracts. The callers' contracts
take it as a callee's contract.
-/

@[expose] public section

namespace ProverAsm.Statement.RawVec

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

/-- `RawVecInner::reserve::do_reserve_and_handle::<Global>`, the copy in `lean_vm_core`: it takes
the element's alignment and size in RCX and R8. -/
def coreReserveSym : Label :=
  "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-- The C functions whose GOT slots `do_reserve_and_handle` calls through. -/
def reserveGot : List Label := ["malloc", "realloc"]

/-- The GOT slots of `syms`, 8 bytes each. -/
def gotRegions [Kraken.Labels] (syms : List Label) : List Region := syms.map fun l ↦ (gotAddr l, 8)

/-- The 16 bytes at `a` are a `RawVecInner` with capacity and pointer `h`. -/
def RawVecAt (d : DataMem) (a : BitVec 64) (h : VecHdr) : Prop :=
  WordAt d a 8 h.cap.toNat ∧ WordAt d (a + 8#64) 8 h.ptr.toNat

/-- `do_reserve_and_handle`'s precondition, for elements of `size` bytes aligned to `align`, with
the runtime at `σ` and `S` bytes of stack: the direction flag clear; RDI a `RawVecInner` with
capacity and pointer `h`, its block live; RSI the length, at most the capacity; with `layoutArgs`,
RCX the alignment and R8 the size; the `RawVecInner`, the stack and the block pairwise apart, the
`RawVecInner` not the runtime's; the GOT slots of `reserveGot` hold their functions' addresses, apart
from the stack, the `RawVecInner` and the block, and are not the runtime's. -/
def ReservePreFor [Kraken.Labels] (size align : Nat) (layoutArgs : Bool) (rt : Runtime) (S : Nat)
    (σ : RtState) (h : VecHdr) (m : MachineData) : Prop :=
  let a := reg m .rdi
  m.df = false ∧ RtPre rt S σ m ∧ RawVecAt m.dmem a h ∧ (reg m .rsi).toNat ≤ h.cap.toNat ∧
    BlocksLive σ m.dmem (h.block size) ∧
    (layoutArgs = true → (reg m .rcx).toNat = align ∧ (reg m .r8).toNat = size) ∧
    Disjoint ((a, 16) :: stackRegion m S :: h.block size) ∧ NotOwned σ [(a, 16)] ∧
    GotAt m S ((a, 16) :: h.block size) reserveGot ∧ NotOwned σ (gotRegions reserveGot)

/-- `do_reserve_and_handle`'s postcondition: the runtime goes to some `σ'`, memory changes only in
the `RawVecInner` and its old block (`RtPost`); the `RawVecInner` holds a capacity of at least
`len + additional` elements, of fewer than `2^63` bytes, and a pointer aligned to `align`; its block
is live and holds the old block's first `len` elements; it is the old block or one handed out
(`Moved`), and it replaces the old block among the live blocks (`h'.block size ++` the old list less
one copy of the old block). What a next call on the same `Vec` needs again holds: the runtime does
not own the `RawVecInner`, and it, the stack and the new block are pairwise apart; the direction
flag is clear. -/
def ReservePostFor (size align : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (h : VecHdr)
    (m m' : MachineData) : Prop :=
  let a := reg m .rdi; let len := (reg m .rsi).toNat
  ∃ σ' h', RtPost rt S σ σ' (fun p ↦ InRange a 16 p ∨ InRegions (h.block size) p) m m' ∧
    RawVecAt m'.dmem a h' ∧ len + (reg m .rdx).toNat ≤ h'.cap.toNat ∧
    size * h'.cap.toNat < 2 ^ 63 ∧ h'.ptr.toNat % align = 0 ∧
    BlocksLive σ' m'.dmem (h'.block size) ∧
    BytesAt m'.dmem h'.ptr (bytesOf m.dmem h.ptr (size * len)) ∧
    σ'.live = h'.block size ++ (h.block size).foldl List.erase σ.live ∧
    Moved S σ σ' m m' (h.block size) (h'.block size) ∧
    NotOwned σ' [(a, 16)] ∧ Disjoint ((a, 16) :: stackRegion m S :: h'.block size) ∧
    m'.df = false

/-- **The contract of `do_reserve_and_handle`'s copy `sym`**, for elements of `size` bytes aligned
to `align`, for every runtime state and `RawVecInner`. -/
def ReserveSpecFor [Host] (sym : Label) (size align : Nat) (layoutArgs : Bool) (rt : Runtime)
    (S : Nat) : Prop :=
  ∀ σ h, SpecOrStop (Kraken.label! sym) (ReservePreFor size align layoutArgs rt S σ h)
    (ReservePostFor size align rt S σ h)

end ProverAsm.Statement.RawVec

end
