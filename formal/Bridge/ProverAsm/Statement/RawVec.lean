module

public import Bridge.ProverAsm.Statement.TranscriptTier.Layout

/-!
# The growth of a `Vec`

Copy of `prover-fv/a-reserve` ef77941d1f, for `cpu::hints`' contracts; drop at the union refresh.

A `Vec` grows through `RawVecInner::reserve::do_reserve_and_handle::<Global>`, called as
`do_reserve_and_handle(&mut vec.buf, len, additional)` (RDI, RSI, RDX) when fewer than `additional`
elements are free, or through `RawVec<T>::grow_one(&mut vec.buf)` (RDI) when a push finds it full
(`GrowOneSpecFor`). Both end in `finish_grow` and share their postcondition (`GrownPost`).
`vec.buf` is a `RawVecInner`: 16 bytes, the capacity and the pointer (`VecHdr`); its block is
`size · capacity` bytes for elements of `size` bytes (`VecHdr.block`). Each crate that grows a `Vec`
has its own copy of the function (`sym`). A copy whose crate grows `Vec`s of several element types
takes the element's alignment and size as arguments, in RCX and R8 (`layoutArgs`); a copy whose
crate grows one element type, and each `grow_one`, has them in its code.

The capacity becomes at least `len + additional`, the first `len` elements move with the block, and
the block is the old one regrown by `realloc` or a new one from `malloc` (both through their GOT
slots, which `RtPre`'s `GotSlots` states), aligned to the element's alignment `align`. If `len + additional` or the new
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

/-- The 16 bytes at `a` are a `RawVecInner` with capacity and pointer `h`. -/
def RawVecAt (d : DataMem) (a : BitVec 64) (h : VecHdr) : Prop :=
  WordAt d a 8 h.cap.toNat ∧ WordAt d (a + 8#64) 8 h.ptr.toNat

/-- `do_reserve_and_handle`'s precondition, for elements of `size` bytes aligned to `align`, with
the runtime at `σ` and `S` bytes of stack: the direction flag clear; RDI a `RawVecInner` with
capacity and pointer `h`, its block live; RSI the length, at most the capacity; with `layoutArgs`,
RCX the alignment and R8 the size; the `RawVecInner`, the stack and the block pairwise apart, the
`RawVecInner` not the runtime's and apart from the runtime's GOT slots. -/
def ReservePreFor [Kraken.Labels] (size align : Nat) (layoutArgs : Bool) (rt : Runtime) (S : Nat)
    (σ : RtState) (h : VecHdr) (m : MachineData) : Prop :=
  let a := reg m .rdi
  m.df = false ∧ RtPre rt S σ m ∧ RawVecAt m.dmem a h ∧ (reg m .rsi).toNat ≤ h.cap.toNat ∧
    BlocksLive σ m.dmem (h.block size) ∧
    (layoutArgs = true → (reg m .rcx).toNat = align ∧ (reg m .r8).toNat = size) ∧
    Disjoint ((a, 16) :: stackRegion m S :: h.block size) ∧ NotOwned σ [(a, 16)] ∧ GotApart a 16

/-- **A `RawVecInner` grown**, for elements of `size` bytes aligned to `align`, from `m` to `m'`, its
new capacity satisfying `P`, its first `keep` elements kept: the runtime goes to some `σ'`, memory
changes only in the `RawVecInner` at RDI and its old block, which `realloc` may unmap (`RtPostRel`); the `RawVecInner` holds a
capacity `cap'` with `P cap'`, of fewer than `2^63` bytes, and a pointer aligned to `align`; its block
is live and holds the old block's first `keep` elements; it is the old block or one handed out
(`Moved`), and it replaces the old block among the live blocks (`h'.block size ++` the old list less
the old block, as `ReallocSpec` has it). What a next call on the same `Vec` needs again holds: the
runtime does not own the `RawVecInner`, and it, the stack and the new block are pairwise apart; the
hole is left alone (`HoleKept`); the direction flag is clear. -/
def GrownPost [Kraken.Labels] (size align : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (h : VecHdr)
    (P : Nat → Prop) (keep : Nat) (m m' : MachineData) : Prop :=
  let a := reg m .rdi
  ∃ σ' h', RtPostRel rt S σ σ' (fun p ↦ InRange a 16 p ∨ InRegions (h.block size) p) (InRegions (h.block size)) m m' ∧
    RawVecAt m'.dmem a h' ∧ P h'.cap.toNat ∧
    size * h'.cap.toNat < 2 ^ 63 ∧ h'.ptr.toNat % align = 0 ∧
    BlocksLive σ' m'.dmem (h'.block size) ∧
    BytesAt m'.dmem h'.ptr (bytesOf m.dmem h.ptr (size * keep)) ∧
    σ'.live = h'.block size ++ (h.block size).foldl List.erase σ.live ∧
    Moved S σ σ' m m' (h.block size) (h'.block size) ∧
    NotOwned σ' [(a, 16)] ∧ Disjoint ((a, 16) :: stackRegion m S :: h'.block size) ∧
    HoleKept m m' ∧ m'.df = false

/-- `do_reserve_and_handle`'s postcondition: the `RawVecInner` grown (`GrownPost`) to a capacity of
at least `len + additional` (RSI, RDX), its first `len` elements kept. -/
def ReservePostFor [Kraken.Labels] (size align : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (h : VecHdr)
    (m m' : MachineData) : Prop :=
  GrownPost size align rt S σ h (fun c ↦ (reg m .rsi).toNat + (reg m .rdx).toNat ≤ c)
    (reg m .rsi).toNat m m'

/-- **The contract of `do_reserve_and_handle`'s copy `sym`**, for elements of `size` bytes aligned
to `align`, for every runtime state and `RawVecInner`. -/
def ReserveSpecFor [Host] (sym : Label) (size align : Nat) (layoutArgs : Bool) (rt : Runtime)
    (S : Nat) : Prop :=
  ∀ σ h, SpecOrStop (Kraken.label! sym) (ReservePreFor size align layoutArgs rt S σ h)
    (ReservePostFor size align rt S σ h)

/-! ## `grow_one` -/

/-- `RawVec<segments::Event>::grow_one`, `lean_vm_core`'s: `Event` is 32 bytes aligned to 8. -/
def eventGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu8segments5EventE8grow_oneBS_"

/-- `grow_one`'s precondition, for elements of `size` bytes, with the runtime at `σ` and `S` bytes
of stack: as `ReservePreFor` without a length or layout argument (`grow_one(&mut vec.buf)`, RDI,
called when the `Vec` is full), and the block below `2^63` bytes, as a `RawVec` keeps it. -/
def GrowOnePreFor [Kraken.Labels] (size : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (h : VecHdr)
    (m : MachineData) : Prop :=
  let a := reg m .rdi
  m.df = false ∧ RtPre rt S σ m ∧ RawVecAt m.dmem a h ∧ size * h.cap.toNat < 2 ^ 63 ∧
    BlocksLive σ m.dmem (h.block size) ∧
    Disjoint ((a, 16) :: stackRegion m S :: h.block size) ∧ NotOwned σ [(a, 16)] ∧ GotApart a 16

/-- `grow_one`'s postcondition: the `RawVecInner` grown (`GrownPost`) to the capacity the code
computes, twice the old one and at least 4 (so at least one more), every old element kept. -/
def GrowOnePostFor [Kraken.Labels] (size align : Nat) (rt : Runtime) (S : Nat) (σ : RtState)
    (h : VecHdr) (m m' : MachineData) : Prop :=
  GrownPost size align rt S σ h (fun c ↦ c = max (2 * h.cap.toNat) 4) h.cap.toNat m m'

/-- **The contract of `grow_one`'s copy `sym`**, for elements of `size` bytes aligned to `align`,
for every runtime state and `RawVecInner`. If the allocation fails, the run reaches
`raw_vec::handle_error`, a stop entry. -/
def GrowOneSpecFor [Host] (sym : Label) (size align : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h, SpecOrStop (Kraken.label! sym) (GrowOnePreFor size rt S σ h)
    (GrowOnePostFor size align rt S σ h)

end ProverAsm.Statement.RawVec

end
