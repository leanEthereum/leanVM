module

public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.Elf.X64.Spec.Got

/-!
# The growth of a `Vec` of `lean_vm_core`, by contract

`RawVecInner::reserve::do_reserve_and_handle` of the `lean_vm_core` crate (`reserveLabel`), called
as `do_reserve_and_handle(&mut vec.buf, len, additional, align, elem_size)` (RDI, RSI, RDX, RCX,
R8) when fewer than `additional` elements are free: the capacity becomes at least
`len + additional`, the first `len` elements move with the block, and the block is the old one
regrown by `realloc` or a new one from `malloc` (`finish_grow`, which it calls, through the GOT slots
`reserveGot`). If `len + additional` or the new size overflows, or the allocation fails, the run
reaches `raw_vec::handle_error`, a stop entry (`SpecOrStop`).

`ReserveSpec` is the contract `layout_of`'s code calls it under; its proof, from the code of
`do_reserve_and_handle` and `finish_grow` and the allocator's contracts, is still to come. It is
stated for elements aligned to `8` (`Coord`, `Block`, `Form`, ...): `finish_grow` then never takes
its `posix_memalign` path.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

/-- `RawVecInner::reserve::do_reserve_and_handle`, `lean_vm_core`'s. -/
def reserveLabel : Label :=
  "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-- The C functions `finish_grow` calls through their GOT slots. -/
def reserveGot : List Label := ["malloc", "realloc", "posix_memalign", "memcpy", "free"]

/-- The GOT slots of `syms` hold their functions' addresses, apart from the stack and the areas, none
of them the runtime's. -/
def GotOwn [Kraken.Labels] (σ : RtState) (S : Nat) (areas : List (BitVec 64 × Nat))
    (syms : List Label) (m : MachineData) : Prop :=
  GotAt m S areas syms ∧ ∀ l ∈ syms, ∀ i < 8, ¬ σ.own (off (gotAddr l) i)

/-- `do_reserve_and_handle`'s precondition, with the runtime at `σ` and `S` bytes of stack: RDI a
`RawVecInner` of capacity `cap` and pointer `p` (16 bytes, neither the runtime's nor on the stack);
RSI the length `len ≤ cap`, RDX `additional`, RCX the alignment `8`, R8 the element size, a
positive multiple of `8`; the block `p` of `cap` elements live when `cap` is positive; the GOT
slots; the direction flag clear. -/
def ReservePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (cap : Nat) (p : BitVec 64)
    (m : MachineData) : Prop :=
  let a := reg m .rdi; let size := (reg m .r8).toNat
  RtPre rt S σ m ∧ UsizeAt m.dmem a cap ∧ UsizeAt m.dmem (off a 8) p.toNat ∧
    Regions σ m S [(a, 16)] ∧ (reg m .rsi).toNat ≤ cap ∧ (reg m .rcx).toNat = 8 ∧
    0 < size ∧ size % 8 = 0 ∧ (0 < cap → (p, cap * size) ∈ σ.live) ∧
    GotOwn σ S [(a, 16)] reserveGot m ∧ m.df = false

/-- `do_reserve_and_handle`'s postcondition: the runtime goes to some `σ'`, memory changes only in
the `RawVecInner` and its old block (`RtPost`), and the runtime takes none of the `RawVecInner`'s bytes;
the `RawVecInner` holds a capacity `cap'` of at least
`len + additional` elements, below `2^63` bytes, and a nonzero pointer `p'` aligned to `8`, a block
handed out from the runtime's memory, unmapped memory or the old block, which holds the old block's
first `len` elements and replaces it among the live blocks; the direction flag clear. -/
def ReservePost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (cap : Nat) (p : BitVec 64)
    (m m' : MachineData) : Prop :=
  let a := reg m .rdi; let size := (reg m .r8).toNat; let len := (reg m .rsi).toNat
  ∃ (σ' : RtState) (cap' : Nat) (p' : BitVec 64),
    RtPost rt S σ σ' (fun x ↦ InRange a 16 x ∨ InRange p (cap * size) x) m m' ∧
    (∀ x, InRange a 16 x → ¬ σ'.own x) ∧
    UsizeAt m'.dmem a cap' ∧ UsizeAt m'.dmem (off a 8) p'.toNat ∧
    len + (reg m .rdx).toNat ≤ cap' ∧ cap' * size < 2 ^ 63 ∧ p' ≠ 0 ∧ p'.toNat % 8 = 0 ∧
    Handed S σ σ' (InRange p (cap * size)) m m' p' (cap' * size) ∧
    BytesAt m'.dmem p' (bytesOf m.dmem p (len * size)) ∧
    σ'.live = (p', cap' * size) :: σ.live.erase (p, cap * size) ∧ m'.df = false

/-- **`do_reserve_and_handle`'s contract**, for every runtime state and `RawVecInner`. -/
def ReserveSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ cap p, SpecOrStop (Kraken.label! reserveLabel) (ReservePre rt S σ cap p) (ReservePost rt S σ cap p)

end ProverAsm.Bus.X64.LayoutOf

end
