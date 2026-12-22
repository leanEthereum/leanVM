module

public import Bridge.ProverAsm.Statement.TranscriptTier.Layout

/-!
# The growth of a `Vec<u8>`

`ProverState`'s methods grow the proof's `Vec<u8>` through `RawVecInner::reserve::
do_reserve_and_handle` (`reserveSym`), called as `do_reserve_and_handle(&mut vec.buf, len,
additional)` (RDI, RSI, RDX) when fewer than `additional` bytes are free. It is code of the pinned
prover, like Rust's allocation entries (`RustAllocSpec`, `Runtime/Alloc.lean`): its contract
`ReserveSpec` is not a hypothesis of the end theorem but a statement its proofs discharge, from
`finish_grow`'s code and the allocator's contracts. The transcript's contracts take it as a
callee's contract.

The capacity becomes at least `len + additional`, the first `len` bytes move with the block, and
the block is the old one or one the allocator handed out. If `len + additional` overflows, or the
allocation fails, the run reaches `raw_vec::handle_error`, a stop entry (`SpecOrStop`).
-/

@[expose] public section

namespace ProverAsm.Statement.TranscriptTier

open NativeRustcX64 ProverAsm.Runtime

/-- `do_reserve_and_handle`'s precondition, with the runtime at `σ`: RDI is a `Vec<u8>` holding
`bytes` (capacity and pointer `h`), RSI their count; the runtime's precondition with `S` bytes of
stack; the `Vec`'s 24 bytes neither the runtime's nor on the scratch stack. -/
def ReservePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (h : VecHdr) (bytes : List UInt8)
    (m : MachineData) : Prop :=
  let a := reg m .rdi
  m.df = false ∧ RtPre rt S σ m ∧ BytesVecAt σ m.dmem a h bytes ∧ (reg m .rsi).toNat = bytes.length ∧
    Disjoint ((a, vecSize) :: stackRegion m S :: h.block 1) ∧ NotOwned σ [(a, vecSize)]

/-- `do_reserve_and_handle`'s postcondition: the runtime goes to some `σ'`, memory changes only in
the `Vec`'s capacity and pointer and its old block (`RtPost`), and the `Vec` holds the same bytes
in a block of at least `len + additional` bytes that replaces the old one among the live blocks.
What a next call on the same `Vec` needs again holds: the runtime does not own the `Vec`'s 24 bytes,
and they, the stack and the new block are pairwise apart. -/
def ReservePost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (h : VecHdr) (bytes : List UInt8)
    (m m' : MachineData) : Prop :=
  let a := reg m .rdi
  ∃ σ' h', RtPost rt S σ σ' (fun p ↦ InRange a 16 p ∨ InRegions (h.block 1) p) m m' ∧
    BytesVecAt σ' m'.dmem a h' bytes ∧ bytes.length + (reg m .rdx).toNat ≤ h'.cap.toNat ∧
    LiveSwap σ σ' (h.block 1) (h'.block 1) ∧ Moved S σ σ' m m' (h.block 1) (h'.block 1) ∧
    NotOwned σ' [(a, vecSize)] ∧ Disjoint ((a, vecSize) :: stackRegion m S :: h'.block 1) ∧
    m'.df = false

/-- **The contract of `do_reserve_and_handle`** on a `Vec<u8>`, for every runtime state, `Vec` and
contents. -/
def ReserveSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h bytes, SpecOrStop (Kraken.label! reserveSym) (ReservePre rt S σ h bytes) (ReservePost rt S σ h bytes)

end ProverAsm.Statement.TranscriptTier

end
