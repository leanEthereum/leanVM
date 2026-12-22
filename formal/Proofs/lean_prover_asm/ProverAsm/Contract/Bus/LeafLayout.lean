module

public import ProverAsm.Contract.Bus.Balance
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Contract

/-!
# `leaf::layout`'s machine-code contract

`leaf::layout(blocks: &[Block]) -> Layout` (`crates/prover/lean_vm_core/src/leaf.rs`) of the pinned `x86v3clmul` tier:
RDI the result's 32 bytes, RSI and RDX the slice `blocks` (40 bytes each, `kappa` at `24`). It copies the blocks'
`kappa`s into a `malloc`'d buffer, calls `stack_offsets` on it into its frame, copies the 32 bytes of the result
(`(Vec<u64>, usize)`: the offsets' capacity, pointer, length at `0`, `8`, `16`, the log-size at `24`, as `Layout`'s
`offsets` and `mu`) to RDI and tail-calls `free` on the buffer. Its contract is `stack_offsets`' on the `kappa`s
(`StackOffsets.StackOffsetsSpec`), the result the model's `layout`.
-/

@[expose] public section

namespace ProverAsm.Contract.Bus.LeafLayout

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Model.Bus.Balance ProverAsm.Bus.X64.LayoutOf.StackOffsets

/-- `leaf::layout`. -/
def leafLayoutLabel : Label := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf6layout"

/-- The blocks' `kappa`s from `p`, each at `24` of its 40 bytes, the slice data memory and not wrapping. -/
def KappasAt (d : DataMem) (p : BitVec 64) (bs : List Block) : Prop :=
  NoWrap p (40 * bs.length) ∧ Mapped d p (40 * bs.length) ∧
    ∀ i (h : i < bs.length), UsizeAt d (off p (40 * i + 24)) bs[i].kappa

/-- The areas `layout` hands `stack_offsets`' contract: the result's 32 bytes at `a`, the blocks' `40 n` bytes at
`p` and the dangling pointer `8` of an empty buffer, which `layout` passes for no blocks. -/
def leafAreas (a p : BitVec 64) (n : Nat) : List (BitVec 64 × Nat) := [(a, 32), (p, 40 * n), (8#64, 0)]

/-- `layout`'s entry state, with the runtime at `σ` and `S` bytes of stack: the result's 32 bytes at RDI; the
blocks' `kappa`s at RSI, their count in RDX; each `kappa` below `64`, their powers of two summing below `2^64`
(`stack_offsets`' bounds); the result, the blocks and the dangling pointer `8` (`leafAreas`) apart, off the stack,
none the runtime's; `stack_offsets`' constant pools; the direction flag clear. -/
def LeafLayoutPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (bs : List Block) (m : MachineData) : Prop :=
  let a := reg m .rdi; let p := reg m .rsi
  RtPre rt S σ m ∧ Mapped m.dmem a 32 ∧ KappasAt m.dmem p bs ∧ (reg m .rdx).toNat = bs.length ∧
    (∀ b ∈ bs, b.kappa < 64) ∧ ((bs.map fun b ↦ 2 ^ b.kappa).sum < 2 ^ 64) ∧
    Regions σ m S (leafAreas a p bs.length) ∧ PoolsAt σ S (leafAreas a p bs.length) m ∧ m.df = false

/-- `layout`'s return: memory changes only in the result (`RtPost`), which the runtime is not given (`NoGift`); the
result holds the model's `layout`, its offsets in a `Vec<usize>` of capacity `n`, the buffer `q` a block of `8 n`
bytes handed out during the call and the one new live block (none for no blocks); the direction flag clear. -/
def LeafLayoutPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (bs : List Block) (m m' : MachineData) :
    Prop :=
  let a := reg m .rdi; let n := bs.length
  ∃ (σ' : RtState) (q : BitVec 64), RtPost rt S σ σ' (InRange a 32) m m' ∧ NoGift σ σ' m ∧
    VecUsizesAt m'.dmem a q (layout bs).offsets ∧ UsizeAt m'.dmem a n ∧ UsizeAt m'.dmem (off a 24) (layout bs).mu ∧
    (n = 0 ∧ σ'.live = σ.live ∨
      0 < n ∧ Handed S σ σ' (fun _ ↦ False) m m' q (8 * n) ∧ σ'.live = (q, 8 * n) :: σ.live) ∧
    m'.df = false

/-- **`leaf::layout`'s contract.** -/
def LeafLayoutSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ bs, SpecOrStop (Kraken.label! leafLayoutLabel) (LeafLayoutPre rt S σ bs) (LeafLayoutPost rt S σ bs)

end ProverAsm.Contract.Bus.LeafLayout

end
