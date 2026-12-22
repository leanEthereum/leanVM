module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Facts

/-!
# `stack_offsets`: the facts its cuts carry

Over the slice `sizes` of `n` blocks, its pointer `reg m0 .rsi`; ghost 26 the order's buffer of
`8 n` bytes (ghost 27), 32 the offsets' buffer. The runtime goes from the entry's `σ0` to a state
whose live blocks are the entry's and the buffers (`RtAt`, `NewBlk`).

- the fill (`PV`, `PT4`, `PT1`): the order's buffer holds `0, …, j - 1` (`Filled`);
- the sort (`PS`): it holds `0, …, n - 1`; after it (`PR`) the model's order `offsetsOrder sizes`
  (`sorted_eq_order`);
- the fold (`PF`, `PG`, `PE`): the offsets' buffer holds the fold's first `j` steps (`foldAt`), RAX
  its running total;
- the end (`PX`): the offsets' buffer holds the model's offsets, R12 their log-size.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Model.Layout
open ProverAsm.Bus.X64 (RtAt NewBlk)

set_option Elab.async false

@[expose] public section

/-- The order's buffer at `b` holds `0, …, j - 1`. -/
def Filled (d : DataMem) (b : BitVec 64) (j : Nat) : Prop :=
  ∀ i < j, UsizeAt d (b + BitVec.ofNat 64 (8 * i)) i

/-- The fold's state after its first `j` steps: the offsets and the running total. -/
abbrev foldAt (sizes : List Nat) (j : Nat) : List Nat × Nat :=
  ((offsetsOrder sizes).take j).foldl (offsetsStep sizes) (List.replicate sizes.length 0, 0)

/-- **The order's buffer**, ghost 26, `8 n` bytes (ghost 27): a block the runtime handed out during
the call, live with the entry's. -/
def BufAt [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (n : Nat) (σ : RtState)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RtAt rt σ0 m0 σ d ∧ σ.live = (g 26, 8 * n) :: σ0.live ∧ NewBlk σ0 m0 σ d (g 26) (8 * n) ∧
    g 26 ≠ 0 ∧ (g 26).toNat % 8 = 0

/-- After `malloc`: RAX (ghost 26) null with the live blocks as they were, or the order's buffer. -/
def PPm [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (sizes : List Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (g 27).toNat = 8 * sizes.length ∧ 0 < sizes.length ∧ ∃ σ, RtAt rt σ0 m0 σ d ∧
    ((g 26 = 0 ∧ σ.live = σ0.live) ∨ (g 26 ≠ 0 ∧ BufAt rt σ0 m0 sizes.length σ g d))

/-- The fill's vector loop: `j` elements filled, a multiple of `16` below the `n / 16 · 16` it
fills, RSI `8 j`, the next four in YMM0. -/
def PV [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (sizes : List Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  let n := sizes.length
  d.df = false ∧ (g 27).toNat = 8 * n ∧ ∃ σ, BufAt rt σ0 m0 n σ g d ∧ ∃ j, j % 16 = 0 ∧
    j < n / 16 * 16 ∧ (g 29).toNat = 8 * j ∧ (g 30).toNat = 8 * (n / 16 * 16) ∧
    (g 31).toNat = n / 16 * 16 ∧ g 28 = g 26 + g 29 ∧ (∀ l < 4, (g (41 + l)).toNat = j + l) ∧
    Filled d.dmem (g 26) j

/-- The fill's four-lane loop: `j` filled, a multiple of `4` below `n / 4 · 4`, the next four in
YMM0. -/
def PT4 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (sizes : List Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  let n := sizes.length
  d.df = false ∧ (g 27).toNat = 8 * n ∧ ∃ σ, BufAt rt σ0 m0 n σ g d ∧ ∃ j, j % 4 = 0 ∧
    j < n / 4 * 4 ∧ (g 29).toNat = j ∧ (g 30).toNat = n / 4 * 4 ∧
    g 28 = g 26 + g 29 * BitVec.ofNat 64 8 ∧ (∀ l < 4, (g (41 + l)).toNat = j + l) ∧
    Filled d.dmem (g 26) j

/-- The fill's scalar loop: `j < n` filled. -/
def PT1 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (sizes : List Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  let n := sizes.length
  d.df = false ∧ (g 27).toNat = 8 * n ∧ ∃ σ, BufAt rt σ0 m0 n σ g d ∧ ∃ j, j < n ∧
    (g 29).toNat = j ∧ g 28 = g 26 + g 29 * BitVec.ofNat 64 8 ∧ Filled d.dmem (g 26) j

/-- At a call of the sort: the order's buffer filled, `n` from `2`, below `21` (`lo`) or not. -/
def PS [Kraken.Labels] (lo : Bool) (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (sizes : List Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  let n := sizes.length
  d.df = false ∧ (g 27).toNat = 8 * n ∧ (decide (n < 21) = lo) ∧ 1 < n ∧
    ∃ σ, BufAt rt σ0 m0 n σ g d ∧ Filled d.dmem (g 26) n

/-- After the sort: the order's buffer holds the model's order. -/
def PR [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (sizes : List Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  let n := sizes.length
  d.df = false ∧ (g 27).toNat = 8 * n ∧ 0 < n ∧ ∃ σ, BufAt rt σ0 m0 n σ g d ∧
    UsizesAt d.dmem (g 26) (offsetsOrder sizes)

/-- After `calloc`: RAX (ghost 32) null with the live blocks the order's buffer and the entry's, or
the offsets' buffer of `8 n` zeros, live too. -/
def PPc [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (sizes : List Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  let n := sizes.length
  d.df = false ∧ (g 27).toNat = 8 * n ∧ 0 < n ∧ UsizesAt d.dmem (g 26) (offsetsOrder sizes) ∧
    ∃ σ, RtAt rt σ0 m0 σ d ∧ NewBlk σ0 m0 σ d (g 26) (8 * n) ∧ g 26 ≠ 0 ∧ (g 26).toNat % 8 = 0 ∧
    ((g 32 = 0 ∧ σ.live = (g 26, 8 * n) :: σ0.live) ∨
      (g 32 ≠ 0 ∧ σ.live = (g 32, 8 * n) :: (g 26, 8 * n) :: σ0.live ∧
        NewBlk σ0 m0 σ d (g 32) (8 * n) ∧ (g 32).toNat % 8 = 0 ∧
        UsizesAt d.dmem (g 32) (List.replicate n 0)))

/-- The two buffers: the order's holding the model's order, the offsets' holding the fold's state
after `j` steps, ghost 34 its total. -/
def Bufs [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (sizes : List Nat) (j : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  let n := sizes.length
  ∃ σ, RtAt rt σ0 m0 σ d ∧ σ.live = (g 32, 8 * n) :: (g 26, 8 * n) :: σ0.live ∧
    NewBlk σ0 m0 σ d (g 26) (8 * n) ∧ NewBlk σ0 m0 σ d (g 32) (8 * n) ∧ g 26 ≠ 0 ∧
    (g 26).toNat % 8 = 0 ∧ g 32 ≠ 0 ∧ (g 32).toNat % 8 = 0 ∧
    UsizesAt d.dmem (g 26) (offsetsOrder sizes) ∧ UsizesAt d.dmem (g 32) (foldAt sizes j).1 ∧
    (g 34).toNat = (foldAt sizes j).2

/-- The fold's head: `j < n` steps done, RDX `8 j`, the order's word at RBX + RDX. -/
def PF [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (sizes : List Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (g 27).toNat = 8 * sizes.length ∧ ∃ j < sizes.length, (g 33).toNat = 8 * j ∧
    g 28 = g 26 + g 33 ∧ Bufs rt σ0 m0 sizes j g d

/-- The fold's body: step `j`, its index (ghost 36) the order's `j`th, its size at ghost 35 and its
offset at ghost 28. -/
def PG [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (sizes : List Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (g 27).toNat = 8 * sizes.length ∧ ∃ (j : Nat) (h : j < sizes.length),
    (g 33).toNat = 8 * j ∧ (g 36).toNat = (offsetsOrder sizes)[j]'(by simpa using h) ∧
    g 35 = reg m0 .rsi + g 36 * BitVec.ofNat 64 8 ∧ g 28 = g 32 + g 36 * BitVec.ofNat 64 8 ∧
    Bufs rt σ0 m0 sizes j g d

/-- The fold's end: all `n` steps done, ghost 34 the total. -/
def PE [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (sizes : List Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (g 27).toNat = 8 * sizes.length ∧ 0 < sizes.length ∧
    Bufs rt σ0 m0 sizes sizes.length g d

/-- After `free`: the offsets' buffer (ghost 32) holds the model's offsets, a block handed out during
the call and the only new live one, R12 (ghost 37) their log-size; or no sizes, the dangling
pointer `8` and `0`. -/
def PX [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (sizes : List Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  let n := sizes.length
  d.df = false ∧ ((n = 0 ∧ g 32 = 8#64 ∧ g 37 = 0#64 ∧ RtAt rt σ0 m0 σ0 d) ∨
    (0 < n ∧ ∃ σ, RtAt rt σ0 m0 σ d ∧ σ.live = (g 32, 8 * n) :: σ0.live ∧
      NewBlk σ0 m0 σ d (g 32) (8 * n) ∧ g 32 ≠ 0 ∧ (g 32).toNat % 8 = 0 ∧
      UsizesAt d.dmem (g 32) (stackOffsetsRs sizes).1 ∧ (g 37).toNat = (stackOffsetsRs sizes).2))

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets
