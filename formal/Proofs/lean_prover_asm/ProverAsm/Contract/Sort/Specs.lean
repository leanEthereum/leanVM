module

public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverAsm.Model.Sort.Order

/-!
# The prover's slice sorts, by contract

The monomorphs of `core::slice::sort` that `leaf::prove_balance` and the witness build call, in the pinned `x86v3clmul`
tier. Each sorts the slice at RDI, its length in RSI; the comparison closure is zero-sized and inlined, so no other
argument is read. Their sites:

| function | element | order | called by |
| --- | --- | --- | --- |
| `insertion_sort_shift_left<(usize, usize)>` | 16 bytes | lexicographic | `shapes.sort_unstable()` below `21` |
| `ipnsort<(usize, usize)>` | 16 bytes | lexicographic | `shapes.sort_unstable()` from `21` |
| `ipnsort<Range<usize>>` | 16 bytes, `start` at `0` | by `start` | `ones.sort_unstable_by_key(\|r\| r.start)` from `21` |
| `insertion_sort_shift_left<&LeafBlock>` | a pointer | stable, by `offset` | `group.sort_by_key(\|b\| b.offset)` below `21` |
| `driftsort_main<&LeafBlock>` | a pointer | stable, by `offset` | `group.sort_by_key(\|b\| b.offset)` from `21` |
| `ipnsort<(usize, Placement)>` | 24 bytes, `index` at `16` | by `index` | `split_stack`'s `order.sort_unstable_by_key(\|(_, p)\| p.index)` from `21` |

The callers call `insertion_sort_shift_left` on `2` to `20` elements (`sort_by_key` and `sort_unstable` return below
`2`); the compiled loop reads the second element before its first test. They call `ipnsort` and `driftsort_main` from
`21` elements on.

An unstable sort's slice ends a permutation of itself sorted by its order (`Pairwise`); a stable sort's ends
`stableSort` (`Model.Sort`), `List.mergeSort` by the key, which keeps equal keys in their order. A `LeafBlock`'s `offset` is its word at
`32` (`-Zprint-type-sizes`, `Contract.Bus.Callees`); the sort reads it through each pointer (`OffsetsAt`).

The slice ends strictly below `2^64` (`v.toNat + sz * len < 2 ^ 64`): the compiled loops form the end pointer `v + sz
len`. Each sort writes only the slice and its stack: `RtPost` with the slice as `G`, the runtime owning none of it after,
the live blocks as they were (`driftsort_main`'s buffer above `512` elements is `malloc`'d and `free`d).
-/

@[expose] public section

namespace ProverAsm.Contract.Sort

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Sort (LexLe stableSort)

/-! ## Labels -/

/-- `insertion_sort_shift_left<(usize, usize), <(usize, usize) as PartialOrd>::lt>`. -/
def insertionUULabel : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared9smallsort25insertion_sort_shift_leftTjjENvYB1m_NtNtBa_3cmp10PartialOrd2ltECsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-- `ipnsort<(usize, usize), <(usize, usize) as PartialOrd>::lt>`. -/
def ipnsortUULabel : Label :=
  "_RINvNtNtNtCskADBYZwJmSU_4core5slice4sort8unstable7ipnsortTjjENvYBT_NtNtB8_3cmp10PartialOrd2ltECsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-- `ipnsort<Range<usize>, _>` for `build_leaves`' `ones.sort_unstable_by_key(|r| r.start)`. -/
def ipnsortRangeLabel : Label :=
  "_RINvNtNtNtCskADBYZwJmSU_4core5slice4sort8unstable7ipnsortINtNtNtB8_3ops5range5RangejENCINvMB6_SBT_20sort_unstable_by_keyjNCNCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf12build_leavess8_0s0_0E0EB23_"

/-- `insertion_sort_shift_left<&LeafBlock, _>` for `build_leaves`' `group.sort_by_key(|b| b.offset)`. -/
def insertionBlocksLabel : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared9smallsort25insertion_sort_shift_leftRNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf9LeafBlockNCINvMNtCsgFX3jaOk65H_5alloc5sliceSB1m_11sort_by_keyjNCNCNvB1p_12build_leavess3_0s_0E0EB1r_"

/-- `driftsort_main<&LeafBlock, _, Vec<&LeafBlock>>` for `build_leaves`' `group.sort_by_key(|b| b.offset)`. -/
def driftsortBlocksLabel : Label :=
  "_RINvNtNtNtCskADBYZwJmSU_4core5slice4sort6stable14driftsort_mainRNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf9LeafBlockNCINvMNtCsgFX3jaOk65H_5alloc5sliceSBZ_11sort_by_keyjNCNCNvB12_12build_leavess3_0s_0E0INtNtB24_3vec3VecBZ_EEB14_"

/-- `ipnsort<(usize, Placement), _>` for `split_stack`'s `order.sort_unstable_by_key(|(_, p)| p.index)`. -/
def ipnsortLabel : Label :=
  "_RINvNtNtNtCskADBYZwJmSU_4core5slice4sort8unstable7ipnsortTjNtNtCs2L9M1WNSt1a_8verifier11multilinear9PlacementENCINvMB6_SBT_20sort_unstable_by_keyyNCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul7witness11split_stacks_0E0EB2q_"

/-! ## Slices and orders -/

/-- The elements `xs` at `a`, `sz` bytes each: element `i` at `a + sz i`, as `At` says. -/
def ElemsAt {α : Type} (At : DataMem → BitVec 64 → α → Prop) (sz : Nat) (d : DataMem) (a : BitVec 64)
    (xs : List α) : Prop :=
  ∀ i (h : i < xs.length), At d (off a (sz * i)) xs[i]

/-- A pair of `usize`s, `(usize, usize)` or `Range<usize>`: the first word at `0`, the second at `8`. -/
def PairAt (d : DataMem) (a : BitVec 64) (x : Nat × Nat) : Prop :=
  UsizeAt d a x.1 ∧ UsizeAt d (off a 8) x.2

/-- A `(usize, Placement)`: the `usize` at `0`, `variables` at `8`, `index` at `16`. -/
def TripleAt (d : DataMem) (a : BitVec 64) (x : Nat × Nat × Nat) : Prop :=
  UsizeAt d a x.1 ∧ UsizeAt d (off a 8) x.2.1 ∧ UsizeAt d (off a 16) x.2.2

/-- A `(usize, F192)`, 32 bytes (its `heapsort` scales an index by `shlq $5` and swaps one 32-byte `vmovups`): the
`usize` at `0`, the `F192`'s three limbs at `8` (`E.toBytes`). -/
def UsizeEAt (d : DataMem) (a : BitVec 64) (x : Nat × LeanVM.Parameters.E) : Prop :=
  UsizeAt d a x.1 ∧ BytesAt d (off a 8) x.2.toBytes

/-! ## The contracts' shape -/

/-- A sort's entry: the runtime at `σ`, `S` bytes of stack; the `n ≥ n0` (RSI) elements `xs` at RDI, `sz` bytes each,
ending below `2^64` and at most `isize::MAX` bytes long, as every Rust slice is (`sz n < 2^63`: the 16-byte `ipnsort`s
compute the pair count as `(n >> 1) & 0x03FFFFFFFFFFFFFE`, asm 293 and 303, which drops bit 58, so they are wrong for
`2^59 ≤ n < 2^60`); the slice off the stack, none of the runtime's (`Regions`); the direction flag clear; RSP 8 past a
multiple of 16, as the System V ABI has it at a function's entry (the unstable sorts spill elements below RSP with the
aligned `vmovaps`, which faults otherwise). -/
def SortPre [Kraken.Labels] {α : Type} (rt : Runtime) (S : Nat) (σ : RtState)
    (At : DataMem → BitVec 64 → α → Prop) (sz n0 : Nat) (xs : List α) (m : MachineData) : Prop :=
  let v := reg m .rdi
  RtPre rt S σ m ∧ ElemsAt At sz m.dmem v xs ∧ (reg m .rsi).toNat = xs.length ∧ n0 ≤ xs.length ∧
    v.toNat + sz * xs.length < 2 ^ 64 ∧ sz * xs.length < 2 ^ 63 ∧ Regions σ m S [(v, sz * xs.length)] ∧ m.df = false ∧
    (rspOf m).toNat % 16 = 8

/-- A sort's return: memory changed only in the slice (`RtPost`), which the runtime does not own after and which holds
`ys`, a permutation of `xs` with `Sorted ys`; the live blocks as they were; the direction flag clear. -/
def SortPost [Kraken.Labels] {α : Type} (rt : Runtime) (S : Nat) (σ : RtState)
    (At : DataMem → BitVec 64 → α → Prop) (sz : Nat) (Sorted : List α → Prop) (xs : List α)
    (m m' : MachineData) : Prop :=
  let v := reg m .rdi
  ∃ (σ' : RtState) (ys : List α), RtPost rt S σ σ' (InRange v (sz * xs.length)) m m' ∧ σ'.live = σ.live ∧
    (∀ p, InRange v (sz * xs.length) p → ¬ σ'.own p) ∧ ElemsAt At sz m'.dmem v ys ∧ ys.Perm xs ∧ Sorted ys ∧
    m'.df = false

/-! ## `(usize, usize)` -/

/-- **`insertion_sort_shift_left<(usize, usize)>`'s contract**: `2` to any number of pairs, sorted lexicographically. -/
def InsertionUUSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ xs, SpecOrStop (Kraken.label! insertionUULabel) (SortPre rt S σ PairAt 16 2 xs)
    (SortPost rt S σ PairAt 16 (List.Pairwise LexLe) xs)

/-- **`ipnsort<(usize, usize)>`'s contract**: `21` or more pairs, sorted lexicographically. -/
def IpnsortUUSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ xs, SpecOrStop (Kraken.label! ipnsortUULabel) (SortPre rt S σ PairAt 16 21 xs)
    (SortPost rt S σ PairAt 16 (List.Pairwise LexLe) xs)

/-! ## `Range<usize>` -/

/-- **`ipnsort<Range<usize>>`'s contract**: `21` or more ranges, sorted by `start`. -/
def IpnsortRangeSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ xs, SpecOrStop (Kraken.label! ipnsortRangeLabel) (SortPre rt S σ PairAt 16 21 xs)
    (SortPost rt S σ PairAt 16 (List.Pairwise fun x y ↦ x.1 ≤ y.1) xs)

/-! ## `&LeafBlock` -/

/-- The pointers `ps` increase (the caller collects them from `blocks.iter()`); the `offset` of the `LeafBlock` at each,
at `p + 32`, is `key p`; its 8 bytes off the stack, none of the runtime's and apart from the slice of `ps` at `v`. -/
def OffsetsAt [Kraken.Labels] (σ : RtState) (S : Nat) (m : MachineData) (v : BitVec 64) (ps : List Nat)
    (key : Nat → Nat) : Prop :=
  ps.Pairwise (· < ·) ∧ ∀ p ∈ ps, UsizeAt m.dmem (off (BitVec.ofNat 64 p) 32) (key p) ∧
    Regions σ m S [(v, 8 * ps.length), (off (BitVec.ofNat 64 p) 32, 8)]

/-- **`insertion_sort_shift_left<&LeafBlock>`'s contract**: `2` to any number of pointers, ending stably sorted by
their blocks' `offset`s. -/
def InsertionBlocksSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ ps key, SpecOrStop (Kraken.label! insertionBlocksLabel)
    (fun m ↦ SortPre rt S σ UsizeAt 8 2 ps m ∧ OffsetsAt σ S m (reg m .rdi) ps key)
    (SortPost rt S σ UsizeAt 8 (· = stableSort key ps) ps)

/-- **`driftsort_main<&LeafBlock>`'s contract**: `21` or more pointers, ending stably sorted by their blocks'
`offset`s. -/
def DriftsortBlocksSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ ps key, SpecOrStop (Kraken.label! driftsortBlocksLabel)
    (fun m ↦ SortPre rt S σ UsizeAt 8 21 ps m ∧ OffsetsAt σ S m (reg m .rdi) ps key)
    (SortPost rt S σ UsizeAt 8 (· = stableSort key ps) ps)

/-! ## `(usize, Placement)` -/

/-- **`ipnsort<(usize, Placement)>`'s contract**: `21` or more pairs, sorted by the placement's `index`. -/
def IpnsortSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ xs, SpecOrStop (Kraken.label! ipnsortLabel) (SortPre rt S σ TripleAt 24 21 xs)
    (SortPost rt S σ TripleAt 24 (List.Pairwise fun x y ↦ x.2.2 ≤ y.2.2) xs)

end ProverAsm.Contract.Sort

end
