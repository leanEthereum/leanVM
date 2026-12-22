module

public import ProverAsm.Contract.Sort.Specs

/-!
# The unstable sorts' callees, by contract

Each `ipnsort` (`Specs`) scans the slice's presorted run and reverses a strictly descending one; any other slice it
tail-calls into its own monomorph of `core::slice::sort::unstable::quicksort::quicksort`. The quicksorts call, of the
same monomorph:

| function | `(usize, usize)` | `Range<usize>` | `(usize, Placement)` |
| --- | --- | --- | --- |
| `heapsort(v, len)`, the limit spent | tail call | tail call | tail call |
| `median3_rec(a, b, c, n)`, from `64` elements | call | call | call |
| the small sort, below `33` elements | `sort8_stable` inlined | `sort8_stable` inlined | `small_sort_general` (tail call) |
| `quicksort` on the left part | call | call | call |

One shape serves the three element types, as `Specs`' contracts do (`At`, `sz`, the order `Le`):

- `UnstableSpec`: the slice at RDI, its length in RSI, from `n0` to `n1` elements, ending a sorted permutation
  (`SortPre`, `SortPost`): `heapsort` (`1` to any), `small_sort_general` (`0` to `32`).
- `QuicksortSpec`: as `UnstableSpec`, with the ancestor pivot at RDX (`AncAt`: none, or an element at most every
  element of the slice, apart from it) and the recursion limit in ECX at most `L`; the stack it needs grows with `L`.
- `Median3Spec`: three runs of `n ≥ 1` elements (RCX) at RDI, RSI, RDX inside the slice `xs` at `v`; returns in RAX
  the address of one of `xs`' elements, memory as it was but for the stack.
- `Sort8Spec`: the `8` elements `xs` at RDI; the `8` elements at RSI become a sorted permutation of `xs`, the `8` at
  RDX its scratch.

Two more `heapsort`s take `UnstableSpec`: of `usize` by `<` (`UsizeAt`, 8 bytes; `pcs`' `sort_unstable()`) and of
`(usize, F192)` by the `usize` (`UsizeEAt`, 32 bytes; `transpose_forward_ntt_sparse_ext`), each tail-called by its own
`quicksort` from `33` elements.

Each writes only its slice (or its output and scratch) and its stack: `RtPost` with the runtime's state the caller's.
-/

@[expose] public section

namespace ProverAsm.Contract.Sort

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

/-! ## Labels -/

/-- `quicksort<(usize, usize), lt>`. -/
def quicksortUULabel : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort8unstable9quicksort9quicksortTjjENvYB17_NtNtBa_3cmp10PartialOrd2ltECsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-- `heapsort<(usize, usize), lt>`. -/
def heapsortUULabel : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort8unstable8heapsort8heapsortTjjENvYB15_NtNtBa_3cmp10PartialOrd2ltECsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-- `median3_rec<(usize, usize), lt>`. -/
def median3UULabel : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared5pivot11median3_recTjjENvYB14_NtNtBa_3cmp10PartialOrd2ltECsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-- `sort8_stable<(usize, usize), lt>`. -/
def sort8UULabel : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared9smallsort12sort8_stableTjjENvYB19_NtNtBa_3cmp10PartialOrd2ltECsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-- `quicksort<Range<usize>, _>` for `build_leaves`' `ones.sort_unstable_by_key(|r| r.start)`. -/
def quicksortRangeLabel : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort8unstable9quicksort9quicksortINtNtNtBa_3ops5range5RangejENCINvMB8_SB17_20sort_unstable_by_keyjNCNCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf12build_leavess8_0s0_0E0EB2i_"

/-- `heapsort<Range<usize>, _>`. -/
def heapsortRangeLabel : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort8unstable8heapsort8heapsortINtNtNtBa_3ops5range5RangejENCINvMB8_SB15_20sort_unstable_by_keyjNCNCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf12build_leavess8_0s0_0E0EB2g_"

/-- `median3_rec<Range<usize>, _>`. -/
def median3RangeLabel : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared5pivot11median3_recINtNtNtBa_3ops5range5RangejENCINvMB8_SB14_20sort_unstable_by_keyjNCNCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf12build_leavess8_0s0_0E0EB2f_"

/-- `sort8_stable<Range<usize>, _>`. -/
def sort8RangeLabel : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared9smallsort12sort8_stableINtNtNtBa_3ops5range5RangejENCINvMB8_SB19_20sort_unstable_by_keyjNCNCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf12build_leavess8_0s0_0E0EB2k_"

/-- `quicksort<(usize, Placement), _>` for `split_stack`'s `order.sort_unstable_by_key(|(_, p)| p.index)`. -/
def quicksortLabel : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort8unstable9quicksort9quicksortTjNtNtCs2L9M1WNSt1a_8verifier11multilinear9PlacementENCINvMB8_SB17_20sort_unstable_by_keyyNCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul7witness11split_stacks_0E0EB2F_"

/-- `heapsort<(usize, Placement), _>`. -/
def heapsortLabel : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort8unstable8heapsort8heapsortTjNtNtCs2L9M1WNSt1a_8verifier11multilinear9PlacementENCINvMB8_SB15_20sort_unstable_by_keyyNCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul7witness11split_stacks_0E0EB2D_"

/-- `heapsort<usize, lt>` in `pcs_x86v3clmul`, below its `quicksort<usize, lt>` (`sort_unstable()` on `usize`s). -/
def heapsortUsizeLabel : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort8unstable8heapsort8heapsortjNvYjNtNtBa_3cmp10PartialOrd2ltECs1Q7I9Pn6ABD_14pcs_x86v3clmul"

/-- `heapsort<(usize, F192), _>` for `transpose_forward_ntt_sparse_ext`'s `nonzeros.sort_unstable_by_key(|&(p, _)| p)`,
below its `quicksort`. -/
def heapsortUsizeELabel : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort8unstable8heapsort8heapsortTjNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192ENCINvMB8_SB15_20sort_unstable_by_keyjNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul11whir_induce32transpose_forward_ntt_sparse_ext0E0EB2Q_"

/-- `median3_rec<(usize, Placement), _>`. -/
def median3Label : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared5pivot11median3_recTjNtNtCs2L9M1WNSt1a_8verifier11multilinear9PlacementENCINvMB8_SB14_20sort_unstable_by_keyyNCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul7witness11split_stacks_0E0EB2C_"

/-- `small_sort_general<(usize, Placement), _>`. -/
def smallSortLabel : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared9smallsort18small_sort_generalTjNtNtCs2L9M1WNSt1a_8verifier11multilinear9PlacementENCINvMB8_SB1f_20sort_unstable_by_keyyNCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul7witness11split_stacks_0E0EB2N_"

/-! ## The shapes -/

/-- **An unstable sort of `n0` to `n1` elements**: `xs` at RDI, its length in RSI, ending a permutation of itself
sorted by `Le`. -/
def UnstableSpec [Host] {α : Type} (l : Label) (rt : Runtime) (S : Nat) (At : DataMem → BitVec 64 → α → Prop)
    (sz n0 n1 : Nat) (Le : α → α → Prop) : Prop :=
  ∀ σ xs, SpecOrStop (Kraken.label! l) (fun m ↦ SortPre rt S σ At sz n0 xs m ∧ xs.length ≤ n1)
    (SortPost rt S σ At sz (List.Pairwise Le) xs)

/-- The ancestor pivot at `a`: none (`a = 0`), or an element at most every element of `xs`. -/
def AncAt {α : Type} (At : DataMem → BitVec 64 → α → Prop) (Le : α → α → Prop) (d : DataMem) (a : BitVec 64)
    (xs : List α) : Prop :=
  a = 0 ∨ ∃ p, At d a p ∧ ∀ x ∈ xs, Le p x

/-- `quicksort`'s entry: `SortPre` from `0` elements; the ancestor pivot at RDX (`AncAt`), when given its `sz` bytes
apart from the slice, off the stack and none of the runtime's; the limit (ECX) at most `L`. -/
def QuicksortPre [Kraken.Labels] {α : Type} (rt : Runtime) (S : Nat) (σ : RtState)
    (At : DataMem → BitVec 64 → α → Prop) (sz : Nat) (Le : α → α → Prop) (L : Nat) (xs : List α)
    (m : MachineData) : Prop :=
  let a := reg m .rdx
  SortPre rt S σ At sz 0 xs m ∧ AncAt At Le m.dmem a xs ∧
    (a ≠ 0 → Regions σ m S [(reg m .rdi, sz * xs.length), (a, sz)]) ∧ (reg m .rcx).toNat % 2 ^ 32 ≤ L

/-- **`quicksort`'s contract**, for limits at most `L`. -/
def QuicksortSpec [Host] {α : Type} (l : Label) (rt : Runtime) (S : Nat) (At : DataMem → BitVec 64 → α → Prop)
    (sz : Nat) (Le : α → α → Prop) (L : Nat) : Prop :=
  ∀ σ xs, SpecOrStop (Kraken.label! l) (QuicksortPre rt S σ At sz Le L xs)
    (SortPost rt S σ At sz (List.Pairwise Le) xs)

/-- `median3_rec`'s entry: RDI, RSI, RDX three runs of `n ≥ 1` (RCX) of the elements `xs` at `v`, which end below
`2^64`, off the stack and none of the runtime's; the direction flag clear. -/
def Median3Pre [Kraken.Labels] {α : Type} (rt : Runtime) (S : Nat) (σ : RtState)
    (At : DataMem → BitVec 64 → α → Prop) (sz : Nat) (xs : List α) (v : BitVec 64) (m : MachineData) : Prop :=
  let n := (reg m .rcx).toNat
  RtPre rt S σ m ∧ ElemsAt At sz m.dmem v xs ∧ 1 ≤ n ∧
    (∀ p ∈ [reg m .rdi, reg m .rsi, reg m .rdx], ∃ i, i + n ≤ xs.length ∧ p = off v (sz * i)) ∧
    v.toNat + sz * xs.length < 2 ^ 64 ∧ Regions σ m S [(v, sz * xs.length)] ∧ m.df = false

/-- `median3_rec`'s return: memory as it was but for the stack, RAX the address of an element of `xs`. -/
def Median3Post [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sz len : Nat) (v : BitVec 64)
    (m m' : MachineData) : Prop :=
  RtPost rt S σ σ (fun _ ↦ False) m m' ∧ (∃ i < len, reg m' .rax = off v (sz * i)) ∧ m'.df = false

/-- **`median3_rec`'s contract.** -/
def Median3Spec [Host] {α : Type} (l : Label) (rt : Runtime) (S : Nat) (At : DataMem → BitVec 64 → α → Prop)
    (sz : Nat) : Prop :=
  ∀ σ xs v, SpecOrStop (Kraken.label! l) (Median3Pre rt S σ At sz xs v) (Median3Post rt S σ sz xs.length v)

/-- `sort8_stable`'s entry: the `8` elements `xs` at RDI; the `8 sz` bytes at RSI it writes the sorted elements to,
the `8 sz` at RDX its scratch; the three apart, off the stack, none of the runtime's; the direction flag clear. -/
def Sort8Pre [Kraken.Labels] {α : Type} (rt : Runtime) (S : Nat) (σ : RtState)
    (At : DataMem → BitVec 64 → α → Prop) (sz : Nat) (xs : List α) (m : MachineData) : Prop :=
  let v := reg m .rdi; let dst := reg m .rsi; let scr := reg m .rdx
  RtPre rt S σ m ∧ xs.length = 8 ∧ ElemsAt At sz m.dmem v xs ∧ Mapped m.dmem dst (8 * sz) ∧
    Mapped m.dmem scr (8 * sz) ∧ Regions σ m S [(dst, 8 * sz), (scr, 8 * sz), (v, 8 * sz)] ∧ m.df = false

/-- `sort8_stable`'s return: memory changes only at RSI and RDX, the `8` elements at RSI a permutation of `xs` sorted
by `Le`. -/
def Sort8Post [Kraken.Labels] {α : Type} (rt : Runtime) (S : Nat) (σ : RtState)
    (At : DataMem → BitVec 64 → α → Prop) (sz : Nat) (Le : α → α → Prop) (xs : List α) (m m' : MachineData) :
    Prop :=
  let dst := reg m .rsi; let scr := reg m .rdx
  ∃ ys : List α, RtPost rt S σ σ (fun p ↦ InRange dst (8 * sz) p ∨ InRange scr (8 * sz) p) m m' ∧
    ElemsAt At sz m'.dmem dst ys ∧ ys.Perm xs ∧ ys.Pairwise Le ∧ m'.df = false

/-- **`sort8_stable`'s contract.** -/
def Sort8Spec [Host] {α : Type} (l : Label) (rt : Runtime) (S : Nat) (At : DataMem → BitVec 64 → α → Prop)
    (sz : Nat) (Le : α → α → Prop) : Prop :=
  ∀ σ xs, SpecOrStop (Kraken.label! l) (Sort8Pre rt S σ At sz xs) (Sort8Post rt S σ At sz Le xs)

end ProverAsm.Contract.Sort

end
