module

public import ProverAsm.Model.Layout.Stack
public import Bridge.ProverAsm.Statement.Whir.Layout

/-!
# `verifier::multilinear::stack_offsets` and its sort, by contract

`stack_offsets(sizes) -> (Vec<u64>, usize)` (`crates/verifier/src/multilinear.rs`), which `layout_of`
calls on the stacked blocks' log-sizes, as the pinned `x86v3clmul` tier compiles it: RDI the
result's 32 bytes (the `Vec`'s capacity, pointer and length at `0`, `8`, `16`, the log-size at `24`),
RSI and RDX the slice `sizes`. It fills a `malloc`'d buffer with `0..n`, sorts it with
`order.sort_by_key(|&i| (Reverse(sizes[i]), i))`, places each block after the ones before it in a
`calloc`'d `Vec`, `free`s the buffer and takes the total's `log2_ceil` with `bsr`.

The sort is `slice::sort_by_key`'s, two functions of `core::slice::sort` monomorphized for the closure:
`insertion_sort_shift_left` below `21` elements and `driftsort_main` from `21` on. Their contracts
(`InsertionSpec`, `DriftsortSpec`) are the sort's: the slice ends a permutation of itself, sorted by
the closure's key (`KeyLe`, the order `stackOffsetsRs`'s `mergeSort` takes). The two receive the
closure differently: `insertion_sort_shift_left` a pointer to the captured slice `sizes` (its pointer
and length, `SizesRefAt`), `driftsort_main` a pointer to that pointer.

`StackOffsetsSpec` is `stack_offsets`'s contract, on the model `stackOffsetsRs`. The sizes are below
`64` and their powers of two sum below `2^64`: the code computes `1 << size` and the running total in
64 bits, and reads a size's low byte for the shift.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Model.Layout

/-! ## Labels -/

/-- `verifier::multilinear::stack_offsets`. -/
def stackOffsetsLabel : Label := "_RNvNtCs2L9M1WNSt1a_8verifier11multilinear13stack_offsets"

/-- `core::slice::sort::shared::smallsort::insertion_sort_shift_left` for `stack_offsets`' sort. -/
def insertionLabel : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared9smallsort25insertion_sort_shift_leftjNCINvMNtCsgFX3jaOk65H_5alloc5sliceSj11sort_by_keyTINtNtBa_3cmp7ReversejEjENCNvNtCs2L9M1WNSt1a_8verifier11multilinear13stack_offsets0E0EB2F_"

/-- `core::slice::sort::stable::driftsort_main` for `stack_offsets`' sort. -/
def driftsortLabel : Label :=
  "_RINvNtNtNtCskADBYZwJmSU_4core5slice4sort6stable14driftsort_mainjNCINvMNtCsgFX3jaOk65H_5alloc5sliceSj11sort_by_keyTINtNtB8_3cmp7ReversejEjENCNvNtCs2L9M1WNSt1a_8verifier11multilinear13stack_offsets0E0INtNtB18_3vec3VecjEEB2i_"

/-- The C functions `stack_offsets` and its sort call through their GOT slots. -/
def stackOffsetsGot : List Label := ["malloc", "calloc", "free", "memcpy"]

/-- The C functions `driftsort_main` calls through their GOT slots: `malloc` and `free` for its buffer
(above `512` elements), `memcpy` in its callees `quicksort` and `drift::sort`. -/
def driftsortGot : List Label := ["malloc", "free", "memcpy"]

/-- The GOT slots of `syms` hold their functions' addresses, apart from the stack and the areas, none
of them the runtime's. -/
def GotOwn [Kraken.Labels] (σ : RtState) (S : Nat) (areas : List (BitVec 64 × Nat))
    (syms : List Label) (m : MachineData) : Prop :=
  GotAt m S areas syms ∧ ∀ l ∈ syms, ∀ i < 8, ¬ σ.own (off (gotAddr l) i)

/-! ## The sort -/

/-- The sort's order: index `i` before `j` when its block is larger, or as large and `i ≤ j`; the key
`(Reverse(sizes[i]), i)`. -/
def KeyLe (sizes : List Nat) (i j : Nat) : Prop :=
  sizes.getD j 0 < sizes.getD i 0 ∨ sizes.getD i 0 = sizes.getD j 0 ∧ i ≤ j

/-- The captured slice `sizes` at `e`: its pointer and its length. -/
def SizesRefAt (d : DataMem) (e sp : BitVec 64) (sizes : List Nat) : Prop :=
  UsizeAt d e sp.toNat ∧ UsizeAt d (off e 8) sizes.length ∧ UsizesAt d sp sizes

/-- The sort's entry state, with the runtime at `σ` and `S` bytes of stack: the slice of `xs` at RDI,
its length in RSI, each an index of `sizes`; the slice `sizes` at `sp`, read through the closure at
`e` (`Env d e` says how); the slice, `sizes` and the closure's `ne` bytes apart, off the stack, none
the runtime's; the GOT slots of `got`; the direction flag clear. -/
def SortPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (Env : DataMem → BitVec 64 → Prop)
    (ne : Nat) (got : List Label) (sizes xs : List Nat) (sp : BitVec 64) (m : MachineData) : Prop :=
  let v := reg m .rdi; let e := reg m .rdx
  RtPre rt S σ m ∧ UsizesAt m.dmem v xs ∧ (reg m .rsi).toNat = xs.length ∧
    (∀ x ∈ xs, x < sizes.length) ∧ Env m.dmem e ∧ UsizesAt m.dmem sp sizes ∧
    Regions σ m S [(v, 8 * xs.length), (sp, 8 * sizes.length), (e, ne)] ∧
    GotOwn σ S [(v, 8 * xs.length), (sp, 8 * sizes.length), (e, ne)] got m ∧ m.df = false

/-- The sort's return: memory changes only in the slice (`RtPost`), which the runtime does not take
and which holds a permutation of `xs` sorted by `KeyLe sizes`; the live blocks as they were; the
direction flag clear. -/
def SortPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sizes xs : List Nat) (m m' : MachineData) :
    Prop :=
  let v := reg m .rdi
  ∃ (σ' : RtState) (ys : List Nat), RtPost rt S σ σ' (InRange v (8 * xs.length)) m m' ∧
    (∀ x, InRange v (8 * xs.length) x → ¬ σ'.own x) ∧ σ'.live = σ.live ∧ UsizesAt m'.dmem v ys ∧ ys.Perm xs ∧ ys.Pairwise (KeyLe sizes) ∧
    m'.df = false

/-- **`insertion_sort_shift_left`'s contract**, for the offset `1` `sort_by_key` gives it: the closure
at RDX is the captured `sizes` (16 bytes); the slice has at least two elements (the compiled loop
reads the second before its first test). -/
def InsertionSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ sizes xs sp, SpecOrStop (Kraken.label! insertionLabel)
    (fun m ↦ SortPre rt S σ (fun d e ↦ SizesRefAt d e sp sizes) 16 [] sizes xs sp m ∧ 2 ≤ xs.length)
    (SortPost rt S σ sizes xs)

/-- **`driftsort_main`'s contract**: the closure at RDX is a pointer to the captured `sizes` at `c`
(8 bytes; `c`'s 16 bytes apart from the rest, off the stack, none the runtime's); no word of the slice
repeated (`stack_offsets` sorts `0..n`). -/
def DriftsortSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ sizes xs sp (c : BitVec 64), SpecOrStop (Kraken.label! driftsortLabel)
    (fun m ↦ SortPre rt S σ (fun d e ↦ UsizeAt d e c.toNat ∧ SizesRefAt d c sp sizes) 8 driftsortGot
      sizes xs sp m ∧ Regions σ m S [(c, 16), (reg m .rdi, 8 * xs.length), (sp, 8 * sizes.length),
        (reg m .rdx, 8)] ∧ xs.Nodup)
    (SortPost rt S σ sizes xs)

/-! ## `stack_offsets` -/

/-- A label's address. -/
def labelAddr [Kraken.Labels] (l : Label) : BitVec 64 := (Kraken.Labels.label! l).toBitVec

/-- `stack_offsets`' constant pools, read-only data: the lanes `0, 1, 2, 3` its vector fill starts
from and the steps `4`, `8`, `12`, `16`. -/
def poolWords : List (Label × List Nat) :=
  [(".LCPI1167_0", [0, 1, 2, 3]), (".LCPI1167_1", [4]), (".LCPI1167_2", [8]), (".LCPI1167_3", [12]),
    (".LCPI1167_4", [16])]

/-- The constant pools hold their words at their labels, off the stack, apart from each other, from
the areas and from the GOT slots of `stackOffsetsGot`, none of them the runtime's; the first is
aligned to `32` (it is read by an aligned load). -/
def PoolsAt [Kraken.Labels] (σ : RtState) (S : Nat) (areas : List (BitVec 64 × Nat)) (m : MachineData) :
    Prop :=
  (∀ p ∈ poolWords, UsizesAt m.dmem (labelAddr p.1) p.2 ∧ OffStack m S (labelAddr p.1) (8 * p.2.length) ∧
    (∀ a ∈ areas, Apart (labelAddr p.1) (8 * p.2.length) a.1 a.2) ∧
    (∀ l ∈ stackOffsetsGot, Apart (labelAddr p.1) (8 * p.2.length) (gotAddr l) 8) ∧
    ∀ i < 8 * p.2.length, ¬ σ.own (off (labelAddr p.1) i)) ∧
  poolWords.Pairwise (fun p q ↦ Apart (labelAddr p.1) (8 * p.2.length) (labelAddr q.1) (8 * q.2.length)) ∧
  (labelAddr ".LCPI1167_0").toNat % 32 = 0

/-- `stack_offsets`' entry state, with the runtime at `σ` and `S` bytes of stack: the result's 32
bytes at RDI; the slice `sizes` at RSI, its length in RDX; each size below `64`, their powers of two
summing below `2^64`, their bytes below `2^63` (a slice's, at most `isize::MAX`); the two apart, off the stack, none the runtime's; the GOT slots of `malloc`,
`calloc`, `free`; the constant pools; the direction flag clear. -/
def StackOffsetsPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sizes : List Nat)
    (m : MachineData) : Prop :=
  let a := reg m .rdi; let sp := reg m .rsi
  RtPre rt S σ m ∧ Mapped m.dmem a 32 ∧ UsizesAt m.dmem sp sizes ∧
    (reg m .rdx).toNat = sizes.length ∧ (∀ s ∈ sizes, s < 64) ∧
    (sizes.map (2 ^ ·)).sum < 2 ^ 64 ∧ 8 * sizes.length < 2 ^ 63 ∧ Regions σ m S [(a, 32), (sp, 8 * sizes.length)] ∧
    GotOwn σ S [(a, 32), (sp, 8 * sizes.length)] stackOffsetsGot m ∧
    PoolsAt σ S [(a, 32), (sp, 8 * sizes.length)] m ∧ m.df = false

/-- `stack_offsets`' return: memory changes only in the result (`RtPost`); the result holds the
model's offsets in a `Vec<u64>` of capacity `n`, its buffer `p` a block of `8 n` bytes handed out
during the call and the one new live block (none for no sizes), then the model's log-size; the
direction flag clear. -/
def StackOffsetsPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sizes : List Nat) (m m' : MachineData) :
    Prop :=
  let a := reg m .rdi; let n := sizes.length
  ∃ (σ' : RtState) (p : BitVec 64), RtPost rt S σ σ' (InRange a 32) m m' ∧
    VecUsizesAt m'.dmem a p (stackOffsetsRs sizes).1 ∧ UsizeAt m'.dmem a n ∧
    UsizeAt m'.dmem (off a 24) (stackOffsetsRs sizes).2 ∧
    (n = 0 ∧ σ'.live = σ.live ∨
      0 < n ∧ Handed S σ σ' (fun _ ↦ False) m m' p (8 * n) ∧ σ'.live = (p, 8 * n) :: σ.live) ∧
    m'.df = false

/-- **`stack_offsets`' contract.** -/
def StackOffsetsSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ sizes, SpecOrStop (Kraken.label! stackOffsetsLabel) (StackOffsetsPre rt S σ sizes)
    (StackOffsetsPost rt S σ sizes)

end ProverAsm.Bus.X64.LayoutOf.StackOffsets

end
