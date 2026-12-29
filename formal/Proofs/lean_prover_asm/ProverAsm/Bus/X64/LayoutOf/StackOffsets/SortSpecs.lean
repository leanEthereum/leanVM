module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Order

/-!
# `driftsort_main`'s callees, by contract

`driftsort_main` (`DriftsortSpec`) sorts through five functions of `core::slice::sort`,
monomorphized for `stack_offsets`' closure. Each has a contract here, on a model of the pieces of
Rust's stable sort:

- `keySort sizes xs`: `xs` sorted by `KeyLe sizes`. `KeyLe` is a total order on indices (its ties
  break by the index), so a stable sort by the closure's key has this one result (`eq_keySort`).
- `List.merge l r (keyLeB sizes)`: the merge of two sorted runs, the left element first when it is
  not above the right one.

The closure reaches `sizes` in three ways: `sort4_stable` gets `sizes`' pointer and length in RDX and
RCX; `bidirectional_merge` a pointer `c` to them (`SizesRefAt`); `median3_rec`, `quicksort` and
`drift::sort` the closure `&mut F` at `e`, which holds `c` (`ClosAt`).

- `sort4_stable(v, dst)`: `dst`'s 4 words become `keySort` of `v`'s 4 (`Sort4Spec`).
- `bidirectional_merge(v, len, dst)`: `v` holds two sorted runs, the first `len / 2` long; `dst`'s
  `len` words become their merge (`MergeSpec`).
- `median3_rec(a, b, c, n)`: three runs of `n ≥ 1` words in `v`; returns the address of a word of
  `v`, memory unchanged (`Median3Spec`).
- `quicksort(v, scratch, limit, ancestor)`: `v` becomes `keySort` of itself; the scratch's `k ≥ len`,
  `k ≥ 48` words are overwritten; the ancestor pivot, when given, is at most every element; `limit`
  at most `L` (`QuicksortSpec`, its stack grows with `L`).
- `drift::sort(v, scratch, eager)`: as `quicksort`, with `k ≥ len - len / 2`; `eager` says the
  eager flag is set (`DriftSortSpec`: in eager mode it calls `quicksort` only on at most `32` words,
  its small sort; `Sorts.lean` orders the two sorts' recursion).

The two quicksort-based sorts call `memcpy` through its GOT slot. Each writes only its outputs and
its stack: the runtime's state is the caller's (`RtPost rt S σ σ`).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Model.Layout

/-! ## Labels -/

/-- `core::slice::sort::stable::drift::sort` for `stack_offsets`' sort. -/
def driftLabel : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6stable5drift4sortjNCINvMNtCsgFX3jaOk65H_5alloc5sliceSj11sort_by_keyTINtNtBa_3cmp7ReversejEjENCNvNtCs2L9M1WNSt1a_8verifier11multilinear13stack_offsets0E0EB2f_"

/-- `core::slice::sort::stable::quicksort::quicksort` for `stack_offsets`' sort. -/
def quicksortLabel : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6stable9quicksort9quicksortjNCINvMNtCsgFX3jaOk65H_5alloc5sliceSj11sort_by_keyTINtNtBa_3cmp7ReversejEjENCNvNtCs2L9M1WNSt1a_8verifier11multilinear13stack_offsets0E0EB2o_"

/-- `core::slice::sort::shared::smallsort::sort4_stable` for `stack_offsets`' sort. -/
def sort4Label : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared9smallsort12sort4_stablejNCINvMNtCsgFX3jaOk65H_5alloc5sliceSj11sort_by_keyTINtNtBa_3cmp7ReversejEjENCNvNtCs2L9M1WNSt1a_8verifier11multilinear13stack_offsets0E0EB2s_"

/-- `core::slice::sort::shared::smallsort::bidirectional_merge` for `stack_offsets`' sort. -/
def mergeLabel : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared9smallsort19bidirectional_mergejNCINvMNtCsgFX3jaOk65H_5alloc5sliceSj11sort_by_keyTINtNtBa_3cmp7ReversejEjENCNvNtCs2L9M1WNSt1a_8verifier11multilinear13stack_offsets0E0EB2z_"

/-- `core::slice::sort::shared::pivot::median3_rec` for `stack_offsets`' sort. -/
def median3Label : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared5pivot11median3_recjNCINvMNtCsgFX3jaOk65H_5alloc5sliceSj11sort_by_keyTINtNtBa_3cmp7ReversejEjENCNvNtCs2L9M1WNSt1a_8verifier11multilinear13stack_offsets0E0EB2n_"


/-! ## The model -/

/-- `KeyLe sizes`, decided: a merge takes the left element when it is not above the right one. -/
def keyLeB (sizes : List Nat) (i j : Nat) : Bool := decide (KeyLe sizes i j)

/-- `xs` sorted by `KeyLe sizes`. -/
def keySort (sizes xs : List Nat) : List Nat := xs.mergeSort (keyLeB sizes)

theorem keyLeB_trans (sizes : List Nat) {a b c : Nat} (h1 : keyLeB sizes a b = true)
    (h2 : keyLeB sizes b c = true) : keyLeB sizes a c = true := by
  simp only [keyLeB, decide_eq_true_eq] at *; exact keyLe_trans sizes h1 h2

theorem keyLeB_total (sizes : List Nat) (a b : Nat) : (keyLeB sizes a b || keyLeB sizes b a) = true := by
  simpa only [keyLeB, Bool.or_eq_true, decide_eq_true_eq] using keyLe_total sizes a b

theorem keySort_perm (sizes xs : List Nat) : (keySort sizes xs).Perm xs := List.mergeSort_perm _ _

theorem keySort_sorted (sizes xs : List Nat) : (keySort sizes xs).Pairwise (KeyLe sizes) := by
  have := List.pairwise_mergeSort (fun a b c ↦ keyLeB_trans sizes (a := a) (b := b) (c := c))
    (keyLeB_total sizes) xs
  exact this.imp fun h ↦ of_decide_eq_true h

/-- **The one sorted order**: a permutation of `xs` sorted by `KeyLe sizes` is `keySort sizes xs`. -/
theorem eq_keySort (sizes : List Nat) {xs ys : List Nat} (hp : ys.Perm xs)
    (hs : ys.Pairwise (KeyLe sizes)) : ys = keySort sizes xs :=
  eq_of_perm_of_keySorted sizes (hp.trans (keySort_perm sizes xs).symm) hs (keySort_sorted sizes xs)

/-- **The merge of two sorted runs is their sort.** -/
theorem merge_eq_keySort (sizes : List Nat) {l r : List Nat} (hl : l.Pairwise (KeyLe sizes))
    (hr : r.Pairwise (KeyLe sizes)) : List.merge l r (keyLeB sizes) = keySort sizes (l ++ r) := by
  have hl' : l.Pairwise (fun a b ↦ keyLeB sizes a b = true) := hl.imp fun h ↦ decide_eq_true h
  have hr' : r.Pairwise (fun a b ↦ keyLeB sizes a b = true) := hr.imp fun h ↦ decide_eq_true h
  refine eq_keySort sizes (List.merge_perm_append ..) ?_
  have := List.pairwise_merge (fun a b c ↦ keyLeB_trans sizes (a := a) (b := b) (c := c))
    (keyLeB_total sizes) l r hl' hr'
  exact this.imp fun h ↦ of_decide_eq_true h

/-! ## The closure -/

/-- The closure `&mut F` at `e`: the address `c` of the captured `sizes` (`SizesRefAt`). -/
def ClosAt (d : DataMem) (e c sp : BitVec 64) (sizes : List Nat) : Prop :=
  UsizeAt d e c.toNat ∧ SizesRefAt d c sp sizes

/-- The ancestor pivot at `a`: none (`a = 0`), or a word at most every element of `xs`. -/
def AncAt (d : DataMem) (a : BitVec 64) (sizes xs : List Nat) : Prop :=
  a = 0 ∨ ∃ p, UsizeAt d a p ∧ p < sizes.length ∧ ∀ x ∈ xs, KeyLe sizes p x

/-- The ancestor pivot's region: none, or its word. -/
def ancRegion (a : BitVec 64) : List (BitVec 64 × Nat) := if a = 0 then [] else [(a, 8)]

/-- An in-place sort's return: memory changes only in `G` (`RtPost`, the runtime as it was), the
`xs.length` words at `v` hold `keySort sizes xs`, the direction flag clear. -/
def SortedPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sizes xs : List Nat) (v : BitVec 64)
    (G : BitVec 64 → Prop) (m m' : MachineData) : Prop :=
  RtPost rt S σ σ G m m' ∧ UsizesAt m'.dmem v (keySort sizes xs) ∧ m'.df = false

/-! ## `sort4_stable` -/

/-- `sort4_stable`'s entry: the four words `xs` at RDI, the 32 bytes at RSI it writes, `sizes` at RDX,
its length in RCX, each word an index of `sizes`; the three apart, off the stack, none the runtime's;
the direction flag clear. -/
def Sort4Pre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sizes xs : List Nat) (m : MachineData) : Prop :=
  let v := reg m .rdi; let dst := reg m .rsi; let sp := reg m .rdx
  RtPre rt S σ m ∧ xs.length = 4 ∧ UsizesAt m.dmem v xs ∧ Mapped m.dmem dst 32 ∧
    UsizesAt m.dmem sp sizes ∧ (reg m .rcx).toNat = sizes.length ∧ (∀ x ∈ xs, x < sizes.length) ∧
    Regions σ m S [(dst, 32), (v, 32), (sp, 8 * sizes.length)] ∧ m.df = false

/-- `sort4_stable`'s return: memory changes only in the 32 bytes at RSI, which hold `keySort sizes
xs`. -/
def Sort4Post [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sizes xs : List Nat) (m m' : MachineData) :
    Prop :=
  SortedPost rt S σ sizes xs (reg m .rsi) (InRange (reg m .rsi) 32) m m'

/-- **`sort4_stable`'s contract.** -/
def Sort4Spec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ sizes xs, SpecOrStop (Kraken.label! sort4Label) (Sort4Pre rt S σ sizes xs)
    (Sort4Post rt S σ sizes xs)

/-! ## `bidirectional_merge` -/

/-- `bidirectional_merge`'s entry: the runs `l` and `r` at RDI, each sorted by `KeyLe sizes`, `l` the
first `len / 2` of the `len ≥ 2` words, `len` in RSI, no word repeated; the `8 len` bytes at RDX it
writes; the captured `sizes` at `c` in RCX, at `sp`; the four apart, off the stack, none the
runtime's; the direction flag clear. -/
def MergePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sizes l r : List Nat) (sp : BitVec 64)
    (m : MachineData) : Prop :=
  let v := reg m .rdi; let dst := reg m .rdx; let c := reg m .rcx; let n := (l ++ r).length
  RtPre rt S σ m ∧ UsizesAt m.dmem v (l ++ r) ∧ (reg m .rsi).toNat = n ∧ l.length = n / 2 ∧
    2 ≤ n ∧ l.Pairwise (KeyLe sizes) ∧ r.Pairwise (KeyLe sizes) ∧ (l ++ r).Nodup ∧
    (∀ x ∈ l ++ r, x < sizes.length) ∧
    Mapped m.dmem dst (8 * n) ∧ SizesRefAt m.dmem c sp sizes ∧
    Regions σ m S [(dst, 8 * n), (v, 8 * n), (sp, 8 * sizes.length), (c, 16)] ∧ m.df = false

/-- `bidirectional_merge`'s return: memory changes only in the `8 len` bytes at RDX, which hold the
merge of `l` and `r`. -/
def MergePost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sizes l r : List Nat) (m m' : MachineData) :
    Prop :=
  let dst := reg m .rdx
  RtPost rt S σ σ (InRange dst (8 * (l ++ r).length)) m m' ∧
    UsizesAt m'.dmem dst (List.merge l r (keyLeB sizes)) ∧ m'.df = false

/-- **`bidirectional_merge`'s contract.** -/
def MergeSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ sizes l r sp, SpecOrStop (Kraken.label! mergeLabel) (MergePre rt S σ sizes l r sp)
    (MergePost rt S σ sizes l r)

/-! ## `median3_rec` -/

/-- `median3_rec`'s entry: RDI, RSI, RDX three runs of the `n ≥ 1` (RCX) words of `xs` at `v`, each
word an index of `sizes`; the closure at `e` in R8; `xs`, `sizes`, the closure and the captured
`sizes` apart, off the stack, none the runtime's; the direction flag clear. -/
def Median3Pre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sizes xs : List Nat) (v c sp : BitVec 64)
    (m : MachineData) : Prop :=
  let n := (reg m .rcx).toNat; let e := reg m .r8
  RtPre rt S σ m ∧ UsizesAt m.dmem v xs ∧ (∀ x ∈ xs, x < sizes.length) ∧ 1 ≤ n ∧
    (∀ p ∈ [reg m .rdi, reg m .rsi, reg m .rdx], ∃ i, i + n ≤ xs.length ∧ p = off v (8 * i)) ∧
    ClosAt m.dmem e c sp sizes ∧ UsizesAt m.dmem sp sizes ∧
    Regions σ m S [(v, 8 * xs.length), (sp, 8 * sizes.length), (e, 8), (c, 16)] ∧ m.df = false

/-- `median3_rec`'s return: memory as it was but for the stack, RAX the address of a word of `xs`. -/
def Median3Post [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (xs : List Nat) (v : BitVec 64)
    (m m' : MachineData) : Prop :=
  RtPost rt S σ σ (fun _ ↦ False) m m' ∧ (∃ i < xs.length, reg m' .rax = off v (8 * i)) ∧
    m'.df = false

/-- **`median3_rec`'s contract.** -/
def Median3Spec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ sizes xs v c sp, SpecOrStop (Kraken.label! median3Label) (Median3Pre rt S σ sizes xs v c sp)
    (Median3Post rt S σ xs v)

/-! ## `quicksort` -/

/-- `quicksort`'s entry: the `len` (RSI) words `xs` at RDI, each an index of `sizes`, none repeated;
the scratch's `k` (RCX) words at RDX, `k ≥ len` and `k ≥ 48`; the limit (ECX) at most `L`; the
ancestor pivot at R9 (`AncAt`); the closure's address `e` in the stack argument; the slices, the
closure, the captured `sizes`, the stack argument and the ancestor pivot apart, off the stack, none
the runtime's; the direction flag clear; `v`'s end below `2^64`, as the partition's end pointer
`v + 8 len` (directive 222) must not wrap. The GOT slot of `memcpy` is the runtime's (`RtPre`'s
`GotSlots`). -/
def QuicksortPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (L : Nat)
    (sizes xs : List Nat) (e c sp : BitVec 64) (m : MachineData) : Prop :=
  let v := reg m .rdi; let scr := reg m .rdx; let k := (reg m .rcx).toNat; let a := reg m .r9
  let rs := [(v, 8 * xs.length), (scr, 8 * k), (sp, 8 * sizes.length), (e, 8), (c, 16),
    (rspOf m + 8#64, 8)] ++ ancRegion a
  RtPre rt S σ m ∧ UsizesAt m.dmem v xs ∧ (reg m .rsi).toNat = xs.length ∧
    (∀ x ∈ xs, x < sizes.length) ∧ xs.Nodup ∧ Mapped m.dmem scr (8 * k) ∧ xs.length ≤ k ∧ 48 ≤ k ∧
    (reg m .r8).toNat % 2 ^ 32 ≤ L ∧ UsizeAt m.dmem (rspOf m + 8#64) e.toNat ∧
    ClosAt m.dmem e c sp sizes ∧ AncAt m.dmem a sizes xs ∧ Regions σ m S rs ∧ m.df = false ∧
    v.toNat + 8 * xs.length < 2 ^ 64

/-- `quicksort`'s return: memory changes only in `xs` and the scratch, `xs` sorted in place. -/
def QuicksortPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sizes xs : List Nat) (m m' : MachineData) :
    Prop :=
  let v := reg m .rdi
  SortedPost rt S σ sizes xs v
    (fun p ↦ InRange v (8 * xs.length) p ∨ InRange (reg m .rdx) (8 * (reg m .rcx).toNat) p) m m'

/-- **`quicksort`'s contract**, for limits at most `L`. -/
def QuicksortSpec [Host] (rt : Runtime) (S L : Nat) : Prop :=
  ∀ σ sizes xs e c sp, SpecOrStop (Kraken.label! quicksortLabel)
    (QuicksortPre rt S σ L sizes xs e c sp) (QuicksortPost rt S σ sizes xs)

/-! ## `drift::sort` -/

/-- `drift::sort`'s entry: as `quicksort`'s, with `k ≥ len - len / 2`, no limit and no ancestor, the
closure at `e` in R9; when `eager`, the eager flag (R8's low byte) set; `v`'s end below `2^64`, for
`quicksort`'s partition. -/
def DriftSortPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (eager : Bool)
    (sizes xs : List Nat) (c sp : BitVec 64) (m : MachineData) : Prop :=
  let v := reg m .rdi; let scr := reg m .rdx; let k := (reg m .rcx).toNat; let e := reg m .r9
  let rs := [(v, 8 * xs.length), (scr, 8 * k), (sp, 8 * sizes.length), (e, 8), (c, 16)]
  RtPre rt S σ m ∧ UsizesAt m.dmem v xs ∧ (reg m .rsi).toNat = xs.length ∧
    (∀ x ∈ xs, x < sizes.length) ∧ xs.Nodup ∧ Mapped m.dmem scr (8 * k) ∧
    xs.length - xs.length / 2 ≤ k ∧ 48 ≤ k ∧ (eager → (reg m .r8).toNat % 256 ≠ 0) ∧
    ClosAt m.dmem e c sp sizes ∧
    Regions σ m S rs ∧ m.df = false ∧ v.toNat + 8 * xs.length < 2 ^ 64

/-- `drift::sort`'s return: memory changes only in `xs` and the scratch, `xs` sorted in place. -/
def DriftSortPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sizes xs : List Nat) (m m' : MachineData) :
    Prop :=
  let v := reg m .rdi
  SortedPost rt S σ sizes xs v
    (fun p ↦ InRange v (8 * xs.length) p ∨ InRange (reg m .rdx) (8 * (reg m .rcx).toNat) p) m m'

/-- **`drift::sort`'s contract**; with `eager`, for the eager mode only. -/
def DriftSortSpec [Host] (rt : Runtime) (S : Nat) (eager : Bool) : Prop :=
  ∀ σ sizes xs c sp, SpecOrStop (Kraken.label! driftLabel) (DriftSortPre rt S σ eager sizes xs c sp)
    (DriftSortPost rt S σ sizes xs)

/-! ## The contracts with the stop as a parameter -/

/-- `Sort4Spec`, a run ending at its return or at `Stp`. -/
def Sort4S [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ sizes xs, Sort.SpecS Stp (Kraken.label! sort4Label) (Sort4Pre rt S σ sizes xs)
    (Sort4Post rt S σ sizes xs)

/-- `MergeSpec`, a run ending at its return or at `Stp`. -/
def MergeS [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ sizes l r sp, Sort.SpecS Stp (Kraken.label! mergeLabel) (MergePre rt S σ sizes l r sp)
    (MergePost rt S σ sizes l r)

/-- `Median3Spec`, a run ending at its return or at `Stp`. -/
def Median3S [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ sizes xs v c sp, Sort.SpecS Stp (Kraken.label! median3Label) (Median3Pre rt S σ sizes xs v c sp)
    (Median3Post rt S σ xs v)

/-- `QuicksortSpec`, a run ending at its return or at `Stp`. -/
def QuicksortS [Host] (Stp : MachineState → Prop) (rt : Runtime) (S L : Nat) : Prop :=
  ∀ σ sizes xs e c sp, Sort.SpecS Stp (Kraken.label! quicksortLabel)
    (QuicksortPre rt S σ L sizes xs e c sp) (QuicksortPost rt S σ sizes xs)

/-- `DriftSortPre` with `v` not empty: the code divides by its length first (`merge_tree_scale_factor`); its
callers sort at least one word. -/
def DriftSortPreP [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (eager : Bool)
    (sizes xs : List Nat) (c sp : BitVec 64) (m : MachineData) : Prop :=
  let v := reg m .rdi; let scr := reg m .rdx; let k := (reg m .rcx).toNat; let e := reg m .r9
  let rs := [(v, 8 * xs.length), (scr, 8 * k), (sp, 8 * sizes.length), (e, 8), (c, 16)]
  RtPre rt S σ m ∧ UsizesAt m.dmem v xs ∧ (reg m .rsi).toNat = xs.length ∧
    (∀ x ∈ xs, x < sizes.length) ∧ xs.Nodup ∧ Mapped m.dmem scr (8 * k) ∧
    xs.length - xs.length / 2 ≤ k ∧ 48 ≤ k ∧ (eager → (reg m .r8).toNat % 256 ≠ 0) ∧
    ClosAt m.dmem e c sp sizes ∧
    Regions σ m S rs ∧ m.df = false ∧ v.toNat + 8 * xs.length < 2 ^ 64 ∧ 0 < xs.length

theorem DriftSortPreP.pre [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {sizes xs : List Nat}
    {c sp : BitVec 64} {m : MachineData} (h : DriftSortPreP rt S σ eager sizes xs c sp m) :
    DriftSortPre rt S σ eager sizes xs c sp m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-- `DriftSortSpec` for `v` not empty, a run ending at its return or at `Stp`. -/
def DriftSortS [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (eager : Bool) : Prop :=
  ∀ σ sizes xs c sp, Sort.SpecS Stp (Kraken.label! driftLabel) (DriftSortPreP rt S σ eager sizes xs c sp)
    (DriftSortPost rt S σ sizes xs)

theorem DriftSortSpec.toS [Host] {rt : Runtime} {S : Nat} {eager : Bool} (h : DriftSortSpec rt S eager) :
    DriftSortS AtStop rt S eager := fun σ sizes xs c sp m hpre => h σ sizes xs c sp m hpre.pre

end ProverAsm.Bus.X64.LayoutOf.StackOffsets

end
