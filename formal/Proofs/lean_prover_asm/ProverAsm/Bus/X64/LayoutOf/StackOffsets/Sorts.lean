module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.SortSpecs
import ProverAsm.Runtime.Mono

/-!
# The induction over `quicksort` and `drift::sort`

`quicksort` and `drift::sort` call each other. The calls, as the code makes them:

- `quicksort(v, limit)` sorts at most `32` words by its small sort (`sort4_stable`,
  `bidirectional_merge`), calling no sort. Above `32` words it calls `drift::sort` in eager mode on
  `v` when `limit` is `0`; otherwise it calls `median3_rec`, and itself with `limit - 1` on the
  right partition. Its loop continues on the left one (or past the pivots) with `limit - 1` too.
- `drift::sort` in eager mode calls `quicksort` with limit `0` on at most `32` words: its small sort.
  Its eager runs are sorted, so its calls on an unsorted run are not made.
- `drift::sort` in lazy mode (from `driftsort_main`) calls `quicksort` with the limit
  `2 ilog2 (len | 1) ≤ 126`.

So the recursion is well founded on the limit, with `quicksort` on at most `32` words and eager
`drift::sort` below every limit:

1. `QuicksortLeS Stp rt S 0 32`, the small sort, from no sort's contract;
2. `DriftSortS Stp rt S true`, from 1;
3. `QuicksortLeS Stp rt S L _` for every `L`, by induction on `L`: the limit `0` from 2, the limit
   `L + 1` from `L` and 2;
4. `DriftSortS Stp rt S false`, from 3 at `126`.

The code proofs give one step each (`SortStepsS`): `qs` is `quicksort`'s code, for limits at most `L`
and slices of at most `N` words, given the contracts its calls need; `eager` and `lazy` are
`drift::sort`'s. `sorts_spec` chains them, given `memcpy`'s contract (the partitions copy their
parts back with it, the merges their shorter run). The stacks: `quicksort`'s frame is `128` bytes
with the return address, `drift::sort`'s `816`; `median3_rec` needs `1408`, `memcpy` `1280`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

variable {Stp : MachineState → Prop}

/-- **`quicksort`'s contract for slices of at most `N` words**, limits at most `L`. -/
def QuicksortLeS [Host] (Stp : MachineState → Prop) (rt : Runtime) (S L N : Nat) : Prop :=
  ∀ σ sizes xs e c sp, Sort.SpecS Stp (Kraken.label! quicksortLabel)
    (fun m ↦ QuicksortPre rt S σ L sizes xs e c sp m ∧ xs.length ≤ N) (QuicksortPost rt S σ sizes xs)

/-- The steps the code proofs give, each with `S` bytes of stack:
- `qs`: `quicksort` for limits at most `L` and slices of at most `N` words, given `quicksort` for
  limits at most `L - 1` with `Sr` bytes (when it partitions: `L` positive, `N` above `32`), eager
  `drift::sort` with `Sd` bytes and `memcpy` with `S - 128` (when `N` is above `32`);
- `eager`: eager `drift::sort`, given `quicksort`'s small sort with `Sq` bytes and `memcpy` with
  `S - 816`;
- `lazy`: lazy `drift::sort`, given `quicksort` for limits at most `126` with `Sq` bytes and `memcpy`
  with `S - 816`. -/
structure SortStepsS [Host] (Stp : MachineState → Prop) (rt : Runtime) : Prop where
  qs : ∀ {S L N : Nat} (Sr Sd : Nat), 200 ≤ S →
    (0 < L → 32 < N → 1536 ≤ S ∧ Sr + 128 ≤ S ∧ QuicksortLeS Stp rt Sr (L - 1) N) →
    (32 < N → Sd + 128 ≤ S ∧ DriftSortS Stp rt Sd true ∧ MemcpySpec (S - 128)) →
    QuicksortLeS Stp rt S L N
  eager : ∀ {S : Nat} (Sq : Nat), Sq + 816 ≤ S → QuicksortLeS Stp rt Sq 0 32 → MemcpySpec (S - 816) →
    DriftSortS Stp rt S true
  lazy : ∀ {S : Nat} (Sq : Nat), Sq + 816 ≤ S → QuicksortS Stp rt Sq 126 → MemcpySpec (S - 816) →
    DriftSortS Stp rt S false

section
variable [Host] {rt : Runtime}

/-- A slice's length is below `2^64`: it is RSI's. -/
theorem quicksortSpec_of_le {S L : Nat} (h : QuicksortLeS Stp rt S L (2 ^ 64)) :
    QuicksortS Stp rt S L := fun σ sizes xs e c sp m hpre =>
  h σ sizes xs e c sp m ⟨hpre, by rw [← hpre.2.2.1]; exact (reg m .rsi).isLt.le⟩

/-- **The small sort**: `quicksort` on at most `32` words, with `200` bytes of stack. -/
theorem SortStepsS.small (h : SortStepsS Stp rt) {S : Nat} (hS : 200 ≤ S) : QuicksortLeS Stp rt S 0 32 :=
  h.qs 0 0 hS (fun h _ => absurd h (by omega)) (fun h => absurd h (by omega))

/-! `memcpy`'s contract is taken at any budget `Sc` of at least `1280` bytes: the runtime gives it only at its own
budget. -/

/-- **Eager `drift::sort`**, with `Sc + 816` bytes of stack, given `memcpy` with `Sc`. -/
theorem SortStepsS.eagerSpec (h : SortStepsS Stp rt) {Sc : Nat} (hcpy : MemcpySpec Sc) (hSc : 1280 ≤ Sc) {S : Nat}
    (hS : Sc + 816 ≤ S) : DriftSortS Stp rt S true :=
  h.eager 200 (by omega) (h.small le_rfl) (hcpy.up (by omega))

/-- **`quicksort` for limits at most `L`**, with `Sc + 944 + 128 L` bytes of stack, given `memcpy` with
`Sc`: induction on `L`. -/
theorem SortStepsS.quick (h : SortStepsS Stp rt) {Sc : Nat} (hcpy : MemcpySpec Sc) (hSc : 1280 ≤ Sc) :
    ∀ L S, Sc + 944 + 128 * L ≤ S → QuicksortLeS Stp rt S L (2 ^ 64)
  | 0, _, hS => h.qs 0 (Sc + 816) (by omega) (fun h _ => absurd h (by omega))
      fun _ => ⟨by omega, h.eagerSpec hcpy hSc le_rfl, hcpy.up (by omega)⟩
  | L + 1, S, hS => h.qs (S - 128) (Sc + 816) (by omega)
      (fun _ _ => ⟨by omega, by omega, h.quick hcpy hSc L (S - 128) (by omega)⟩)
      fun _ => ⟨by omega, h.eagerSpec hcpy hSc le_rfl, hcpy.up (by omega)⟩

/-- **The sorts' contracts**, given `memcpy`'s with `Sc ≥ 1280` bytes of stack: `quicksort` for
limits at most `L` with `Sc + 944 + 128 L` bytes of stack, eager `drift::sort` with `Sc + 816`, lazy
`drift::sort` with `Sc + 17888`. -/
theorem sorts_spec (h : SortStepsS Stp rt) {Sc : Nat} (hcpy : MemcpySpec Sc) (hSc : 1280 ≤ Sc) :
    (∀ L S, Sc + 944 + 128 * L ≤ S → QuicksortS Stp rt S L) ∧ (∀ S, Sc + 816 ≤ S → DriftSortS Stp rt S true) ∧
      ∀ S, Sc + 17888 ≤ S → DriftSortS Stp rt S false :=
  ⟨fun L S hS => quicksortSpec_of_le (h.quick hcpy hSc L S hS), fun _ => h.eagerSpec hcpy hSc,
    fun _ hS => h.lazy (Sc + 17072) (by omega)
      (quicksortSpec_of_le (h.quick hcpy hSc 126 _ (by omega))) (hcpy.up (by omega))⟩

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets
