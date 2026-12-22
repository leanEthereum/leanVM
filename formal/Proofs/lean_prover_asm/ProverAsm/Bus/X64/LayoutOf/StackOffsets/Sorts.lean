module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.SortSpecs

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

1. `QuicksortSpecLe rt S 0 32`, the small sort, from no sort's contract;
2. `DriftSortSpec rt S true`, from 1;
3. `QuicksortSpecLe rt S L _` for every `L`, by induction on `L`: the limit `0` from 2, the limit
   `L + 1` from `L` and 2;
4. `DriftSortSpec rt S false`, from 3 at `126`.

The code proofs give one step each (`SortSteps`): `qs` is `quicksort`'s code, for limits at most `L`
and slices of at most `N` words, given the contracts its calls need; `eager` and `lazy` are
`drift::sort`'s. `sorts_spec` chains them. The stacks: `quicksort`'s frame is `128` bytes with the
return address, `drift::sort`'s `816`; `median3_rec` needs `1408`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **`quicksort`'s contract for slices of at most `N` words**, limits at most `L`. -/
def QuicksortSpecLe [Host] (rt : Runtime) (S L N : Nat) : Prop :=
  ∀ σ sizes xs e c sp, SpecOrStop (Kraken.label! quicksortLabel)
    (fun m ↦ QuicksortPre rt S σ L sizes xs e c sp m ∧ xs.length ≤ N) (QuicksortPost rt S σ sizes xs)

/-- The steps the code proofs give, each with `S` bytes of stack:
- `qs`: `quicksort` for limits at most `L` and slices of at most `N` words, given `quicksort` for
  limits at most `L - 1` with `Sr` bytes (when it partitions: `L` positive, `N` above `32`) and eager
  `drift::sort` with `Sd` bytes (when `N` is above `32`);
- `eager`: eager `drift::sort`, given `quicksort`'s small sort with `Sq` bytes;
- `lazy`: lazy `drift::sort`, given `quicksort` for limits at most `126` with `Sq` bytes. -/
structure SortSteps [Host] (rt : Runtime) : Prop where
  qs : ∀ {S L N : Nat} (Sr Sd : Nat), 200 ≤ S →
    (0 < L → 32 < N → 1536 ≤ S ∧ Sr + 128 ≤ S ∧ QuicksortSpecLe rt Sr (L - 1) N) →
    (32 < N → Sd + 128 ≤ S ∧ DriftSortSpec rt Sd true) → QuicksortSpecLe rt S L N
  eager : ∀ {S : Nat} (Sq : Nat), Sq + 816 ≤ S → QuicksortSpecLe rt Sq 0 32 → DriftSortSpec rt S true
  lazy : ∀ {S : Nat} (Sq : Nat), Sq + 816 ≤ S → QuicksortSpec rt Sq 126 → DriftSortSpec rt S false

section
variable [Host] {rt : Runtime}

/-- A slice's length is below `2^64`: it is RSI's. -/
theorem quicksortSpec_of_le {S L : Nat} (h : QuicksortSpecLe rt S L (2 ^ 64)) :
    QuicksortSpec rt S L := fun σ sizes xs e c sp m hpre =>
  h σ sizes xs e c sp m ⟨hpre, by rw [← hpre.2.2.1]; exact (reg m .rsi).isLt.le⟩

/-- **The small sort**: `quicksort` on at most `32` words, with `200` bytes of stack. -/
theorem SortSteps.small (h : SortSteps rt) {S : Nat} (hS : 200 ≤ S) : QuicksortSpecLe rt S 0 32 :=
  h.qs 0 0 hS (fun h _ => absurd h (by omega)) (fun h => absurd h (by omega))

/-- **Eager `drift::sort`**, with `1016` bytes of stack. -/
theorem SortSteps.eagerSpec (h : SortSteps rt) {S : Nat} (hS : 1016 ≤ S) : DriftSortSpec rt S true :=
  h.eager 200 (by omega) (h.small le_rfl)

/-- **`quicksort` for limits at most `L`**, with `1408 + 128 L` bytes of stack: induction on `L`. -/
theorem SortSteps.quick (h : SortSteps rt) : ∀ L S, 1408 + 128 * L ≤ S → QuicksortSpecLe rt S L (2 ^ 64)
  | 0, _, hS => h.qs 0 1016 (by omega) (fun h _ => absurd h (by omega))
      fun _ => ⟨by omega, h.eagerSpec le_rfl⟩
  | L + 1, S, hS => h.qs (S - 128) 1016 (by omega)
      (fun _ _ => ⟨by omega, by omega, h.quick L (S - 128) (by omega)⟩)
      fun _ => ⟨by omega, h.eagerSpec le_rfl⟩

/-- **The sorts' contracts**: `quicksort` for limits at most `L` with `1408 + 128 L` bytes of stack,
eager `drift::sort` with `1016`, lazy `drift::sort` with `18352`. -/
theorem sorts_spec (h : SortSteps rt) :
    (∀ L S, 1408 + 128 * L ≤ S → QuicksortSpec rt S L) ∧ (∀ S, 1016 ≤ S → DriftSortSpec rt S true) ∧
      ∀ S, 18352 ≤ S → DriftSortSpec rt S false :=
  ⟨fun L S hS => quicksortSpec_of_le (h.quick L S hS), fun _ => h.eagerSpec,
    fun _ hS => h.lazy (1408 + 128 * 126) (by omega) (quicksortSpec_of_le (h.quick 126 _ le_rfl))⟩

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets
