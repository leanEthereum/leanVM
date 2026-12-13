module

public import Kraken.X64.OmniSemantics
import StackOffsetsX64.MachineSteps

/-!
# Arrays of eight-byte words in memory, and the key order of `stack_offsets`' sort

A list of natural numbers held as consecutive eight-byte words, and the order in which `stack_offsets` sorts the
indices of its blocks. Core Lean only.

* `WordsAt m p xs`: the `xs.length` eight-byte words from the address `p` hold `xs`, unsigned.
* `Unchanged m m' written`: `m'` holds the bytes of `m` at every address outside `written`.
* `KeepsPresent m m'`: every byte present in `m` is present in `m'`.
* Updates: `WordsAt.storeSet` (a store into the array is `List.set`), `WordsAt.storeAppend` (a store just after
  the array extends it), `WordsAt.storeApart` and `WordsAt.unchanged` (stores and runs that write elsewhere keep
  it), `wordsAt_replicate_zero` (zero bytes hold zero words), and `readWords`, `writeWords` with their lemmas.
* The key order: `keyLt sizes a b`, the comparison of the linked `is_less` of the sort in `stack_offsets` (the
  larger size first, and for equal sizes the smaller index), and `keyLe sizes`, its reflexive form, the order of
  `List.mergeSort`. `keyLt` is a strict total order on distinct indices, because the index breaks ties, so a
  permutation of `xs` that is `keyLt`-sorted is `xs.mergeSort (keyLe sizes)` (`eq_mergeSort_of_perm_of_pairwise`,
  through `List.Perm.eq_of_pairwise`). No stability statement is needed: the index tie-break subsumes it.
-/

@[expose] public section

namespace StackOffsetsX64.WordArrays

open MachineSteps

/-! ## Word arrays -/

/-- The `xs.length` eight-byte words from the address `p` hold `xs`: the load of eight bytes at `p + 8 i` returns
`xs[i]`. -/
def WordsAt (m : DataMem) (p : Nat) (xs : List Nat) : Prop :=
  ∀ i (h : i < xs.length), m.loadInt (BitVec.ofNat 64 (p + 8 * i)) 8 = some (xs[i] : Int)

/-- `m'` holds the bytes of `m`, present or absent, at every address outside `written`. -/
def Unchanged (m m' : DataMem) (written : Nat → Prop) : Prop :=
  ∀ a : BitVec 64, ¬written a.toNat → m'.get? a = m.get? a

/-- Every byte present in `m` is present in `m'`. -/
def KeepsPresent (m m' : DataMem) : Prop :=
  ∀ a : BitVec 64, (m.get? a).isSome → (m'.get? a).isSome

/-- The empty list is at every address. -/
theorem wordsAt_nil (m : DataMem) (p : Nat) : WordsAt m p [] := fun _ h => absurd h (Nat.not_lt_zero _)

/-- The address of byte `k` of the word `i` of an array at `p` that ends at or below `2 ^ 64`. -/
private theorem byteAddress {p i k : Nat} (inside : p + 8 * i + k < 2 ^ 64) :
    (BitVec.ofNat 64 (p + 8 * i) + BitVec.ofNat 64 k).toNat = p + 8 * i + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A word array is kept by a memory that holds the same bytes in its range, which ends at or below `2 ^ 64`. -/
theorem WordsAt.congr {m m' : DataMem} {p : Nat} {xs : List Nat} (words : WordsAt m p xs)
    (fits : p + 8 * xs.length ≤ 2 ^ 64)
    (same : ∀ a : BitVec 64, p ≤ a.toNat → a.toNat < p + 8 * xs.length → m'.get? a = m.get? a) :
    WordsAt m' p xs := fun i hi => by
  rw [← words i hi]
  refine loadInt_congr fun k hk => ?_
  have := byteAddress (p := p) (i := i) (k := k) (by omega)
  exact same _ (by omega) (by omega)

/-- A word array is kept by a memory that is unchanged outside a set that misses the array's range. -/
theorem WordsAt.unchanged {m m' : DataMem} {p : Nat} {xs : List Nat} {written : Nat → Prop}
    (words : WordsAt m p xs) (fits : p + 8 * xs.length ≤ 2 ^ 64) (frame : Unchanged m m' written)
    (apart : ∀ x, p ≤ x → x < p + 8 * xs.length → ¬written x) : WordsAt m' p xs :=
  words.congr fits fun a low high => frame a (apart _ low high)

/-- An eight-byte store apart from a word array keeps it. -/
theorem WordsAt.storeApart {m : DataMem} {p : Nat} {xs : List Nat} (words : WordsAt m p xs) (a : BitVec 64)
    (v : Int) (fits : p + 8 * xs.length ≤ 2 ^ 64)
    (apart : a.toNat + 8 ≤ p ∨ p + 8 * xs.length ≤ a.toNat) (below : a.toNat + 8 ≤ 2 ^ 64) :
    WordsAt (m.storeInt a 8 v) p xs :=
  words.congr fits fun b low high => storeKeepsByte m a b v (by
    have := b.isLt
    rw [BitVec.toNat_sub]
    omega)

/-- A store of the word `x` into the word `i` of an array sets that entry to `x`. -/
theorem WordsAt.storeSet {m : DataMem} {p : Nat} {xs : List Nat} (words : WordsAt m p xs) {i : Nat}
    (hi : i < xs.length) (fits : p + 8 * xs.length ≤ 2 ^ 64) (x : BitVec 64) :
    WordsAt (m.storeInt (BitVec.ofNat 64 (p + 8 * i)) 8 x.toInt) p (xs.set i x.toNat) := fun j hj => by
  rw [List.length_set] at hj
  by_cases same : j = i
  · subst same
    rw [List.getElem_set_self, loadStoreWord]
  · rw [List.getElem_set_ne (Ne.symm same), storeKeepsLoad _ _ _ _ (by simp only [BitVec.toNat_ofNat]; omega)]
    exact words j hj

/-- A store of the word `x` just after an array appends `x` to it. -/
theorem WordsAt.storeAppend {m : DataMem} {p : Nat} {xs : List Nat} (words : WordsAt m p xs)
    (fits : p + 8 * (xs.length + 1) ≤ 2 ^ 64) (x : BitVec 64) :
    WordsAt (m.storeInt (BitVec.ofNat 64 (p + 8 * xs.length)) 8 x.toInt) p (xs ++ [x.toNat]) := fun j hj => by
  rw [List.length_append, List.length_singleton] at hj
  by_cases last : j = xs.length
  · subst last
    rw [List.getElem_concat_length rfl, loadStoreWord]
  · rw [List.getElem_append_left (by omega),
      storeKeepsLoad _ _ _ _ (by simp only [BitVec.toNat_ofNat]; omega)]
    exact words j (by omega)

/-- Memory whose bytes in the `8 n` bytes from `p` are zero holds `n` zero words there. -/
theorem wordsAt_replicate_zero {m : DataMem} {p n : Nat} (fits : p + 8 * n ≤ 2 ^ 64)
    (zero : ∀ a : BitVec 64, p ≤ a.toNat → a.toNat < p + 8 * n → m.get? a = some 0) :
    WordsAt m p (List.replicate n 0) := fun i hi => by
  rw [List.length_replicate] at hi
  rw [List.getElem_replicate, ← loadStoreNat m (BitVec.ofNat 64 (p + 8 * i)) 0 (by decide)]
  refine loadInt_congr fun k hk => ?_
  have address := byteAddress (p := p) (i := i) (k := k) (by omega)
  have offset : (BitVec.ofNat 64 (p + 8 * i) + BitVec.ofNat 64 k - BitVec.ofNat 64 (p + 8 * i)).toNat = k := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  have zeros : ∀ j < 8, (Int.toBytes 8 ((0 : Nat) : Int))[j]? = some 0 := by decide
  rw [zero _ (by omega) (by omega), storeIntGet _ _ _ _ _ (by decide), offset, ite_eq_left hk, zeros k hk]

/-- The bytes of a word array whose range ends at or below `2 ^ 64` are present. -/
theorem WordsAt.present {m : DataMem} {p : Nat} {xs : List Nat} (words : WordsAt m p xs)
    (fits : p + 8 * xs.length ≤ 2 ^ 64) (a : BitVec 64) (low : p ≤ a.toNat) (high : a.toNat < p + 8 * xs.length) :
    (m.get? a).isSome := by
  have word := words ((a.toNat - p) / 8) (by omega)
  have byte := loadInt_isSome.mp (by rw [word]; rfl) ((a.toNat - p) % 8) (by omega)
  have address : BitVec.ofNat 64 (p + 8 * ((a.toNat - p) / 8)) + BitVec.ofNat 64 ((a.toNat - p) % 8) = a := by
    apply BitVec.eq_of_toNat_eq
    rw [byteAddress (by omega)]
    omega
  rwa [address] at byte

/-- The `8 xs.length` bytes of a word array whose range ends at or below `2 ^ 64` load. -/
theorem WordsAt.loadInt_isSome {m : DataMem} {p : Nat} {xs : List Nat} (words : WordsAt m p xs)
    (fits : p + 8 * xs.length ≤ 2 ^ 64) : (m.loadInt (BitVec.ofNat 64 p) (8 * xs.length)).isSome :=
  MachineSteps.loadInt_isSome.mpr fun i hi => words.present fits _
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

/-- `n` words read from the address `p`, each the unsigned value of its eight bytes, or zero when one is absent. -/
def readWords (m : DataMem) (p n : Nat) : List Nat :=
  (List.range n).map fun i => ((m.loadInt (BitVec.ofNat 64 (p + 8 * i)) 8).getD 0).toNat

/-- Reading a word array returns it. -/
theorem WordsAt.readWords {m : DataMem} {p : Nat} {xs : List Nat} (words : WordsAt m p xs) :
    readWords m p xs.length = xs :=
  List.ext_getElem (by simp [WordArrays.readWords]) fun i h _ => by
    simp only [WordArrays.readWords, List.getElem_map, List.getElem_range]
    rw [words i (by simpa [WordArrays.readWords] using h)]
    simp

/-- The memory after eight-byte stores of the words `xs` from the address `p`, in order. -/
def writeWords (m : DataMem) (p : Nat) : List Nat → DataMem
  | [] => m
  | x :: xs => writeWords (m.storeInt (BitVec.ofNat 64 p) 8 x) (p + 8) xs

/-- `writeWords` leaves every byte outside the range it writes. -/
theorem unchanged_writeWords (m : DataMem) (p : Nat) (xs : List Nat) (fits : p + 8 * xs.length ≤ 2 ^ 64) :
    Unchanged m (writeWords m p xs) fun a => p ≤ a ∧ a < p + 8 * xs.length := by
  induction xs generalizing m p with
  | nil => intro a _; rfl
  | cons x xs ih =>
    intro a outside
    simp only [writeWords, List.length_cons] at fits outside ⊢
    rw [ih _ _ (by omega) a (by omega), storeKeepsByte _ _ _ _ (by
      have := a.isLt
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega)]

/-- `writeWords` keeps every present byte present. -/
theorem keepsPresent_writeWords (m : DataMem) (p : Nat) (xs : List Nat) : KeepsPresent m (writeWords m p xs) := by
  induction xs generalizing m p with
  | nil => exact fun _ h => h
  | cons x xs ih => exact fun a h => ih _ _ a (storeKeepsPresent h _ _ _)

/-- `writeWords` of words below `2 ^ 64` writes a word array. -/
theorem wordsAt_writeWords (m : DataMem) (p : Nat) (xs : List Nat) (fits : p + 8 * xs.length ≤ 2 ^ 64)
    (small : ∀ x ∈ xs, x < 2 ^ 64) : WordsAt (writeWords m p xs) p xs := by
  induction xs generalizing m p with
  | nil => exact wordsAt_nil _ _
  | cons x xs ih =>
    intro i hi
    simp only [List.length_cons] at fits hi
    cases i with
    | zero =>
      simp only [writeWords, Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
      rw [loadInt_congr fun k hk => unchanged_writeWords _ (p + 8) xs (by omega) _ (by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega)]
      exact loadStoreNat _ _ _ (small x (by simp))
    | succ i =>
      have := ih (m.storeInt (BitVec.ofNat 64 p) 8 x) (p + 8) (by omega) (fun y hy => small y (by simp [hy])) i
        (by omega)
      simpa only [writeWords, List.getElem_cons_succ, show p + 8 + 8 * i = p + 8 * (i + 1) by omega] using this

/-- `Unchanged` holds from a memory to itself. -/
theorem Unchanged.refl (m : DataMem) (written : Nat → Prop) : Unchanged m m written := fun _ _ => rfl

/-- `Unchanged` composes: what two steps leave unchanged outside their written sets, the composition leaves
unchanged outside their union. -/
theorem Unchanged.trans {m₁ m₂ m₃ : DataMem} {w₁ w₂ : Nat → Prop} (first : Unchanged m₁ m₂ w₁)
    (second : Unchanged m₂ m₃ w₂) : Unchanged m₁ m₃ fun a => w₁ a ∨ w₂ a := fun a outside => by
  rw [second a fun h => outside (.inr h), first a fun h => outside (.inl h)]

/-- `Unchanged` holds for a larger written set. -/
theorem Unchanged.mono {m m' : DataMem} {w w' : Nat → Prop} (frame : Unchanged m m' w) (le : ∀ a, w a → w' a) :
    Unchanged m m' w' := fun a outside => frame a fun h => outside (le _ h)

/-- An eight-byte store that ends at or below `2 ^ 64` leaves every byte outside its eight bytes. -/
theorem unchanged_storeInt (m : DataMem) (a : BitVec 64) (v : Int) (fits : a.toNat + 8 ≤ 2 ^ 64) :
    Unchanged m (m.storeInt a 8 v) fun x => a.toNat ≤ x ∧ x < a.toNat + 8 := fun b outside =>
  storeKeepsByte m a b v (by
    have := b.isLt
    rw [BitVec.toNat_sub]
    omega)

/-- A load whose bytes lie outside the written set is unchanged. -/
theorem Unchanged.loadInt {m m' : DataMem} {written : Nat → Prop} (frame : Unchanged m m' written)
    {a : BitVec 64} {n : Nat} (fits : a.toNat + n ≤ 2 ^ 64) (apart : ∀ x, a.toNat ≤ x → x < a.toNat + n → ¬written x) :
    m'.loadInt a n = m.loadInt a n :=
  loadInt_congr fun i hi => frame _ (apart _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `KeepsPresent` holds from a memory to itself. -/
theorem KeepsPresent.refl (m : DataMem) : KeepsPresent m m := fun _ h => h

/-- `KeepsPresent` composes. -/
theorem KeepsPresent.trans {m₁ m₂ m₃ : DataMem} (first : KeepsPresent m₁ m₂) (second : KeepsPresent m₂ m₃) :
    KeepsPresent m₁ m₃ := fun a h => second a (first a h)

/-- A store keeps every present byte present. -/
theorem keepsPresent_storeInt (m : DataMem) (a : BitVec 64) (n : Nat) (v : Int) :
    KeepsPresent m (m.storeInt a n v) := fun _ h => storeKeepsPresent h _ _ _

/-- A load that returns a value keeps returning one. -/
theorem KeepsPresent.loadInt_isSome {m m' : DataMem} (keeps : KeepsPresent m m') {a : BitVec 64} {n : Nat}
    (present : (m.loadInt a n).isSome) : (m'.loadInt a n).isSome :=
  MachineSteps.loadInt_isSome.mpr fun i hi => keeps _ (MachineSteps.loadInt_isSome.mp present i hi)

/-! ## The key order -/

/-- The comparison of the linked `is_less` of the sort in `stack_offsets`, `sort_by_key` with the key
`(Reverse(sizes[index]), index)`: `a` before `b` when its size is larger, or the sizes are equal and `a` is the
smaller index. A size past the end of `sizes` reads as zero, as `List.getD` gives it. -/
def keyLt (sizes : List Nat) (a b : Nat) : Bool :=
  decide (sizes.getD b 0 < sizes.getD a 0) || (decide (sizes.getD a 0 = sizes.getD b 0) && decide (a < b))

/-- `a` before or equal to `b` in the key order: not `keyLt sizes b a`. The order of `List.mergeSort`. -/
def keyLe (sizes : List Nat) (a b : Nat) : Bool := !keyLt sizes b a

private theorem keyLe_iff (sizes : List Nat) (a b : Nat) :
    keyLe sizes a b = true ↔
      sizes.getD b 0 < sizes.getD a 0 ∨ sizes.getD a 0 = sizes.getD b 0 ∧ a ≤ b := by
  simp only [keyLe, keyLt, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff]
  omega

private theorem keyLt_iff (sizes : List Nat) (a b : Nat) :
    keyLt sizes a b = true ↔
      sizes.getD b 0 < sizes.getD a 0 ∨ sizes.getD a 0 = sizes.getD b 0 ∧ a < b := by
  simp only [keyLt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]

/-- `keyLe` is transitive. -/
theorem keyLe_trans (sizes : List Nat) (a b c : Nat) (ab : keyLe sizes a b = true) (bc : keyLe sizes b c = true) :
    keyLe sizes a c = true := by
  rw [keyLe_iff] at *
  omega

/-- `keyLe` is total. -/
theorem keyLe_total (sizes : List Nat) (a b : Nat) : (keyLe sizes a b || keyLe sizes b a) = true := by
  rw [Bool.or_eq_true, keyLe_iff, keyLe_iff]
  omega

/-- `keyLt` is irreflexive. -/
theorem keyLt_irrefl (sizes : List Nat) (a : Nat) : keyLt sizes a a = false := by
  rw [← Bool.not_eq_true, keyLt_iff]
  omega

/-- `xs.mergeSort (keyLe sizes)` is `keyLt`-sorted when `xs` has no duplicate. -/
theorem pairwise_keyLt_mergeSort (sizes : List Nat) {xs : List Nat} (distinct : xs.Nodup) :
    (xs.mergeSort (keyLe sizes)).Pairwise fun a b => keyLt sizes a b = true := by
  have sorted := List.pairwise_mergeSort (keyLe_trans sizes) (keyLe_total sizes) xs
  have nodup : (xs.mergeSort (keyLe sizes)).Nodup := (List.mergeSort_perm xs _).nodup_iff.mpr distinct
  refine (sorted.and nodup).imp fun ⟨le, ne⟩ => ?_
  rw [keyLe_iff] at le
  rw [keyLt_iff]
  omega

/-- A permutation of `xs` that is `keyLt`-sorted is `xs.mergeSort (keyLe sizes)`: the sorted result is unique,
because `keyLt` is a strict total order on distinct indices. -/
theorem eq_mergeSort_of_perm_of_pairwise (sizes : List Nat) {xs ys : List Nat} (perm : ys.Perm xs)
    (sorted : ys.Pairwise fun a b => keyLt sizes a b = true) : ys = xs.mergeSort (keyLe sizes) := by
  have distinct : xs.Nodup :=
    perm.nodup_iff.mp (sorted.imp fun lt eq => by rw [eq, keyLt_irrefl] at lt; contradiction)
  refine List.Perm.eq_of_pairwise (le := fun a b => keyLt sizes a b = true ∨ a = b) (fun a b _ _ ab ba => ?_)
    (sorted.imp .inl) ((pairwise_keyLt_mergeSort sizes distinct).imp .inl)
    (perm.trans (List.mergeSort_perm xs _).symm)
  simp only [keyLt_iff] at ab ba
  omega

end StackOffsetsX64.WordArrays
