/-
  LeanVM.Core.Value.KeccakWords

  The words of a `KECCAK` as the bytes they hold: a word that holds `n` bytes, the rate the nine message words of a
  layout hold, the words a state is written in, and one `KECCAK` as the absorption of the bytes its message words add
  to a state.
-/

module

public import LeanVM.Protocol.KeccakAbsorb
public import LeanVM.Facts.KeccakWords
public import LeanVM.Semantics.KeccakBytes
import LeanVM.Facts.Lanes
import LeanVM.Core.Value.Tower
import LeanVM.ToMathlib.List
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# The words of a `KECCAK`, as bytes

A word is its `24` bytes `E.toBytes`. It *holds `n` bytes* when they are zero from byte `n` on (`WordHolds n`); the
bytes it holds are then `firstBytes n`, which determine it (`WordHolds.ext`), and it is the word `wordOfBytes` makes
of them (`eq_wordOfBytes_iff`).

A state is held by thirteen words, word `c` the `KeccakLayout.size l c` bytes of its range in the layout `l`: nine
message words, which hold the `136` bytes of the rate (`KeccakLayout.Holds`, `KeccakLayout.rate`), then four capacity
words. `stateWord l S c` is word `c` of the state `S`. Adding a block's nine words to them adds the block's bytes to
the state's rate, in every layout:

* `keccakInput_block`: the input of a `KECCAK` that reads the words `stateWord l S c + blk c` exists exactly when the
  block's words are as the layout says, and is then `xorRate S (l.rate blk)`; with `S` the zero state, whose words are
  zero (`stateWord_zero`), it is a fresh block's;
* `rate_eq_take`: words that hold a block's bytes, each its range's, hold the block.

The value an output carries is its first `20` bytes, `outputValue`, and `valueWord` the word that holds it.
-/

namespace LeanVM.Core.Value.Keccak

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## A word that holds bytes -/

/-- The first `n` bytes of a word. -/
def firstBytes (n : ℕ) (x : E) : List UInt8 := (E.toBytes x).take n

/-- **The word `x` holds `n` bytes**: its bytes from byte `n` on are zero. -/
def WordHolds (n : ℕ) (x : E) : Prop := (E.toBytes x).drop n = List.replicate (24 - n) 0

instance (n : ℕ) (x : E) : Decidable (WordHolds n x) :=
  inferInstanceAs (Decidable ((E.toBytes x).drop n = List.replicate (24 - n) 0))

@[simp] theorem length_kToBytes (a : K) : (K.toBytes a).length = 8 := by simp [K.toBytes, wordBytes]

@[simp] theorem length_eToBytes (x : E) : (E.toBytes x).length = 24 := by simp [E.toBytes]

theorem length_firstBytes {n : ℕ} (hn : n ≤ 24) (x : E) : (firstBytes n x).length = n := by
  simp [firstBytes, hn]

theorem kToBytes_inj {a b : K} (h : K.toBytes a = K.toBytes b) : a = b := by
  have h := congrArg (fun l ↦ littleEndianLane (l ++ []) 0) h
  simp only [K.toBytes, littleEndianLane_wordBytes_append] at h
  exact congrArg K.ofLane h

theorem eToBytes_inj {x y : E} (h : E.toBytes x = E.toBytes y) : x = y := by
  simp only [E.toBytes] at h
  obtain ⟨h01, h2⟩ := List.append_inj h (by simp)
  obtain ⟨h0, h1⟩ := List.append_inj h01 (by simp)
  apply E.ext
  intro i
  fin_cases i
  exacts [kToBytes_inj h0, kToBytes_inj h1, kToBytes_inj h2]

/-- **The bytes a word holds determine it.** -/
theorem WordHolds.ext {n : ℕ} {x y : E} (hx : WordHolds n x) (hy : WordHolds n y)
    (h : firstBytes n x = firstBytes n y) : x = y := by
  apply eToBytes_inj
  rw [← List.take_append_drop n (E.toBytes x), ← List.take_append_drop n (E.toBytes y), hx, hy]
  exact congrArg (· ++ _) h

/-- Zero holds any number of bytes. -/
theorem wordHolds_zero (n : ℕ) : WordHolds n 0 := by
  rw [WordHolds, show E.toBytes 0 = List.replicate 24 0 from rfl, List.drop_replicate]

/-- A word that holds no byte is zero. -/
theorem wordHolds_zero_iff {x : E} : WordHolds 0 x ↔ x = 0 := by
  refine ⟨fun h ↦ WordHolds.ext h (by decide) rfl, ?_⟩
  rintro rfl
  decide

/-! ### The word that holds given bytes -/

/-- The bytes of lane `i` of a byte string, zero past its end. -/
theorem getD_wordBytes_littleEndianLane (bs : List UInt8) (i : ℕ) {k : ℕ} (hk : k < 8) :
    (wordBytes (littleEndianLane bs i)).getD k 0 = bs.getD (8 * i + k) 0 := by
  rw [littleEndianLane_eq_drop, wordBytes_eq_map, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hk]
  simp only [Option.map_some, Option.getD_some, byteOf_littleEndianLane _ hk, List.getD_drop]

/-- **Byte `k` of the word that holds `[a, b)` of `bs`.** -/
theorem getD_wordOfBytes (bs : List UInt8) (a b : ℕ) {k : ℕ} (hk : k < 24) :
    (E.toBytes (wordOfBytes bs a b)).getD k 0 = if a + k < b then bs.getD (a + k) 0 else 0 := by
  have hl := length_kToBytes
  have h : ((bs.take b).drop a).getD k 0 = if a + k < b then bs.getD (a + k) 0 else 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_take]
    split <;> rfl
  rw [← h, E.toBytes, wordOfBytes]
  simp only [ofLimbs_limb0, ofLimbs_limb1, ofLimbs_limb2]
  by_cases h1 : k < 8
  · rw [List.append_assoc, List.getD_append _ _ _ _ (by rwa [hl])]
    exact (getD_wordBytes_littleEndianLane _ 0 h1).trans (by rw [Nat.mul_zero, Nat.zero_add])
  by_cases h2 : k < 16
  · rw [List.getD_append _ _ _ _ (by rw [List.length_append, hl, hl]; omega),
      List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl]
    exact (getD_wordBytes_littleEndianLane _ 1 (by omega)).trans (by congr 1; omega)
  · rw [List.getD_append_right _ _ _ _ (by rw [List.length_append, hl, hl]; omega), List.length_append, hl, hl]
    exact (getD_wordBytes_littleEndianLane _ 2 (by omega)).trans (by congr 1; omega)

/-- **The word that holds `[a, b)` holds `b - a` bytes.** -/
theorem wordHolds_wordOfBytes (bs : List UInt8) (a b : ℕ) : WordHolds (b - a) (wordOfBytes bs a b) := by
  refine List.ext_getD 0 (by simp) fun k hk ↦ ?_
  simp only [List.length_drop, length_eToBytes] at hk
  rw [List.getD_drop, getD_wordOfBytes _ _ _ (by omega), ite_eq_right (by omega), List.getD_eq_getElem?_getD,
    List.getElem?_replicate]
  split <;> rfl

/-- **The bytes the word of `[a, b)` holds are `[a, b)`.** -/
theorem firstBytes_wordOfBytes {bs : List UInt8} {a b : ℕ} (hb : b ≤ bs.length) (hab : b - a ≤ 24) :
    firstBytes (b - a) (wordOfBytes bs a b) = (bs.take b).drop a := by
  refine List.ext_getD 0 (by rw [length_firstBytes hab]; simp; omega) fun k hk ↦ ?_
  rw [length_firstBytes hab] at hk
  have h := getD_wordOfBytes bs a b (k := k) (by omega)
  rw [ite_eq_left (by omega)] at h
  simp only [firstBytes, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hk, ↓reduceIte] at h ⊢
  rw [h, ite_eq_left (by omega)]

/-- **A word is the one that holds `[a, b)` of `bs`** exactly when it holds `b - a` bytes and they are those. -/
theorem eq_wordOfBytes_iff {x : E} {bs : List UInt8} {a b : ℕ} (hb : b ≤ bs.length) (hab : b - a ≤ 24) :
    x = wordOfBytes bs a b ↔ WordHolds (b - a) x ∧ firstBytes (b - a) x = (bs.take b).drop a := by
  constructor
  · rintro rfl
    exact ⟨wordHolds_wordOfBytes bs a b, firstBytes_wordOfBytes hb hab⟩
  · rintro ⟨h, e⟩
    exact h.ext (wordHolds_wordOfBytes bs a b) (e.trans (firstBytes_wordOfBytes hb hab).symm)

/-- The word of a range of a prefix is the string's. -/
theorem wordOfBytes_take (bs : List UInt8) (a : ℕ) {b n : ℕ} (h : b ≤ n) :
    wordOfBytes (bs.take n) a b = wordOfBytes bs a b := by
  simp only [wordOfBytes, List.take_take, min_eq_left h]

/-! ### Sums -/

theorem kToBytes_add (a b : K) : K.toBytes (a + b) = List.zipWith (· ^^^ ·) (K.toBytes a) (K.toBytes b) := by
  refine List.ext_getElem (by simp) fun k h1 h2 ↦ ?_
  simp [K.toBytes, wordBytes_eq_map]

theorem eToBytes_add (x y : E) : E.toBytes (x + y) = List.zipWith (· ^^^ ·) (E.toBytes x) (E.toBytes y) := by
  simp only [E.toBytes, limb_add, kToBytes_add]
  rw [List.zipWith_append (by simp), List.zipWith_append (by simp)]

/-- The first bytes of a sum are the `XOR` of the words'. -/
theorem firstBytes_add (n : ℕ) (x y : E) :
    firstBytes n (x + y) = List.zipWith (· ^^^ ·) (firstBytes n x) (firstBytes n y) := by
  rw [firstBytes, eToBytes_add, List.take_zipWith]
  rfl

/-- A sum of words that hold `n` bytes holds `n` bytes. -/
theorem WordHolds.add {n : ℕ} {x y : E} (hx : WordHolds n x) (hy : WordHolds n y) : WordHolds n (x + y) := by
  unfold WordHolds at *
  rw [eToBytes_add, List.drop_zipWith, hx, hy, List.zipWith_replicate]
  simp

/-! ## A block XORed into a state -/

/-- The state with a block's seventeen lanes XORed into the rate: what `absorbBlock` permutes. -/
def xorRate (S : KeccakState) (block : List UInt8) : KeccakState :=
  Vector.ofFn fun i ↦ if i.val < 17
      then Keccak.lane S i ^^^ littleEndianLane block i else Keccak.lane S i

theorem absorbBlock_eq (S : KeccakState) (block : List UInt8) :
    absorbBlock S block = keccakF1600 (xorRate S block) := rfl

/-- The zero state. -/
abbrev zeroState : KeccakState := Vector.replicate 25 0

/-- Lane `i` reads bytes `8 i` to `8 i + 7`. -/
theorem littleEndianLane_congr {bs cs : List UInt8} {i : ℕ}
    (h : ∀ k < 8, bs.getD (8 * i + k) 0 = cs.getD (8 * i + k) 0) :
    littleEndianLane bs i = littleEndianLane cs i := by
  unfold littleEndianLane
  exact List.foldl_ext _ _ _ fun acc k hk ↦ by rw [h k (List.mem_range.mp hk)]

/-- The lanes of the `XOR` of two byte strings. -/
theorem littleEndianLane_zipWith_xor {bs cs : List UInt8} (h : bs.length = cs.length) (i : ℕ) :
    littleEndianLane (List.zipWith (· ^^^ ·) bs cs) i = littleEndianLane bs i ^^^ littleEndianLane cs i := by
  rw [littleEndianLane_eq_drop, littleEndianLane_eq_drop bs, littleEndianLane_eq_drop cs, List.drop_zipWith]
  refine eq_of_bytes fun k hk ↦ ?_
  rw [byteOf_xor, byteOf_littleEndianLane _ hk, byteOf_littleEndianLane _ hk, byteOf_littleEndianLane _ hk]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_drop]
  by_cases hi : 8 * i + k < bs.length
  · rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (h ▸ hi)]
    rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    rfl

/-- `xorRate` reads the block's first `136` bytes. -/
theorem xorRate_take (S : KeccakState) (bs : List UInt8) : xorRate S (bs.take rate) = xorRate S bs := by
  refine congrArg Vector.ofFn (funext fun i ↦ ?_)
  split
  · rw [littleEndianLane_congr fun k hk ↦ ?_]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
    rw [ite_eq_left (by simp only [rate]; omega)]
  · rfl

/-! ## The bytes of a state -/

@[simp] theorem length_stateBytes (S : KeccakState) : (stateBytes S).length = 200 := by
  simp [stateBytes, wordBytes]

/-- Lane `i` of the bytes of a run of lanes is the run's `i`-th. -/
theorem littleEndianLane_flatMap (f : ℕ → UInt64) {n i : ℕ} (hi : i < n) :
    littleEndianLane ((List.range n).flatMap fun l ↦ wordBytes (f l)) i = f i := by
  have key : ∀ n s i : ℕ, i < n →
      littleEndianLane ((List.range' s n).flatMap fun l ↦ wordBytes (f l)) i = f (s + i) := by
    intro n
    induction n with
    | zero => intro s i h; omega
    | succ n ih =>
      intro s i h
      rw [List.range'_succ, List.flatMap_cons]
      cases i with
      | zero => exact littleEndianLane_wordBytes_append _ _
      | succ i =>
        rw [littleEndianLane_eq_drop, show 8 * (i + 1) = 8 + 8 * i by omega, ← List.drop_drop,
          List.drop_left' (by simp [wordBytes]), ← littleEndianLane_eq_drop, ih _ _ (by omega)]
        congr 1; omega
  have := key n 0 i hi
  rwa [Nat.zero_add, ← List.range_eq_range'] at this

/-- Lane `i` of a state's bytes is the state's. -/
theorem littleEndianLane_stateBytes (S : KeccakState) {i : ℕ} (hi : i < 25) :
    littleEndianLane (stateBytes S) i = Keccak.lane S i :=
  littleEndianLane_flatMap (Keccak.lane S) hi

/-! ## The thirteen words of a layout -/

/-- The number of bytes word `c` of a state holds in a layout. -/
def _root_.LeanVM.Semantics.KeccakLayout.size (l : KeccakLayout) (c : ℕ) : ℕ := (l.range c).2 - (l.range c).1

/-- **Nine message words are as a layout says**: each holds the bytes of its range. -/
def _root_.LeanVM.Semantics.KeccakLayout.Holds (l : KeccakLayout) (w : Fin 9 → E) : Prop :=
  ∀ c : Fin 9, WordHolds (l.size c) (w c)

/-- **The rate that nine message words hold**: the bytes each holds, one word after the other. -/
def _root_.LeanVM.Semantics.KeccakLayout.rate (l : KeccakLayout) (w : Fin 9 → E) : List UInt8 :=
  (List.finRange 9).flatMap fun c ↦ firstBytes (l.size c) (w c)

/-- **The thirteen words are as a layout says**: `keccakInput`'s checks. -/
def ReadsHold (l : KeccakLayout) (cells : Fin 13 → E) : Prop := ∀ c : Fin 13, WordHolds (l.size c) (cells c)

/-- The bytes that thirteen words hold in a layout. -/
def bytesOfWords (l : KeccakLayout) (cells : Fin 13 → E) : List UInt8 :=
  (List.finRange 13).flatMap fun c ↦ firstBytes (l.size c) (cells c)

/-- The state that thirteen words hold, their message words in the layout `l` (`keccakInput`). -/
def stateOfWords (l : KeccakLayout) (cells : Fin 13 → E) : KeccakState :=
  Vector.ofFn fun i ↦ littleEndianLane (bytesOfWords l cells) i

/-- **Word `c < 13` of a state**, its rate in the layout `l`. -/
def stateWord (l : KeccakLayout) (S : KeccakState) (c : ℕ) : E :=
  wordOfBytes (stateBytes S) (l.range c).1 (l.range c).2

/-- A word's range is within the state, a message word's within the rate, and at most `20` bytes. -/
theorem range_bounds (l : KeccakLayout) :
    ∀ c < 13, (l.range c).2 ≤ 200 ∧ (c < 9 → (l.range c).2 ≤ 136) ∧ l.size c ≤ 20 := by
  cases l with
  | packed p => revert p; decide
  | _ => decide

theorem size_le (l : KeccakLayout) {c : ℕ} (hc : c < 13) : l.size c ≤ 24 :=
  (range_bounds l c hc).2.2.trans (by decide)

/-- **A `KECCAK`'s input** exists when its words are as its layout says, and is the state they hold. -/
theorem keccakInput_eq_some_iff {l : KeccakLayout} {cells : Fin 13 → E} {input : KeccakState} :
    keccakInput l cells = some input ↔ ReadsHold l cells ∧ input = stateOfWords l cells := by
  have h : (∀ c : Fin 13, (((cells c).toBytes.drop ((l.range c).2 - (l.range c).1)).all (· == 0)) = true) ↔
      ReadsHold l cells := by
    refine forall_congr' fun c ↦ ?_
    rw [WordHolds, List.eq_replicate_iff]
    simp [KeccakLayout.size]
  unfold keccakInput
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, h]
  constructor
  · rintro ⟨_, h, rfl⟩
    refine ⟨?_, rfl⟩
    unfold guard at h
    split at h
    · assumption
    · exact absurd h (by simp)
  · rintro ⟨h, rfl⟩
    exact ⟨(), ite_eq_left h, rfl⟩

/-! ### The bytes of the ranges -/

/-- Consecutive ranges `r` that tile `[0, N)` cut the first `N` bytes of a string into runs. -/
private theorem flatMap_ranges {n N : ℕ} {r : Fin n → ℕ × ℕ} {bs : List UInt8} (hN : N ≤ bs.length)
    (hr : (List.finRange n).flatMap (fun c ↦ List.range' (r c).1 ((r c).2 - (r c).1)) = List.range N)
    (hb : ∀ c, (r c).2 ≤ N) :
    ((List.finRange n).flatMap fun c ↦ (bs.take (r c).2).drop (r c).1) = bs.take N := by
  have e : bs.take N = (List.range N).map (bs.getD · 0) := by
    refine List.ext_getD 0 (by simp [hN]) fun k hk ↦ ?_
    have hk : k < N := by simp at hk; omega
    simp [List.getD_eq_getElem?_getD, hk]
  rw [e, ← hr, List.map_flatMap]
  refine List.flatMap_congr fun c _ ↦ ?_
  have hc := hb c
  refine List.ext_getD 0 (by simp; omega) fun k hk ↦ ?_
  have hk : (r c).1 + k < (r c).2 := by simp at hk; omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hk, show k < (r c).2 - (r c).1 by omega]

private theorem finRange_tiles (l : KeccakLayout) :
    ((List.finRange 9).flatMap fun c ↦ List.range' (l.range c).1 ((l.range c).2 - (l.range c).1)) = List.range 136 ∧
      ((List.finRange 13).flatMap fun c ↦ List.range' (l.range c).1 ((l.range c).2 - (l.range c).1)) =
        List.range 200 := by
  cases l with
  | packed p => revert p; decide
  | _ => decide

private theorem length_flatMap_size (l : KeccakLayout) {n N : ℕ} (hn : n ≤ 13) (w : Fin n → E)
    (hr : ((List.finRange n).flatMap fun c ↦ List.range' (l.range c).1 ((l.range c).2 - (l.range c).1)) =
      List.range N) :
    ((List.finRange n).flatMap fun c ↦ firstBytes (l.size c) (w c)).length = N := by
  have h := congrArg List.length hr
  rw [List.length_range] at h
  rw [← h, List.length_flatMap, List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun c _ ↦ by
    rw [length_firstBytes (size_le l (c.isLt.trans_le hn)), List.length_range']; rfl)

@[simp] theorem length_rate (l : KeccakLayout) (w : Fin 9 → E) : (l.rate w).length = 136 :=
  length_flatMap_size l (by decide) w (finRange_tiles l).1

@[simp] theorem length_bytesOfWords (l : KeccakLayout) (cells : Fin 13 → E) : (bytesOfWords l cells).length = 200 :=
  length_flatMap_size l le_rfl cells (finRange_tiles l).2

/-- **Words that hold a block's bytes, each its range's, hold the block's rate.** -/
theorem rate_eq_take {l : KeccakLayout} {w : Fin 9 → E} {bs : List UInt8} (hbs : 136 ≤ bs.length)
    (hw : ∀ c : Fin 9, firstBytes (l.size c) (w c) = (bs.take (l.range c).2).drop (l.range c).1) :
    l.rate w = bs.take 136 := by
  rw [← flatMap_ranges hbs (finRange_tiles l).1 fun c ↦ (range_bounds l c (by omega)).2.1 c.isLt]
  exact List.flatMap_congr fun c _ ↦ hw c

/-- **The words of a byte string's ranges hold its first `136` bytes.** -/
theorem rate_wordOfBytes (l : KeccakLayout) {bs : List UInt8} (h : 136 ≤ bs.length) :
    l.rate (fun c ↦ wordOfBytes bs (l.range c).1 (l.range c).2) = bs.take 136 :=
  rate_eq_take h fun c ↦
    firstBytes_wordOfBytes (((range_bounds l c (by omega)).2.1 c.isLt).trans h) (size_le l (by omega))

/-- **The words of a byte string's ranges are as the layout says.** -/
theorem holds_wordOfBytes (l : KeccakLayout) (bs : List UInt8) :
    l.Holds (fun c ↦ wordOfBytes bs (l.range c).1 (l.range c).2) := fun _ ↦ wordHolds_wordOfBytes _ _ _

/-- **The message words of a state plus a block's nine words**, and its capacity words: they are as the layout says
exactly when the block's are, and hold the state with the block's bytes XORed into its rate. -/
theorem stateOfWords_block {l : KeccakLayout} {S : KeccakState} {blk : Fin 9 → E} {I : Fin 13 → E}
    (hI : ∀ c : Fin 13, I c = stateWord l S c + if h : c.val < 9 then blk ⟨c.val, h⟩ else 0) :
    (ReadsHold l I ↔ l.Holds blk) ∧ stateOfWords l I = xorRate S (l.rate blk) := by
  let B : Fin 13 → E := fun c ↦ if h : c.val < 9 then blk ⟨c.val, h⟩ else 0
  have hS : ∀ c : Fin 13, WordHolds (l.size c) (stateWord l S c) := fun _ ↦ wordHolds_wordOfBytes _ _ _
  constructor
  · constructor
    · intro h c
      have := (hS (c.castLE (by decide))).add (h (c.castLE (by decide)))
      rw [hI, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at this
      simpa using this
    · intro h c
      rw [hI]
      refine (hS c).add ?_
      split
      · exact h ⟨c.val, ‹_›⟩
      · exact wordHolds_zero _
  · have hx : bytesOfWords l I = List.zipWith (· ^^^ ·) (stateBytes S) (bytesOfWords l B) := by
      have key : ∀ cs : List (Fin 13), (cs.flatMap fun c ↦ firstBytes (l.size c) (I c)) =
          List.zipWith (· ^^^ ·) (cs.flatMap fun c ↦ firstBytes (l.size c) (stateWord l S c))
            (cs.flatMap fun c ↦ firstBytes (l.size c) (B c)) := by
        intro cs
        induction cs with
        | nil => rfl
        | cons c cs ih =>
          simp only [List.flatMap_cons]
          rw [ih, hI, firstBytes_add, List.zipWith_append (by
            rw [length_firstBytes (size_le l c.isLt), length_firstBytes (size_le l c.isLt)])]
      have hs : ((List.finRange 13).flatMap fun c ↦ firstBytes (l.size c) (stateWord l S c)) = stateBytes S := by
        have h := flatMap_ranges (bs := stateBytes S) (by simp) (finRange_tiles l).2 fun c ↦
          (range_bounds l c c.isLt).1
        rw [List.take_of_length_le (by simp)] at h
        rw [← h]
        exact List.flatMap_congr fun c _ ↦
          firstBytes_wordOfBytes ((range_bounds l c c.isLt).1.trans (by simp)) (size_le l c.isLt)
      rw [bytesOfWords, key, hs, bytesOfWords]
    have hB : bytesOfWords l B = l.rate blk ++ List.replicate 64 0 := by
      have hz : ∀ k : Fin 4, firstBytes (l.size (9 + k.val)) 0 = List.replicate 16 0 := by
        have : ∀ k : Fin 4, l.size (9 + k.val) = 16 := fun k ↦ by
          simp only [KeccakLayout.size, KeccakLayout.range, show 9 ≤ 9 + k.val by omega, ↓reduceIte]
          omega
        intro k
        rw [this]
        decide
      rw [bytesOfWords, show List.finRange 13 = (List.finRange 9).map (Fin.castLE (by decide)) ++
        (List.finRange 4).map (Fin.natAdd 9) from by decide, List.flatMap_append, List.flatMap_map, List.flatMap_map]
      refine congrArg₂ (· ++ ·) (List.flatMap_congr fun c _ ↦ ?_) ?_
      · simp [B]
      · rw [show List.replicate 64 (0 : UInt8) = (List.finRange 4).flatMap fun _ ↦ List.replicate 16 0 from by decide]
        refine List.flatMap_congr fun k _ ↦ ?_
        have : B (Fin.natAdd 9 k) = 0 := by simp [B]
        rw [this]
        exact hz k
    apply Vector.ext
    intro i hi
    simp only [stateOfWords, xorRate, Vector.getElem_ofFn]
    rw [hx, littleEndianLane_zipWith_xor (by simp), littleEndianLane_stateBytes S hi, hB]
    split
    · congr 1
      exact littleEndianLane_congr fun k hk ↦ List.getD_append _ _ _ _ (by rw [length_rate]; omega)
    · rw [show littleEndianLane (l.rate blk ++ List.replicate 64 0) i = littleEndianLane [] i from
        littleEndianLane_congr fun k hk ↦ by
          rw [List.getD_append_right _ _ _ _ (by rw [length_rate]; omega), List.getD_nil, List.getD_eq_getElem?_getD,
            List.getElem?_replicate]
          split <;> rfl]
      have : littleEndianLane [] i = 0 := by simp [littleEndianLane]
      rw [this, UInt64.xor_zero]

/-- **A `KECCAK` absorbs a block**: one that reads the words of `S`, in its layout, plus the block's nine words, has
an input exactly when the block's words are as the layout says: `S` with their bytes XORed into its rate. -/
theorem keccakInput_block {l : KeccakLayout} {S : KeccakState} {blk : Fin 9 → E} {I : Fin 13 → E}
    (hI : ∀ c : Fin 13, I c = stateWord l S c + if h : c.val < 9 then blk ⟨c.val, h⟩ else 0) {input : KeccakState} :
    keccakInput l I = some input ↔ l.Holds blk ∧ input = xorRate S (l.rate blk) := by
  rw [keccakInput_eq_some_iff, (stateOfWords_block hI).1, (stateOfWords_block hI).2]

/-- The zero state's words are zero, in every layout. -/
theorem stateWord_zero (l : KeccakLayout) (c : ℕ) : stateWord l zeroState c = 0 := by
  have hz : ∀ i, Keccak.lane zeroState i = 0 := by
    intro i
    simp only [Keccak.lane, zeroState, Vector.toArray_replicate, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> rfl
  have hb : stateBytes zeroState = List.replicate 200 0 := by
    simp only [stateBytes, hz]
    decide
  have hr : ∀ n k : ℕ, (List.replicate n (0 : UInt8)).getD k 0 = 0 := fun n k ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  refine eToBytes_inj (List.ext_getD 0 (by simp) fun k hk ↦ ?_)
  rw [length_eToBytes] at hk
  rw [stateWord, hb, getD_wordOfBytes _ _ _ hk, hr, ite_self, show E.toBytes 0 = List.replicate 24 0 from rfl, hr]

/-- **The state written** in an output layout is its thirteen words. -/
theorem getD_keccakWritten_state (o : KeccakOutLayout) (O : KeccakState) (c : Fin 13) :
    (keccakWritten (.state o) O).getD c 0 = stateWord o.layout O c := by
  rw [keccakWritten, KeccakWrite.ranges, List.map_map, List.getD_map_range _ c.isLt]
  rfl

/-! ## The value an output carries -/

/-- The value an output carries: its first `20` bytes. -/
def outputValue (O : KeccakState) : List UInt8 := (stateBytes O).take keccakValueBytes

@[simp] theorem length_outputValue (O : KeccakState) : (outputValue O).length = 20 := by
  simp [outputValue, keccakValueBytes]

/-- The bytes of the value a word holds. -/
abbrev wordValue (x : E) : List UInt8 := firstBytes 20 x

/-- The word that holds a value of `20` bytes. -/
def valueWord (v : List UInt8) : E := wordOfBytes v 0 20

/-- **A word that holds `20` bytes is the word of its value.** -/
theorem eq_valueWord_iff {x : E} {v : List UInt8} (hv : v.length = 20) :
    x = valueWord v ↔ WordHolds 20 x ∧ wordValue x = v := by
  have := eq_wordOfBytes_iff (x := x) (bs := v) (a := 0) (b := 20) (by omega) (by omega)
  rwa [Nat.sub_zero, List.drop_zero, List.take_of_length_le (by omega)] at this

end
end LeanVM.Core.Value.Keccak
