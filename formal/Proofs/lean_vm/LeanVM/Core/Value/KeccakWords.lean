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

The nine message words of a `KECCAK` hold the `136` bytes of the rate in a layout, word `c` the `KeccakLayout.size l c`
bytes of its range (`holds_iff`, `rate_eq`, `word_eq`). The even and odd layouts, of `16`-byte cells, are
`KeccakLayout.lean`'s.

A state is written in a layout as the thirteen words `stateWord l S`. Adding a block's nine words to them adds the
block's bytes to the state's rate, in every layout:

* `keccakInput_block`: the input of a `KECCAK` that reads the words `stateWord l S c + blk c` exists exactly when the
  block's words are as the layout says, and is then `xorRate S (l.rate blk)`; with `S` the zero state, whose words are
  zero (`stateWord_zero`), it is a fresh block's;
* `rate_word`, `holds_word`: the words that hold a block's bytes, `KeccakLayout.word`, are as the layout says and hold
  them.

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

/-- A word that holds no byte is zero. -/
theorem wordHolds_zero_iff {x : E} : WordHolds 0 x ↔ x = 0 := by
  refine ⟨fun h ↦ WordHolds.ext h (by decide) rfl, ?_⟩
  rintro rfl
  decide

/-! ### The word that holds given bytes -/

/-- The bytes of the lane that eight bytes make, zero past the end of the list. -/
theorem wordBytes_littleEndianLane (bs : List UInt8) :
    wordBytes (littleEndianLane bs 0) = (List.range 8).map (bs.getD · 0) := by
  rw [wordBytes_eq_map]
  exact List.map_congr_left fun k hk ↦ byteOf_littleEndianLane bs (List.mem_range.mp hk)

theorem getD_kToBytes_limbOfBytes (bs : List UInt8) (a b : ℕ) {k : ℕ} (hk : k < 8) :
    (K.toBytes (limbOfBytes bs a b)).getD k 0 = if a + k < b then bs.getD (a + k) 0 else 0 := by
  rw [limbOfBytes, K.toBytes, show (K.ofLane _).lane = _ from rfl, wordBytes_littleEndianLane,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  simp only [Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_take]
  split <;> rfl

/-- **Byte `k` of the word that holds `[a, b)` of `bs`.** -/
theorem getD_wordOfBytes (bs : List UInt8) (a b : ℕ) {k : ℕ} (hk : k < 24) :
    (E.toBytes (wordOfBytes bs a b)).getD k 0 = if a + k < b then bs.getD (a + k) 0 else 0 := by
  have hl := length_kToBytes
  rw [E.toBytes, wordOfBytes]
  simp only [ofLimbs_limb0, ofLimbs_limb1, ofLimbs_limb2]
  by_cases h1 : k < 8
  · rw [List.append_assoc, List.getD_append _ _ _ _ (by rwa [hl]), getD_kToBytes_limbOfBytes _ _ _ h1]
  by_cases h2 : k < 16
  · rw [List.getD_append _ _ _ _ (by rw [List.length_append, hl, hl]; omega),
      List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl, getD_kToBytes_limbOfBytes _ _ _ (by omega),
      show a + 8 + (k - 8) = a + k by omega]
  · rw [List.getD_append_right _ _ _ _ (by rw [List.length_append, hl, hl]; omega), List.length_append, hl, hl,
      getD_kToBytes_limbOfBytes _ _ _ (by omega), show a + 16 + (k - (8 + 8)) = a + k by omega]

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
  simp only [wordOfBytes, limbOfBytes, List.take_take, min_eq_left h]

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

/-! ## The nine message words of a layout -/

/-- The number of bytes message word `c` holds in a layout. -/
def _root_.LeanVM.Semantics.KeccakLayout.size (l : KeccakLayout) (c : ℕ) : ℕ := (l.range c).2 - (l.range c).1

/-- A word's range is within the rate, and at most `20` bytes. -/
theorem range_bounds (l : KeccakLayout) :
    ∀ c < 9, (l.range c).1 ≤ (l.range c).2 ∧ (l.range c).2 ≤ 136 ∧ l.size c ≤ 20 := by
  cases l with
  | packed p => revert p; decide
  | _ => decide

theorem size_le (l : KeccakLayout) (c : Fin 9) : l.size c ≤ 24 := (range_bounds l c c.isLt).2.2.trans (by decide)

/-- **The words are as a layout says** when each holds the bytes of its range. -/
theorem holds_iff {l : KeccakLayout} {w : Fin 9 → E} :
    l.holds w = true ↔ ∀ c : Fin 9, WordHolds (l.size c) (w c) := by
  simp only [KeccakLayout.holds, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
  refine forall_congr' fun c ↦ ?_
  rw [WordHolds, List.eq_replicate_iff]
  exact ⟨fun h ↦ ⟨by simp, h⟩, fun h ↦ h.2⟩

/-- **The rate that nine words hold**: the bytes each holds, one word after the other. -/
theorem rate_eq (l : KeccakLayout) (w : Fin 9 → E) :
    l.rate w = (List.finRange 9).flatMap fun c ↦ firstBytes (l.size c) (w c) := rfl

/-- **The word of a layout** holds the bytes of its range. -/
theorem word_eq (l : KeccakLayout) (bs : List UInt8) (c : ℕ) :
    l.word bs c = wordOfBytes bs (l.range c).1 (l.range c).2 := rfl

/-- The ranges of the nine words are the rate's bytes, each once and in order. -/
theorem flatMap_ranges {α : Type} (l : KeccakLayout) (f : ℕ → α) :
    ((List.finRange 9).flatMap fun c ↦ (List.range' (l.range c).1 (l.size c)).map f) = (List.range 136).map f := by
  have h : ((List.finRange 9).flatMap fun c ↦ List.range' (l.range c).1 (l.size c)) = List.range 136 := by
    cases l with
    | packed p => revert p; decide
    | _ => decide
  rw [← h, List.map_flatMap]

@[simp] theorem length_rate (l : KeccakLayout) (w : Fin 9 → E) : (l.rate w).length = 136 := by
  have h := congrArg List.length (flatMap_ranges l fun _ ↦ ())
  rw [List.length_map, List.length_range] at h
  rw [← h, rate_eq, List.length_flatMap, List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun c _ ↦ by simp [length_firstBytes (size_le l c)])

/-- **The rate of a sum of words** is the `XOR` of the rates. -/
theorem rate_add (l : KeccakLayout) (v w : Fin 9 → E) :
    l.rate (fun c ↦ v c + w c) = List.zipWith (· ^^^ ·) (l.rate v) (l.rate w) := by
  have key : ∀ cs : List (Fin 9), (cs.flatMap fun c ↦ firstBytes (l.size c) (v c + w c)) =
      List.zipWith (· ^^^ ·) (cs.flatMap fun c ↦ firstBytes (l.size c) (v c))
        (cs.flatMap fun c ↦ firstBytes (l.size c) (w c)) := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.flatMap_cons]
      rw [ih, firstBytes_add,
        List.zipWith_append (by rw [length_firstBytes (size_le l c), length_firstBytes (size_le l c)])]
  exact key _

/-- **Words that hold a block's bytes, each its range's, hold the block's rate.** -/
theorem rate_eq_take {l : KeccakLayout} {w : Fin 9 → E} {bs : List UInt8} (hbs : 136 ≤ bs.length)
    (hw : ∀ c : Fin 9, firstBytes (l.size c) (w c) = (bs.take (l.range c).2).drop (l.range c).1) :
    l.rate w = bs.take 136 := by
  have hr : bs.take 136 = (List.range 136).map (bs.getD · 0) := by
    refine List.ext_getD 0 (by simp [hbs]) fun k hk ↦ ?_
    have hk : k < 136 := by simp at hk; omega
    simp [List.getD_eq_getElem?_getD, hk]
  rw [hr, ← flatMap_ranges l, rate_eq]
  refine List.flatMap_congr fun c _ ↦ ?_
  have hb := range_bounds l c c.isLt
  rw [hw]
  refine List.ext_getD 0 (by simp [KeccakLayout.size]; omega) fun k hk ↦ ?_
  have hk : (l.range c).1 + k < (l.range c).2 := by simp at hk; omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hk, show k < l.size c by simp only [KeccakLayout.size]; omega]

/-- **The words of a layout hold the bytes they are made of.** -/
theorem rate_word (l : KeccakLayout) {bs : List UInt8} (h : 136 ≤ bs.length) :
    l.rate (fun c ↦ l.word bs c.val) = bs.take 136 :=
  rate_eq_take h fun c ↦ firstBytes_wordOfBytes ((range_bounds l c c.isLt).2.1.trans h) (size_le l c)

/-- **The words of a layout are as it says.** -/
theorem holds_word (l : KeccakLayout) (bs : List UInt8) : l.holds (fun c ↦ l.word bs c.val) = true :=
  holds_iff.mpr fun _ ↦ wordHolds_wordOfBytes _ _ _

/-- Words added to words that are as the layout says are so exactly when their sums are. -/
theorem holds_add {l : KeccakLayout} {v w : Fin 9 → E} (hv : l.holds v = true) :
    l.holds (fun c ↦ v c + w c) = true ↔ l.holds w = true := by
  rw [holds_iff] at hv
  rw [holds_iff, holds_iff]
  refine forall_congr' fun c ↦ ⟨fun h ↦ ?_, (hv c).add⟩
  have := (hv c).add h
  rwa [← add_assoc, CharTwo.add_self_eq_zero, zero_add] at this

/-! ## A `KECCAK`'s input -/

/-- The nine message words among a `KECCAK`'s thirteen read words. -/
def messageWords (cells : Fin 13 → E) (c : Fin 9) : E := cells (c.castLE (by decide))

/-- **The thirteen words are as a layout says**: `keccakInput`'s checks. -/
def ReadsHold (l : KeccakLayout) (cells : Fin 13 → E) : Prop :=
  l.holds (messageWords cells) = true ∧ ∀ k : Fin 4, (cells (Fin.natAdd 9 k)).limb 2 = 0

/-- The state that thirteen words hold, their message words in the layout `l` (`keccakInput`). -/
def stateOfWords (l : KeccakLayout) (cells : Fin 13 → E) : KeccakState :=
  Vector.ofFn fun i : Fin 25 ↦
    if i.val < 17 then littleEndianLane (l.rate (messageWords cells)) i.val
    else ((cells (Fin.natAdd 9 (Fin.ofNat 4 ((i.val - 17) / 2)))).limb (if i.val % 2 = 1 then 0 else 1)).lane

/-- **A `KECCAK`'s input** exists when its words are as its layout says, and is the state they hold. -/
theorem keccakInput_eq_some_iff {l : KeccakLayout} {cells : Fin 13 → E} {input : KeccakState} :
    keccakInput l cells = some input ↔ ReadsHold l cells ∧ input = stateOfWords l cells := by
  unfold keccakInput
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  constructor
  · rintro ⟨_, h, rfl⟩
    refine ⟨?_, rfl⟩
    unfold guard at h
    split at h
    · assumption
    · exact absurd h (by simp)
  · rintro ⟨h, rfl⟩
    exact ⟨(), ite_eq_left h, rfl⟩

/-- **The thirteen words a state is written in**, its rate in the layout `l`: word `c < 9` the layout's, then the
four capacity words. -/
def stateWord (l : KeccakLayout) (S : KeccakState) (c : ℕ) : E :=
  if c < 9 then l.word (stateBytes S) c else capacityWord S (c - 9)

/-- **The words a `KECCAK` writes of a state** are the thirteen of its output layout. -/
theorem getD_keccakWritten_state (o : KeccakOutLayout) (O : KeccakState) (c : Fin 13) :
    (keccakWritten (.state o) O).getD c 0 = stateWord o.layout O c := by
  rw [keccakWritten, stateWord]
  split
  · rename_i h
    rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_map_range _ h]
  · rename_i h
    rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_map, List.length_range,
      List.getD_map_range _ (by omega)]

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

/-- **The words of a state plus a block's nine words**: they are as the layout says exactly when the block's are, and
hold the state with the block's bytes XORed into its rate. -/
theorem stateOfWords_block {l : KeccakLayout} {S : KeccakState} {blk : Fin 9 → E} {I : Fin 13 → E}
    (hI : ∀ c : Fin 13, I c = stateWord l S c + if h : c.val < 9 then blk ⟨c.val, h⟩ else 0) :
    (ReadsHold l I ↔ l.holds blk = true) ∧ stateOfWords l I = xorRate S (l.rate blk) := by
  have hm : messageWords I = fun c ↦ l.word (stateBytes S) c.val + blk c := by
    funext c
    have := hI (c.castLE (by decide))
    simpa [messageWords, stateWord] using this
  have hc : ∀ k : Fin 4, I (Fin.natAdd 9 k) = capacityWord S k := by
    intro k
    simp [hI, stateWord]
  constructor
  · rw [ReadsHold, hm, holds_add (holds_word l _)]
    exact and_iff_left fun k ↦ by rw [hc]; rfl
  · apply Vector.ext
    intro i hi
    simp only [stateOfWords, xorRate, Vector.getElem_ofFn]
    split
    · rename_i h17
      rw [hm, rate_add, littleEndianLane_zipWith_xor (by simp), rate_word l (by simp),
        ← littleEndianLane_stateBytes S hi]
      congr 1
      refine littleEndianLane_congr fun k hk ↦ ?_
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take, show 8 * i + k < 136 by omega, ↓reduceIte]
    · rename_i h17
      rw [hc]
      have hk : ((Fin.ofNat 4 ((i - 17) / 2) : Fin 4) : ℕ) = (i - 17) / 2 := Nat.mod_eq_of_lt (by omega)
      rw [hk, capacityWord]
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · rw [ite_eq_right (by omega), ofLimbs_limb1, show 18 + 2 * ((i - 17) / 2) = i by omega]
      · rw [ite_eq_left h, ofLimbs_limb0, show 17 + 2 * ((i - 17) / 2) = i by omega]

/-- **A `KECCAK` absorbs a block**: one that reads the words of `S`, in its layout, plus the block's nine words, has
an input exactly when the block's words are as the layout says: `S` with their bytes XORed into its rate. -/
theorem keccakInput_block {l : KeccakLayout} {S : KeccakState} {blk : Fin 9 → E} {I : Fin 13 → E}
    (hI : ∀ c : Fin 13, I c = stateWord l S c + if h : c.val < 9 then blk ⟨c.val, h⟩ else 0) {input : KeccakState} :
    keccakInput l I = some input ↔ l.holds blk = true ∧ input = xorRate S (l.rate blk) := by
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
  have hl : ∀ a b, limbOfBytes (List.replicate 200 0) a b = 0 := fun a b ↦
    kToBytes_inj (List.ext_getD 0 (by simp) fun k hk ↦ by
      rw [length_kToBytes] at hk
      rw [getD_kToBytes_limbOfBytes _ _ _ hk, hr, ite_self, show K.toBytes 0 = List.replicate 8 0 from rfl, hr])
  rw [stateWord]
  split
  · rw [hb, word_eq, wordOfBytes, hl, hl, hl]
    rfl
  · rw [capacityWord, hz, hz]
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
