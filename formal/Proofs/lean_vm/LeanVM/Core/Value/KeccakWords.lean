/-
  LeanVM.Core.Value.KeccakWords

  The words of a `KECCAK` as the bytes they hold: a word that holds `n` bytes, the rate that words `0` to `8` of a
  layout hold, the words a state is written in, and one `KECCAK` as the absorption of the bytes its first nine words add
  to a state.
-/

module

public import LeanVM.Protocol.KeccakAbsorb
public import LeanVM.Facts.KeccakWords
public import LeanVM.Semantics.KeccakBytes
import LeanVM.Protocol.KeccakHash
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

A state is held by thirteen words, word `c` the `KeccakInputLayout.size l c` bytes of its range in the input layout `l`: words `0` to `8`
hold the `136` bytes of the rate (`KeccakInputLayout.Holds`, `KeccakInputLayout.rate`), words `9` to `12` the capacity. `stateWord l S c` is word `c` of the state `S`. Adding a block's nine words to them adds the block's bytes to
the state's rate, in every layout:

* `keccakInput_block`: the input of a `KECCAK` that reads the words `stateWord l S c + blk c` exists exactly when the
  block's words are as the layout says, and is then `xorRate S (l.rate blk)`; with `S` the zero state, whose words are
  zero (`stateWord_zero`), it is a fresh block's;
* `rate_eq_take`: words that hold a block's bytes, each its range's, hold the block;
* `keccakInput_eq_some_iff_stateWord`: words form an input exactly when they are the words `stateWord` of it.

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

/-- **The bytes a word holds determine it.** -/
theorem WordHolds.ext {n : ℕ} {x y : E} (hx : WordHolds n x) (hy : WordHolds n y)
    (h : firstBytes n x = firstBytes n y) : x = y := by
  refine E.eq_of_bytes fun j _ ↦ congrArg (fun l : List UInt8 ↦ l.getD j 0) ?_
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

/-- **The word that holds `[a, b)` holds `b - a` bytes.** -/
theorem wordHolds_wordOfBytes (bs : List UInt8) (a b : ℕ) : WordHolds (b - a) (wordOfBytes bs a b) := by
  refine List.ext_getD 0 (by simp) fun k hk ↦ ?_
  simp only [List.length_drop, length_eToBytes] at hk
  rw [List.getD_drop, getD_toBytes_wordOfBytes _ _ _ (by omega), ite_eq_right (by omega), List.getD_eq_getElem?_getD,
    List.getElem?_replicate]
  split <;> rfl

/-- **The bytes the word of `[a, b)` holds are `[a, b)`.** -/
theorem firstBytes_wordOfBytes {bs : List UInt8} {a b : ℕ} (hb : b ≤ bs.length) (hab : b - a ≤ 24) :
    firstBytes (b - a) (wordOfBytes bs a b) = (bs.take b).drop a := by
  refine List.ext_getD 0 (by rw [length_firstBytes hab]; simp; omega) fun k hk ↦ ?_
  rw [length_firstBytes hab] at hk
  have h := getD_toBytes_wordOfBytes bs a b (j := k) (by omega)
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

theorem wordHolds_sixteen_iff {x : E} : WordHolds 16 x ↔ x.limb 2 = 0 := by
  rw [WordHolds, E.toBytes, List.drop_left' (by simp)]
  exact ⟨fun h ↦ kBytes_injective h, fun h ↦ by rw [h]; rfl⟩

theorem wordHolds_eight_iff {x : E} : WordHolds 8 x ↔ x.limb 2 = 0 ∧ x.limb 1 = 0 := by
  rw [WordHolds, E.toBytes, List.append_assoc, List.drop_left' (by simp),
    show List.replicate (24 - 8) (0 : UInt8) = K.toBytes 0 ++ K.toBytes 0 from rfl]
  exact ⟨fun h ↦ have h := List.append_inj h (by simp); ⟨kBytes_injective h.2, kBytes_injective h.1⟩,
    fun h ↦ by rw [h.1, h.2]⟩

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
  simp [stateBytes_eq_flatMap_lane, wordBytes]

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
    littleEndianLane (stateBytes S) i = Keccak.lane S i := by
  rw [stateBytes_eq_flatMap_lane, littleEndianLane_flatMap (Keccak.lane S) hi]

/-! ## The thirteen words of a layout -/

/-- **Words `0` to `8` are as a layout says**: each holds the bytes of its range. -/
def _root_.LeanVM.Semantics.KeccakInputLayout.Holds (l : KeccakInputLayout) (w : Fin 9 → E) : Prop :=
  ∀ c : Fin 9, WordHolds (l.size c) (w c)

/-- **The rate that words `0` to `8` hold**: the bytes each holds, one word after the other. -/
def _root_.LeanVM.Semantics.KeccakInputLayout.rate (l : KeccakInputLayout) (w : Fin 9 → E) : List UInt8 :=
  (List.finRange 9).flatMap fun (c : Fin 9) ↦ firstBytes (l.size c) (w c)

/-- **The thirteen words are as a layout says**: `keccakInput`'s checks. -/
def ReadsHold (l : KeccakInputLayout) (cells : Fin 13 → E) : Prop := ∀ c : Fin 13, WordHolds (l.size c) (cells c)

/-- The bytes that thirteen words hold in a layout. -/
def bytesOfWords (l : KeccakInputLayout) (cells : Fin 13 → E) : List UInt8 :=
  (List.finRange 13).flatMap fun (c : Fin 13) ↦ firstBytes (l.size c) (cells c)

/-- The state that thirteen words hold in the input layout `l` (`keccakInput`). -/
def stateOfWords (l : KeccakInputLayout) (cells : Fin 13 → E) : KeccakState :=
  Vector.ofFn fun i ↦ littleEndianLane (bytesOfWords l cells) i

theorem size_le (l : KeccakInputLayout) {c : ℕ} (hc : c < 13) : l.size c ≤ 24 := by
  have := l.range_le c hc
  unfold KeccakInputLayout.size
  omega

/-- **A `KECCAK`'s input** exists when its words are as its layout says, and is the state they hold. -/
theorem keccakInput_eq_some_iff {l : KeccakInputLayout} {cells : Fin 13 → E} {input : KeccakState} :
    keccakInput l cells = some input ↔ ReadsHold l cells ∧ input = stateOfWords l cells := by
  have checks : (∀ c : Fin 13, (((cells c).toBytes.drop ((l.range c).2 - (l.range c).1)).all (· == 0)) = true) ↔
      ReadsHold l cells := by
    refine forall_congr' fun c ↦ ?_
    rw [WordHolds, List.eq_replicate_iff]
    simp [KeccakInputLayout.size]
  unfold keccakInput
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  constructor
  · rintro ⟨_, h, rfl⟩
    refine ⟨checks.mp ?_, rfl⟩
    unfold guard at h
    split at h
    · assumption
    · exact absurd h (by simp)
  · rintro ⟨h, rfl⟩
    exact ⟨(), ite_eq_left (checks.mpr h), rfl⟩

/-! ### The bytes of the ranges -/

private theorem length_flatMap_size (l : KeccakInputLayout) {n : ℕ} (hn : n ≤ 13) (w : Fin n → E) :
    ((List.finRange n).flatMap fun (c : Fin n) ↦ firstBytes (l.size c) (w c)).length = (l.sizes.take n).sum := by
  have hs : ∀ l : KeccakInputLayout, ∀ n ≤ 13, (l.sizes.take n).sum ≤ 200 := by decide
  have h := congrArg List.length (flatMap_wordRun l.sizes (List.replicate 200 ()) n)
  rw [List.length_take, List.length_replicate, Nat.min_eq_left (hs l n hn)] at h
  rw [← h, ← List.map_coe_finRange_eq_range, List.flatMap_map, List.length_flatMap, List.length_flatMap]
  refine congrArg List.sum (List.map_congr_left fun c _ ↦ ?_)
  have := l.range_le c (c.isLt.trans_le hn)
  rw [length_firstBytes (size_le l (c.isLt.trans_le hn)), List.length_drop, List.length_take, List.length_replicate]
  show _ = min (l.range c).2 200 - (l.range c).1
  unfold KeccakInputLayout.size
  omega

@[simp] theorem length_rate (l : KeccakInputLayout) (w : Fin 9 → E) : (l.rate w).length = 136 :=
  (length_flatMap_size l (by decide) w).trans l.sum_sizes.1

@[simp] theorem length_bytesOfWords (l : KeccakInputLayout) (cells : Fin 13 → E) : (bytesOfWords l cells).length = 200 :=
  (length_flatMap_size l le_rfl cells).trans l.sum_sizes.2

/-- **Words that hold a block's bytes, each its range's, hold the block's rate.** -/
theorem rate_eq_take {l : KeccakInputLayout} {w : Fin 9 → E} {bs : List UInt8}
    (hw : ∀ c : Fin 9, firstBytes (l.size c) (w c) = (bs.take (l.range c).2).drop (l.range c).1) :
    l.rate w = bs.take 136 := by
  rw [← l.sum_sizes.1, ← flatMap_wordRun, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  exact List.flatMap_congr fun c _ ↦ hw c

/-- **A state's words hold its bytes.** -/
theorem bytesOfWords_stateWord (l : KeccakInputLayout) (S : KeccakState) :
    bytesOfWords l (fun c ↦ stateWord l S c) = stateBytes S := by
  have h := flatMap_wordRun l.sizes (stateBytes S) 13
  rw [l.sum_sizes.2, List.take_of_length_le (by simp), ← List.map_coe_finRange_eq_range, List.flatMap_map] at h
  rw [← h]
  exact List.flatMap_congr fun c _ ↦
    firstBytes_wordOfBytes ((l.range_le c c.isLt).2.2.1.trans (by simp)) (size_le l c.isLt)

theorem stateOfWords_stateWord (l : KeccakInputLayout) (S : KeccakState) : stateOfWords l (fun c ↦ stateWord l S c) = S := by
  apply Vector.ext
  intro i hi
  rw [stateOfWords, bytesOfWords_stateWord, Vector.getElem_ofFn, littleEndianLane_stateBytes S hi]
  simp [Keccak.lane, Array.getD_eq_getD_getElem?, hi]

/-- The bytes of the state that thirteen words hold are the words'. -/
theorem stateBytes_stateOfWords (l : KeccakInputLayout) (cells : Fin 13 → E) :
    stateBytes (stateOfWords l cells) = bytesOfWords l cells := by
  refine List.ext_getD 0 (by simp) fun p hp ↦ ?_
  have hp : p < 200 := by simpa using hp
  rw [getD_stateBytes _ hp, stateOfWords, Keccak.lane, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem (by simp; omega), Option.getD_some, Vector.getElem_toArray, Vector.getElem_ofFn,
    byteOf_littleEndianLane_at _ _ (by omega), Nat.div_add_mod]

/-- Runs of one length each, one after the other, are determined by their concatenation. -/
private theorem flatMap_inj_on {ι α : Type} {f g : ι → List α} : ∀ {cs : List ι}, (∀ c, (f c).length = (g c).length) →
    cs.flatMap f = cs.flatMap g → ∀ c ∈ cs, f c = g c
  | [], _, _, _, hc => absurd hc List.not_mem_nil
  | a :: cs, hl, h, c, hc => by
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨ha, h⟩ := List.append_inj h (hl a)
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ha
    · exact flatMap_inj_on hl h c hc

/-- **Words form an input exactly when they are its words** (`stateWord`). -/
theorem keccakInput_eq_some_iff_stateWord {l : KeccakInputLayout} {cells : Fin 13 → E} {input : KeccakState} :
    keccakInput l cells = some input ↔ ∀ c, cells c = stateWord l input c := by
  have hS : ∀ c : Fin 13, WordHolds (l.size c) (stateWord l input c) := fun _ ↦ wordHolds_wordOfBytes _ _ _
  rw [keccakInput_eq_some_iff]
  constructor
  · rintro ⟨h, rfl⟩ c
    refine (h c).ext (hS c) (flatMap_inj_on (cs := List.finRange 13) (f := fun c : Fin 13 ↦ firstBytes (l.size c) (cells c))
      (g := fun c : Fin 13 ↦ firstBytes (l.size c) (stateWord l (stateOfWords l cells) c)) (fun c ↦ ?_) ?_ c
      (List.mem_finRange c))
    · rw [length_firstBytes (size_le l c.isLt), length_firstBytes (size_le l c.isLt)]
    · exact (stateBytes_stateOfWords l cells).symm.trans (bytesOfWords_stateWord l _).symm
  · intro h
    obtain rfl : cells = fun c : Fin 13 ↦ stateWord l input c := funext h
    exact ⟨hS, (stateOfWords_stateWord l input).symm⟩

/-- **Words `0` to `8` of a state plus a block's nine words**, and its words `9` to `12`: they are as the layout says
exactly when the block's are, and hold the state with the block's bytes XORed into its rate. -/
theorem stateOfWords_block {l : KeccakInputLayout} {S : KeccakState} {blk : Fin 9 → E} {I : Fin 13 → E}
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
      have key : ∀ cs : List (Fin 13), (cs.flatMap fun (c : Fin 13) ↦ firstBytes (l.size c) (I c)) =
          List.zipWith (· ^^^ ·) (cs.flatMap fun (c : Fin 13) ↦ firstBytes (l.size c) (stateWord l S c))
            (cs.flatMap fun (c : Fin 13) ↦ firstBytes (l.size c) (B c)) := by
        intro cs
        induction cs with
        | nil => rfl
        | cons c cs ih =>
          simp only [List.flatMap_cons]
          rw [ih, hI, firstBytes_add, List.zipWith_append (by
            rw [length_firstBytes (size_le l c.isLt), length_firstBytes (size_le l c.isLt)])]
      rw [bytesOfWords, key, ← bytesOfWords, bytesOfWords_stateWord, ← bytesOfWords]
    have hB : bytesOfWords l B = l.rate blk ++ List.replicate 64 0 := by
      have hz : ∀ k : Fin 4, firstBytes (l.size (9 + k.val)) 0 = List.replicate 16 0 := by
        have : ∀ k : Fin 4, l.size (9 + k.val) = 16 := fun k ↦ by
          rw [KeccakInputLayout.size, l.range_last _ (by omega) (by omega)]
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
theorem keccakInput_block {l : KeccakInputLayout} {S : KeccakState} {blk : Fin 9 → E} {I : Fin 13 → E}
    (hI : ∀ c : Fin 13, I c = stateWord l S c + if h : c.val < 9 then blk ⟨c.val, h⟩ else 0) {input : KeccakState} :
    keccakInput l I = some input ↔ l.Holds blk ∧ input = xorRate S (l.rate blk) := by
  rw [keccakInput_eq_some_iff, (stateOfWords_block hI).1, (stateOfWords_block hI).2]

/-- The zero state's words are zero, in every layout. -/
theorem stateWord_zero (l : KeccakInputLayout) (c : ℕ) : stateWord l zeroState c = 0 := by
  have hz : ∀ i, Keccak.lane zeroState i = 0 := by
    intro i
    simp only [Keccak.lane, zeroState, Vector.toArray_replicate, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> rfl
  have hb : stateBytes zeroState = List.replicate 200 0 := by
    simp only [stateBytes_eq_flatMap_lane, hz]
    decide
  have hr : ∀ n k : ℕ, (List.replicate n (0 : UInt8)).getD k 0 = 0 := fun n k ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  refine E.eq_of_bytes fun k hk ↦ ?_
  rw [stateWord, hb, getD_toBytes_wordOfBytes _ _ _ hk, hr, ite_self, show E.toBytes 0 = List.replicate 24 0 from rfl, hr]

/-- **The state written** in an output layout `o < 8` is its thirteen words. -/
theorem getD_keccakWritten_asInput (o : KeccakInputLayout) (O : KeccakState) (c : Fin 13) :
    (keccakWritten (.asInput o) O).getD c 0 = stateWord o O c := by
  rw [keccakWritten, KeccakOutputLayout.ranges_asInput, List.map_map, List.getD_map_range _ c.isLt]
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
