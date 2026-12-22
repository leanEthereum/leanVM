/-
  LeanVM.Protocol.Pcs.Shake

  A sponge of rate `136` with any domain suffix is an absorption of whole blocks of padded data,
  over any permutation: Keccak-256 and SHAKE256-320. SHAKE256-320 of whole words, by lanes.
-/

module

public import Spec.Schemes.LeanPcsVerifier
import LeanVM.Facts.Lanes
import LeanVM.Protocol.KeccakHash
import LeanVM.ToMathlib.List
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# SHAKE256-320 as a chain of permutations

Keccak-256 (`keccak256With`) and SHAKE256-320 (`LeanPcs.shake256_320With`) are one sponge, apart
from the byte that follows the message: `0x01` or `0x1F` (`padBlockWith`, `absorbPadWith`).

* **`absorbPadWith_eq_absorbChunksWith`**: the sponge with a suffix is `absorbChunksWith`, whole
  blocks of `136` bytes absorbed with no padding, of the padded message (`padBytesWith`);
  `keccak256With_eq_absorbChunksWith` and `LeanPcs.shake256_320With_eq_absorbChunksWith` are its
  two instances.
* The padded message, a byte at a time (`getD_padBytesWith`), its length (`length_padBytesWith`),
  after a prefix of whole blocks (`padBytesWith_append`), and written out where two bytes are left
  in the last block (`padBlockWith_of_lt`).
* By lanes: a message of whole 64-bit words is absorbed seventeen lanes at a time
  (`absorbLanesWith`, `absorbChunksWith_flatMap_wordBytes`; its last block apart,
  `absorbLanesWith_succ_last`, the blocks before it reading the lanes before it,
  `absorbLanesWith_append_of_le`). SHAKE's padded message of words `ws` is the lanes
  `LeanPcs.shakePadLanes ws` (**`LeanPcs.shake256_320With_words`**), and Keccak-256's of words and a
  counter byte `0` or `1` the words then `counterPadLanes` (**`keccak256With_words_counter`**).
* leanPCS's two shapes: a node, one permutation of `LeanPcs.pairBlock` (`LeanPcs.hashPairWith_eq`),
  and a leaf (`LeanPcs.hashLeafWith_eq`), four permutations for `64` words and six for `96`
  (`LeanPcs.hashLeafWith_of_length_64`, `LeanPcs.hashLeafWith_of_length_96`).
-/

@[expose] public section

namespace LeanVM.Protocol.KeccakHash

open LeanVM.Parameters LeanVM.Semantics

/-! ## The padding with a suffix -/

/-- The last block of a sponge whose message is followed by the byte `suffix`: the remaining `0`
to `135` bytes, `suffix` after them, zeros, and `padLast` XORed into the last byte. Keccak-256's
`padBlock` is at `padFirst`, SHAKE256's at `0x1F`. -/
def padBlockWith (suffix : UInt8) (remainingBytes : List UInt8) : List UInt8 :=
  ((remainingBytes ++ List.replicate (rate - remainingBytes.length) 0).modify
      remainingBytes.length (· ^^^ suffix)).modify (rate - 1) (· ^^^ padLast)

theorem padBlock_eq_padBlockWith (remainingBytes : List UInt8) :
    padBlock remainingBytes = padBlockWith padFirst remainingBytes := rfl

/-- The padded message a sponge with the suffix absorbs: its whole blocks, then the padded last
block. -/
def padBytesWith (suffix : UInt8) (data : List UInt8) : List UInt8 :=
  data.take (rate * (data.length / rate)) ++
    padBlockWith suffix (data.drop (rate * (data.length / rate)))

private theorem getD_of_length_le {l : List UInt8} {j : ℕ} (h : l.length ≤ j) : l.getD j 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

private theorem getD_append_left {l l' : List UInt8} {j : ℕ} (h : j < l.length) :
    (l ++ l').getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem getD_append_right {l l' : List UInt8} {j : ℕ} (h : l.length ≤ j) :
    (l ++ l').getD j 0 = l'.getD (j - l.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- Byte `i` of the padded last block: the remaining bytes', the suffix after them, `0x80` at the
end. -/
theorem getD_padBlockWith (suffix : UInt8) (rest : List UInt8) (hr : rest.length < rate) {i : ℕ}
    (hi : i < rate) :
    (padBlockWith suffix rest).getD i 0 =
      rest.getD i 0 ^^^ (if i = rest.length then suffix else 0) ^^^
        (if i = rate - 1 then padLast else 0) := by
  have hbase : (rest ++ List.replicate (rate - rest.length) 0)[i]? = some (rest.getD i 0) := by
    by_cases h : i < rest.length
    · rw [List.getElem?_append_left h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
      rfl
    · rw [List.getElem?_append_right (by omega), List.getElem?_replicate,
        ite_eq_left (by omega), getD_of_length_le (by omega)]
  simp only [padBlockWith, List.getD_eq_getElem?_getD (l := List.modify _ _ _),
    List.getElem?_modify, hbase, Option.map_eq_map, Option.map_some, Option.getD_some]
  have e1 : i = rest.length ↔ rest.length = i := eq_comm
  have e2 : i = rate - 1 ↔ rate - 1 = i := eq_comm
  simp only [e1, e2]
  by_cases h1 : rest.length = i <;> by_cases h2 : rate - 1 = i <;> simp [h1, h2]

theorem length_padBlockWith (suffix : UInt8) (rest : List UInt8) (hr : rest.length ≤ rate) :
    (padBlockWith suffix rest).length = rate := by
  simp [padBlockWith]; omega

/-- Lists of equal length agreeing at every index are equal. -/
private theorem ext_getD {l l' : List UInt8} (hl : l.length = l'.length)
    (h : ∀ j < l.length, l.getD j 0 = l'.getD j 0) : l = l' := by
  apply List.ext_getElem hl
  intro j h1 h2
  have := h j h1
  rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some, Option.getD_some] at this

/-- **The padded last block written out**, where at least two bytes are left: the remaining bytes,
the suffix, zeros, `0x80`. -/
theorem padBlockWith_of_lt (suffix : UInt8) (rest : List UInt8) (hr : rest.length + 2 ≤ rate) :
    padBlockWith suffix rest =
      rest ++ suffix :: (List.replicate (rate - 2 - rest.length) 0 ++ [padLast]) := by
  apply ext_getD
  · rw [length_padBlockWith _ _ (by omega)]
    simp only [List.length_append, List.length_cons, List.length_replicate, List.length_nil]
    omega
  · intro j hj
    rw [length_padBlockWith _ _ (by omega)] at hj
    rw [getD_padBlockWith _ _ (by omega) hj]
    by_cases h1 : j < rest.length
    · rw [getD_append_left h1, ite_eq_right (by omega), ite_eq_right (by omega)]
      simp
    · rw [getD_append_right (by omega), getD_of_length_le (l := rest) (by omega)]
      by_cases h2 : j = rest.length
      · subst h2
        rw [ite_eq_left rfl, ite_eq_right (by omega), Nat.sub_self]
        simp
      · obtain ⟨k, hk⟩ : ∃ k, j - rest.length = k + 1 := ⟨j - rest.length - 1, by omega⟩
        rw [ite_eq_right h2, hk, List.getD_cons_succ]
        by_cases h3 : j = rate - 1
        · rw [ite_eq_left h3, getD_append_right (by simp; omega)]
          simp only [List.length_replicate, show k - (rate - 2 - rest.length) = 0 by omega,
            List.getD_cons_zero]
          simp
        · rw [ite_eq_right h3, getD_append_left (by simp; omega), List.getD_eq_getElem?_getD,
            List.getElem?_replicate, ite_eq_left (by omega)]
          simp

/-- Byte `j` of the padded message: the message's, the suffix at its length, `0x80` at the end. -/
theorem getD_padBytesWith (suffix : UInt8) (data : List UInt8) {j : ℕ}
    (hj : j < rate * (data.length / rate + 1)) :
    (padBytesWith suffix data).getD j 0 =
      data.getD j 0 ^^^ (if j = data.length then suffix else 0) ^^^
        (if j = rate * (data.length / rate + 1) - 1 then padLast else 0) := by
  have hq := Nat.mul_div_le data.length rate
  have hq' : data.length < rate * (data.length / rate + 1) := by
    have := Nat.lt_div_mul_add (a := data.length) (b := rate) (by simp [rate])
    simp only [rate] at this ⊢; omega
  rw [padBytesWith]
  by_cases hjq : j < rate * (data.length / rate)
  · rw [getD_append_left (by simp; omega), List.getD_eq_getElem?_getD, List.getElem?_take,
      ite_eq_left hjq, ← List.getD_eq_getElem?_getD,
      ite_eq_right (show ¬ j = data.length by omega),
      ite_eq_right (show ¬ j = rate * (data.length / rate + 1) - 1 by simp only [rate] at *; omega)]
    simp
  · rw [getD_append_right (by simp; omega), List.length_take, min_eq_left (by omega),
      getD_padBlockWith _ _ (by simp only [List.length_drop, rate] at *; omega)
        (by simp only [rate] at *; omega)]
    rw [List.getD_drop, List.length_drop,
      show rate * (data.length / rate) + (j - rate * (data.length / rate)) = j by omega]
    have c1 : j - rate * (data.length / rate) = data.length - rate * (data.length / rate) ↔
        j = data.length := by omega
    have c2 : j - rate * (data.length / rate) = rate - 1 ↔
        j = rate * (data.length / rate + 1) - 1 := by simp only [rate] at *; omega
    simp only [c1, c2]

theorem length_padBytesWith (suffix : UInt8) (data : List UInt8) :
    (padBytesWith suffix data).length = rate * (data.length / rate + 1) := by
  have hq := Nat.mul_div_le data.length rate
  have hr : data.length - rate * (data.length / rate) < rate := by
    have := Nat.lt_div_mul_add (a := data.length) (b := rate) (by simp [rate])
    simp only [rate] at *; omega
  rw [padBytesWith, List.length_append, List.length_take,
    length_padBlockWith _ _ (by simp; omega)]
  simp only [rate] at *; omega

/-- A prefix of whole blocks passes through the padding. -/
theorem padBytesWith_append (suffix : UInt8) (pre data : List UInt8) (n : ℕ)
    (h : pre.length = rate * n) :
    padBytesWith suffix (pre ++ data) = pre ++ padBytesWith suffix data := by
  have hl : (pre ++ data).length / rate = n + data.length / rate := by
    rw [List.length_append, h, Nat.mul_comm, Nat.add_comm,
      Nat.add_mul_div_right _ _ (by simp [rate]), Nat.add_comm]
  rw [padBytesWith, padBytesWith, hl, Nat.mul_add, ← h, List.take_length_add_append,
    List.drop_length_add_append, List.append_assoc]

/-- A message shorter than a block is its one padded block. -/
theorem padBytesWith_of_lt (suffix : UInt8) (data : List UInt8) (h : data.length < rate) :
    padBytesWith suffix data = padBlockWith suffix data := by
  simp [padBytesWith, Nat.div_eq_of_lt h]

/-! ## The sponge with a suffix, over any permutation -/

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- Absorb `data` into `state` with `π`: `wholeBlockCount` whole blocks, then the last block padded
after the byte `suffix`. `absorbWith` is at `padFirst` (`absorbWith_eq_absorbPadWith`). -/
def absorbPadWith (suffix : UInt8) : (wholeBlockCount : ℕ) → KeccakState → List UInt8 →
    m KeccakState
  | 0, state, data => absorbBlockWith π state (padBlockWith suffix data)
  | wholeBlockCount + 1, state, data => do
    let state ← absorbBlockWith π state (data.take rate)
    absorbPadWith suffix wholeBlockCount state (data.drop rate)

theorem absorbWith_eq_absorbPadWith : ∀ (blocks : ℕ) (state : KeccakState) (data : List UInt8),
    absorbWith π blocks state data = absorbPadWith π padFirst blocks state data
  | 0, _, _ => rfl
  | blocks + 1, _, _ => by
    simp only [absorbWith, absorbPadWith, absorbWith_eq_absorbPadWith blocks]

/-- `n` blocks of `136` bytes absorbed into a state with `π`, without padding. -/
def absorbChunksWith : ℕ → KeccakState → List UInt8 → m KeccakState
  | 0, state, _ => pure state
  | n + 1, state, bytes => do
    let state ← absorbBlockWith π state (bytes.take rate)
    absorbChunksWith n state (bytes.drop rate)

/-- A lane below `n` bytes is read within them. -/
theorem littleEndianLane_take {bytes : List UInt8} {i n : ℕ} (h : 8 * i + 8 ≤ n) :
    littleEndianLane (bytes.take n) i = littleEndianLane bytes i := by
  unfold littleEndianLane
  refine List.foldl_ext _ _ _ fun acc k hk ↦ ?_
  have hk := List.mem_range.mp hk
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, show 8 * i + k < n by omega,
    ↓reduceIte]

omit [Monad m] in
/-- A block's absorption reads only its first `136` bytes. -/
theorem absorbBlockWith_take (state : KeccakState) (bytes : List UInt8) :
    absorbBlockWith π state (bytes.take rate) = absorbBlockWith π state bytes := by
  unfold absorbBlockWith
  refine congrArg π (congrArg Vector.ofFn (funext fun i ↦ ?_))
  split
  · rw [littleEndianLane_take (by simp only [rate]; omega)]
  · rfl

/-- **A sponge with a suffix is `absorbChunksWith` of the padded bytes.** -/
theorem absorbPadWith_eq_absorbChunksWith [LawfulMonad m] (suffix : UInt8) :
    ∀ (b : ℕ) (state : KeccakState) (data : List UInt8), rate * b ≤ data.length →
      absorbPadWith π suffix b state data =
        absorbChunksWith π (b + 1) state
          (data.take (rate * b) ++ padBlockWith suffix (data.drop (rate * b)))
  | 0, state, data, _ => by
    simp [absorbPadWith, absorbChunksWith, absorbBlockWith_take]
  | b + 1, state, data, h => by
    have h' : rate ≤ data.length := le_trans (by simp only [rate]; omega) h
    rw [absorbPadWith, absorbChunksWith,
      List.take_append_of_le_length
        (by simp only [List.length_take]; simp only [rate] at h ⊢; omega),
      List.drop_append_of_le_length
        (by simp only [List.length_take]; simp only [rate] at h ⊢; omega),
      List.take_take, List.drop_take]
    have e1 : min rate (rate * (b + 1)) = rate := by simp only [rate]; omega
    have e2 : rate * (b + 1) - rate = rate * b := by simp only [rate]; omega
    have e3 : rate + rate * b = rate * (b + 1) := by ring
    rw [e1, e2]
    refine bind_congr fun state' ↦ ?_
    rw [absorbPadWith_eq_absorbChunksWith suffix b _ _
      (by rw [List.length_drop]; simp only [rate] at h ⊢; omega), List.drop_drop, e3]

/-- **Keccak-256 over `π` is `absorbChunksWith` of the padded message from the zero state.** -/
theorem keccak256With_eq_absorbChunksWith [LawfulMonad m] (data : List UInt8) :
    keccak256With π data =
      (fun state ↦ #v[Keccak.lane state 0, Keccak.lane state 1, Keccak.lane state 2,
          Keccak.lane state 3]) <$>
        absorbChunksWith π (data.length / rate + 1) (Vector.replicate 25 0)
          (padBytesWith padFirst data) := by
  rw [keccak256With, absorbWith_eq_absorbPadWith,
    absorbPadWith_eq_absorbChunksWith π _ _ _ _ (Nat.mul_div_le _ _), map_eq_pure_bind]
  rfl

/-! ## By lanes -/

/-- The bytes of `k` words dropped are the words dropped. -/
theorem drop_flatMap_wordBytes : ∀ (words : List UInt64) (k : ℕ),
    (words.flatMap wordBytes).drop (8 * k) = (words.drop k).flatMap wordBytes
  | _, 0 => rfl
  | [], k + 1 => by simp
  | w :: words, k + 1 => by
    rw [List.flatMap_cons, show 8 * (k + 1) = (wordBytes w).length + 8 * k by
      rw [wordBytes_length]; ring, ← List.drop_drop, List.drop_left, List.drop_succ_cons,
      drop_flatMap_wordBytes words k]

theorem length_flatMap_wordBytes (words : List UInt64) :
    (words.flatMap wordBytes).length = 8 * words.length := by
  induction words with
  | nil => rfl
  | cons w words ih =>
    rw [List.flatMap_cons, List.length_append, ih, wordBytes_length, List.length_cons]
    ring

/-- **Lane `i` of the bytes of words is word `i`**, zero past them. -/
theorem littleEndianLane_flatMap_wordBytes (words : List UInt64) (i : ℕ) :
    littleEndianLane (words.flatMap wordBytes) i = words.getD i 0 := by
  rw [littleEndianLane_eq_drop, drop_flatMap_wordBytes]
  rcases h : words.drop i with _ | ⟨w, rest⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (List.drop_eq_nil_iff.mp h)]
    decide
  · rw [List.flatMap_cons, littleEndianLane_wordBytes_append, List.getD_eq_getElem?_getD,
      ← List.head?_drop, h]
    rfl

/-- Absorb a block given by its lanes with `π`: XOR its first `17` lanes into the rate, then
permute. -/
def absorbLanesBlockWith (state : KeccakState) (block : List UInt64) : m KeccakState :=
  π (Vector.ofFn fun i ↦
    if i.val < 17 then Keccak.lane state i ^^^ block.getD i 0 else Keccak.lane state i)

/-- `n` blocks of `17` lanes absorbed into a state with `π`, without padding: block `k` is the
lanes from `17 k`. -/
def absorbLanesWith : ℕ → KeccakState → List UInt64 → m KeccakState
  | 0, state, _ => pure state
  | n + 1, state, lanes => do
    let state ← absorbLanesBlockWith π state lanes
    absorbLanesWith n state (lanes.drop 17)

omit [Monad m] in
theorem absorbBlockWith_flatMap_wordBytes (state : KeccakState) (words : List UInt64) :
    absorbBlockWith π state (words.flatMap wordBytes) = absorbLanesBlockWith π state words := by
  simp only [absorbBlockWith, absorbLanesBlockWith, littleEndianLane_flatMap_wordBytes]

/-- **Whole blocks of the bytes of words are absorbed by lanes.** -/
theorem absorbChunksWith_flatMap_wordBytes : ∀ (n : ℕ) (state : KeccakState)
    (words : List UInt64),
    absorbChunksWith π n state (words.flatMap wordBytes) = absorbLanesWith π n state words
  | 0, _, _ => rfl
  | n + 1, state, words => by
    rw [absorbChunksWith, absorbLanesWith, absorbBlockWith_take,
      absorbBlockWith_flatMap_wordBytes, show rate = 8 * 17 from rfl, drop_flatMap_wordBytes]
    simp only [absorbChunksWith_flatMap_wordBytes n]

/-- The last of `n + 1` blocks of lanes. -/
theorem absorbLanesWith_succ_last [LawfulMonad m] : ∀ (n : ℕ) (state : KeccakState)
    (lanes : List UInt64),
    absorbLanesWith π (n + 1) state lanes =
      absorbLanesWith π n state lanes >>= fun state ↦
        absorbLanesBlockWith π state (lanes.drop (17 * n))
  | 0, state, lanes => by simp [absorbLanesWith]
  | n + 1, state, lanes => by
    show (absorbLanesBlockWith π state lanes >>= fun s ↦
        absorbLanesWith π (n + 1) s (lanes.drop 17)) =
      (absorbLanesBlockWith π state lanes >>= fun s ↦ absorbLanesWith π n s (lanes.drop 17)) >>=
        fun s ↦ absorbLanesBlockWith π s (lanes.drop (17 * (n + 1)))
    rw [bind_assoc]
    refine bind_congr fun s ↦ ?_
    rw [absorbLanesWith_succ_last n, List.drop_drop, show 17 + 17 * n = 17 * (n + 1) by ring]

omit [Monad m] in
/-- A block reads its first `17` lanes. -/
theorem absorbLanesBlockWith_append (state : KeccakState) (a b : List UInt64)
    (h : 17 ≤ a.length) :
    absorbLanesBlockWith π state (a ++ b) = absorbLanesBlockWith π state a := by
  unfold absorbLanesBlockWith
  refine congrArg π (congrArg Vector.ofFn (funext fun i ↦ ?_))
  split
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]
  · rfl

/-- The first `n` blocks read the first `17 n` lanes. -/
theorem absorbLanesWith_append_of_le : ∀ (n : ℕ) (state : KeccakState) (a b : List UInt64),
    17 * n ≤ a.length → absorbLanesWith π n state (a ++ b) = absorbLanesWith π n state a
  | 0, _, _, _, _ => rfl
  | n + 1, state, a, b, h => by
    show (absorbLanesBlockWith π state (a ++ b) >>= fun s ↦
        absorbLanesWith π n s ((a ++ b).drop 17)) =
      (absorbLanesBlockWith π state a >>= fun s ↦ absorbLanesWith π n s (a.drop 17))
    rw [absorbLanesBlockWith_append π state a b (by omega),
      List.drop_append_of_le_length (by omega)]
    refine bind_congr fun s ↦ ?_
    exact absorbLanesWith_append_of_le n s _ b (by rw [List.length_drop]; omega)

/-! ## Keccak-256 of whole words and a counter byte, by lanes -/

/-- The bytes of zero words are zeros. -/
theorem flatMap_wordBytes_replicate_zero (k : ℕ) :
    (List.replicate k (0 : UInt64)).flatMap wordBytes = List.replicate (8 * k) 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, show wordBytes 0 = List.replicate 8 0 by decide,
      List.replicate_append_replicate]
    congr 1
    ring

/-- The lanes that end the last block of whole words and a counter `c`, after `r` words: the lane
of the counter and the first padding byte, zeros, and `0x80` in the top byte of the block's last
lane. -/
def counterPadLanes (r : ℕ) (c : UInt64) : List UInt64 :=
  if r = 16 then [0x8000000000000100 + c]
  else (0x100 + c) :: (List.replicate (15 - r) 0 ++ [0x8000000000000000])

/-- **Keccak-256's last block of whole words and a counter `0` or `1`, by lanes.** -/
theorem padBlock_words_counter (words : List UInt64) (hr : words.length ≤ 16) (c : UInt8)
    (hc : c = 0 ∨ c = 1) :
    padBlock (words.flatMap wordBytes ++ [c]) =
      (words ++ counterPadLanes words.length c.toUInt64).flatMap wordBytes := by
  have h100 : wordBytes (0x100 + c.toUInt64) = c :: 1 :: List.replicate 6 0 := by
    rcases hc with rfl | rfl <;> decide
  have h8100 : wordBytes (0x8000000000000100 + c.toUInt64) =
      c :: 1 :: (List.replicate 5 0 ++ [padLast]) := by
    rcases hc with rfl | rfl <;> decide
  have h80 : wordBytes 0x8000000000000000 = List.replicate 7 0 ++ [padLast] := by decide
  have hlen : (words.flatMap wordBytes ++ [c]).length = 8 * words.length + 1 := by
    rw [List.length_append, length_flatMap_wordBytes, List.length_singleton]
  rw [padBlock_eq_padBlockWith, padBlockWith_of_lt _ _ (by rw [hlen]; simp only [rate]; omega),
    hlen, counterPadLanes]
  by_cases h16 : words.length = 16
  · rw [ite_eq_left h16, h16]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, h8100,
      List.append_assoc, List.cons_append, List.nil_append, padFirst, rate, Nat.reduceMul,
      Nat.reduceAdd, Nat.reduceSub]
  · rw [ite_eq_right h16]
    have e : rate - 2 - (8 * words.length + 1) = 6 + 8 * (15 - words.length) + 7 := by
      simp only [rate]
      omega
    rw [e, ← List.replicate_append_replicate, ← List.replicate_append_replicate]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      flatMap_wordBytes_replicate_zero, h100, h80, List.append_assoc, List.cons_append,
      List.nil_append, padFirst]

/-- **Keccak-256's padded message of whole words and a counter `0` or `1`, by lanes.** -/
theorem padBytes_words_counter (words : List UInt64) (c : UInt8) (hc : c = 0 ∨ c = 1) :
    padBytesWith padFirst (words.flatMap wordBytes ++ [c]) =
      (words ++ counterPadLanes (words.length % 17) c.toUInt64).flatMap wordBytes := by
  have hr : words.length % 17 < 17 := Nat.mod_lt _ (by norm_num)
  have hb : (words.drop (17 * (words.length / 17))).length = words.length % 17 := by
    rw [List.length_drop]
    omega
  have hsplit : words.flatMap wordBytes ++ [c] =
      (words.take (17 * (words.length / 17))).flatMap wordBytes ++
        ((words.drop (17 * (words.length / 17))).flatMap wordBytes ++ [c]) := by
    rw [← List.append_assoc, ← List.flatMap_append, List.take_append_drop]
  rw [hsplit, padBytesWith_append _ _ _ (words.length / 17)
      (by rw [length_flatMap_wordBytes, List.length_take]; simp only [rate]; omega),
    padBytesWith_of_lt _ _ (by
      rw [List.length_append, length_flatMap_wordBytes, hb, List.length_singleton]
      simp only [rate]
      omega),
    ← padBlock_eq_padBlockWith, padBlock_words_counter _ (by omega) c hc, hb,
    ← List.flatMap_append, ← List.append_assoc, List.take_append_drop]

/-- **Keccak-256 of whole words and a counter `0` or `1`, by lanes**: the words, then
`counterPadLanes`, absorbed seventeen at a time from the zero state. -/
theorem keccak256With_words_counter [LawfulMonad m] (words : List UInt64) (c : UInt8)
    (hc : c = 0 ∨ c = 1) :
    keccak256With π (words.flatMap wordBytes ++ [c]) =
      (fun state ↦ #v[Keccak.lane state 0, Keccak.lane state 1, Keccak.lane state 2,
          Keccak.lane state 3]) <$>
        absorbLanesWith π (words.length / 17 + 1) (Vector.replicate 25 0)
          (words ++ counterPadLanes (words.length % 17) c.toUInt64) := by
  have hlen : (words.flatMap wordBytes ++ [c]).length / rate = words.length / 17 := by
    rw [List.length_append, length_flatMap_wordBytes, List.length_singleton]
    simp only [rate]
    omega
  rw [keccak256With_eq_absorbChunksWith, hlen, padBytes_words_counter _ _ hc,
    absorbChunksWith_flatMap_wordBytes]

end With

end LeanVM.Protocol.KeccakHash

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Bytes)

/-! ## SHAKE256-320 -/

/-- A state's SHAKE256-320 digest: its first five lanes. -/
def digest320Of (state : KeccakState) : Digest320 :=
  #v[Keccak.lane state 0, Keccak.lane state 1, Keccak.lane state 2, Keccak.lane state 3,
    Keccak.lane state 4]

/-- The padded message SHAKE256 absorbs: its whole blocks, then the last block padded after
`0x1F`. -/
abbrev shakePadBytes (data : Bytes) : Bytes := padBytesWith 0x1F data

theorem shakePadBlock_eq_padBlockWith (remainingBytes : Bytes) :
    shakePadBlock remainingBytes = padBlockWith 0x1F remainingBytes := rfl

section With

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

theorem shakeAbsorbWith_eq_absorbPadWith : ∀ (blocks : ℕ) (state : KeccakState) (data : Bytes),
    shakeAbsorbWith π blocks state data = absorbPadWith π 0x1F blocks state data
  | 0, _, _ => rfl
  | blocks + 1, _, _ => by
    simp only [shakeAbsorbWith, absorbPadWith, shakeAbsorbWith_eq_absorbPadWith blocks]

/-- **SHAKE256-320 over `π` is `absorbChunksWith` of the padded message from the zero state**, read
to its first five lanes. -/
theorem shake256_320With_eq_absorbChunksWith [LawfulMonad M] (data : Bytes) :
    shake256_320With π data =
      digest320Of <$>
        absorbChunksWith π (data.length / rate + 1) (Vector.replicate 25 0)
            (shakePadBytes data) := by
  rw [shake256_320With, shakeAbsorbWith_eq_absorbPadWith,
    absorbPadWith_eq_absorbChunksWith π _ _ _ _ (Nat.mul_div_le _ _), map_eq_pure_bind]
  rfl

/-! ## SHAKE256-320 of whole words -/

/-- The lanes of SHAKE256's padded message of whole words, where the words do not end one lane
before a block's end: the words, `0x1F`, zeros, and `0x80` in the top byte of the block's last
lane. -/
def shakePadLanes (words : List UInt64) : List UInt64 :=
  words ++ 0x1F :: (List.replicate (15 - words.length % 17) 0 ++ [0x8000000000000000])

private theorem shakePadBytes_append (a b : List UInt64) (q : ℕ) (ha : a.length = 17 * q)
    (hb : b.length < 16) :
    shakePadBytes ((a ++ b).flatMap wordBytes) =
      (a ++ b ++ 0x1F :: (List.replicate (15 - b.length) 0 ++ [0x8000000000000000])).flatMap
        wordBytes := by
  have h1F : wordBytes 0x1F = 0x1F :: List.replicate 7 0 := by decide
  have h80 : wordBytes 0x8000000000000000 = List.replicate 7 0 ++ [padLast] := by decide
  have hbl : (b.flatMap wordBytes).length + 2 ≤ rate := by
    rw [length_flatMap_wordBytes]; simp only [rate]; omega
  have e : rate - 2 - 8 * b.length = 7 + 8 * (15 - b.length) + 7 := by simp only [rate]; omega
  show padBytesWith 0x1F _ = _
  rw [List.flatMap_append, padBytesWith_append _ _ _ q
      (by rw [length_flatMap_wordBytes, ha]; simp only [rate]; ring),
    padBytesWith_of_lt _ _ (by omega), padBlockWith_of_lt _ _ hbl, length_flatMap_wordBytes, e,
    ← List.replicate_append_replicate, ← List.replicate_append_replicate]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    flatMap_wordBytes_replicate_zero, h1F, h80, List.append_assoc, List.cons_append]

/-- **SHAKE256's padded message of whole words is the bytes of `shakePadLanes`.** -/
theorem shakePadBytes_flatMap_wordBytes (words : List UInt64) (h : words.length % 17 ≠ 16) :
    shakePadBytes (words.flatMap wordBytes) = (shakePadLanes words).flatMap wordBytes := by
  have hr : words.length % 17 < 17 := Nat.mod_lt _ (by norm_num)
  have hb : (words.drop (17 * (words.length / 17))).length = words.length % 17 := by
    rw [List.length_drop]; omega
  have hs := shakePadBytes_append (words.take (17 * (words.length / 17)))
    (words.drop (17 * (words.length / 17))) (words.length / 17)
    (by rw [List.length_take]; omega) (by omega)
  rwa [List.take_append_drop, hb] at hs

/-- **SHAKE256-320 of whole words, by lanes**: the lanes `shakePadLanes` absorbed seventeen at a
time from the zero state. -/
theorem shake256_320With_words [LawfulMonad M] (words : List UInt64)
    (h : words.length % 17 ≠ 16) :
    shake256_320With π (words.flatMap wordBytes) =
      digest320Of <$>
        absorbLanesWith π (words.length / 17 + 1) (Vector.replicate 25 0)
            (shakePadLanes words) := by
  rw [shake256_320With_eq_absorbChunksWith, shakePadBytes_flatMap_wordBytes _ h,
    absorbChunksWith_flatMap_wordBytes, length_flatMap_wordBytes, show rate = 8 * 17 from rfl,
    Nat.mul_div_mul_left _ _ (by norm_num)]

/-! ## A leaf and a node -/

/-- **A leaf's hash, by lanes**: its words' lanes, padded, absorbed seventeen at a time. -/
theorem hashLeafWith_eq [LawfulMonad M] (leaf : List K) (h : leaf.length % 17 ≠ 16) :
    hashLeafWith π leaf =
      digest320Of <$> absorbLanesWith π (leaf.length / 17 + 1) (Vector.replicate 25 0)
        (shakePadLanes (leaf.map K.lane)) := by
  have hb : leaf.flatMap K.toBytes = (leaf.map K.lane).flatMap wordBytes := by
    rw [List.flatMap_map]
    rfl
  rw [hashLeafWith, hb, shake256_320With_words π _ (by rwa [List.length_map]), List.length_map]

/-- **The hash of a leaf of `64` words** is four permutations: its lanes, then `0x1F`, two zero
lanes and the lane `0x80…0`, seventeen at a time. -/
theorem hashLeafWith_of_length_64 [LawfulMonad M] {leaf : List K} (h : leaf.length = 64) :
    hashLeafWith π leaf =
      digest320Of <$> absorbLanesWith π 4 (Vector.replicate 25 0)
        (leaf.map K.lane ++ [0x1F, 0, 0, 0x8000000000000000]) := by
  rw [hashLeafWith_eq π leaf (by rw [h]; decide), h, shakePadLanes, List.length_map, h]
  rfl

/-- **The hash of a leaf of `96` words** is six permutations: its lanes, then `0x1F`, four zero
lanes and the lane `0x80…0`, seventeen at a time. -/
theorem hashLeafWith_of_length_96 [LawfulMonad M] {leaf : List K} (h : leaf.length = 96) :
    hashLeafWith π leaf =
      digest320Of <$> absorbLanesWith π 6 (Vector.replicate 25 0)
        (leaf.map K.lane ++ [0x1F, 0, 0, 0, 0, 0x8000000000000000]) := by
  rw [hashLeafWith_eq π leaf (by rw [h]; decide), h, shakePadLanes, List.length_map, h]
  rfl

/-- The state a node's hash permutes: its two children's five lanes each, `0x1F`, and `0x80` in
the top byte of the rate's last lane. -/
def pairBlock (left right : Digest320) : KeccakState :=
  #v[left[0], left[1], left[2], left[3], left[4], right[0], right[1], right[2], right[3], right[4],
    0x1F, 0, 0, 0, 0, 0, 0x8000000000000000, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem pairState_eq (left right : Digest320) :
    (Vector.ofFn fun i : Fin 25 ↦
      if i.val < 17 then Keccak.lane (Vector.replicate 25 0) i ^^^
        (shakePadLanes (left.toList ++ right.toList)).getD i 0
      else Keccak.lane (Vector.replicate 25 0) i) = pairBlock left right := by
  obtain ⟨⟨l⟩, hl⟩ := left
  obtain ⟨⟨r⟩, hr⟩ := right
  match l, hl, r, hr with
  | [_, _, _, _, _], _, [_, _, _, _, _], _ =>
    refine Vector.ext fun i hi ↦ ?_
    interval_cases i <;> simp [shakePadLanes, pairBlock, Keccak.lane, Array.getD]

/-- **A node's hash is one permutation**, of `pairBlock`, read to its first five lanes. -/
theorem hashPairWith_eq [LawfulMonad M] (left right : Digest320) :
    hashPairWith π left right = digest320Of <$> π (pairBlock left right) := by
  have hl : (left.toList ++ right.toList).length = 10 := by simp
  have hb : digestBytes left ++ digestBytes right =
      (left.toList ++ right.toList).flatMap wordBytes := by
    rw [List.flatMap_append]
    rfl
  rw [hashPairWith, hb, shake256_320With_words π _ (by rw [hl]; decide), hl]
  rw [show 10 / 17 + 1 = 1 from rfl]
  simp only [absorbLanesWith, absorbLanesBlockWith, bind_pure, pairState_eq]

end With

end LeanPcs

end
