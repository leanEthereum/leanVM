/-
  LeanVM.Protocol.Pcs.Shake

  A sponge of rate `136` with any domain suffix is an absorption of whole blocks of padded data,
  over any permutation. SHAKE256-320 of whole words, by lanes.
-/

module

public import Spec.Schemes.LeanPcsVerifier
public import LeanVM.Protocol.KeccakPad
import LeanVM.Facts.Lanes
import LeanVM.Protocol.KeccakHash
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# SHAKE256-320 as a chain of permutations

Keccak-256 (`keccak256With`) and SHAKE256-320 (`LeanPcs.shake256_320With`) are one sponge, apart
from the byte that follows the message: `0x01` or `0x1F` (`padBlockWith` of
`LeanVM.Protocol.KeccakPad`, `absorbPadWith`).

* **`absorbPadWith_eq_absorbChunksWith`**: the sponge with a suffix is `absorbChunksWith`, whole
  blocks of `136` bytes absorbed with no padding, of the padded message (`padBytesWith`);
  `LeanPcs.shake256_320With_eq_absorbChunksWith` is its instance at `0x1F`.
* By lanes: a message of whole 64-bit words is absorbed seventeen lanes at a time
  (`absorbLanesWith`, `absorbChunksWith_flatMap_wordBytes`). SHAKE's padded message of words `ws`
  is the lanes `LeanPcs.shakePadLanes ws` (**`LeanPcs.shake256_320With_words`**).
* leanPCS's two shapes: a node, one permutation of `LeanPcs.pairBlock` (`LeanPcs.hashPairWith_eq`),
  and a leaf, four permutations for `64` words and six for `96`.
-/

@[expose] public section

namespace LeanVM.Protocol.KeccakHash

open LeanVM.Parameters LeanVM.Semantics

/-! ## The sponge with a suffix, over any permutation -/

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- Absorb `data` into `state` with `π`: `wholeBlockCount` whole blocks, then the last block padded
after the byte `suffix`. Keccak-256's `absorbWith` is at `padFirst`. -/
def absorbPadWith (suffix : UInt8) : (wholeBlockCount : ℕ) → KeccakState → List UInt8 →
    m KeccakState
  | 0, state, data => absorbBlockWith π state (padBlockWith suffix data)
  | wholeBlockCount + 1, state, data => do
    let state ← absorbBlockWith π state (data.take rate)
    absorbPadWith suffix wholeBlockCount state (data.drop rate)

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
private theorem absorbBlockWith_take (state : KeccakState) (bytes : List UInt8) :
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
private theorem absorbBlockWith_flatMap_wordBytes (state : KeccakState) (words : List UInt64) :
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

section With

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

private theorem shakeAbsorbWith_eq_absorbPadWith :
    ∀ (blocks : ℕ) (state : KeccakState) (data : Bytes),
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
