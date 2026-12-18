module

public import Native.Keccak.Lanes
public import NativeVm.Model.Transcript

/-!
# `keccak256_words`, transcribed

`Bridge/rustc_vm/vm/src/keccak.rs`'s `keccak256_words(count, len, word)` on lanes: from the zero state,
each whole block XORs its 17 words into the rate and permutes (`wordBlocks`); the last XORs the
remaining 17 words and the padding (`padLane`: `PAD_FIRST`, `1`, at byte `len % 136`, `PAD_LAST`,
`0x80`, at byte 135) and permutes (`finalState`); the digest is the first four lanes
(`keccak256Words`). Word `i` is `word i` below `count`, `0` past it.

Where the words hold `len` bytes (`HoldsBytes`, the bytes past `len` zero), this is Keccak-256 of
the bytes (`finalState_eq`, `keccak256Words_eq`): the sponge of `keccak256` absorbs the same
lanes (`Native.Keccak.Proof.lane_block`, `lane_padBlock`). Hence the model's `hashWords`
(`hashWords_eq`).
-/

namespace NativeRustcVm.Keccak

open LeanVM.Semantics LeanVM.Protocol.KeccakHash Native.Keccak Native.Keccak.Proof NativeVm.Model

@[expose] public section

/-- The state after the first `n` whole blocks of the words `w`. -/
def wordBlocks (w : Nat → UInt64) : Nat → KeccakState
  | 0 => Vector.replicate 25 0
  | n + 1 => keccakF1600 (xorRate (wordBlocks w n) fun k ↦ w (17 * n + k))

/-- The padding's lane `k` for `len` bytes: `1` at byte `len % 136`, `0x80` at byte 135. -/
def padLane (len k : Nat) : UInt64 :=
  (if k = len % 136 / 8 then 1 <<< (8 * (len % 136 % 8)).toUInt64 else 0) ^^^
    (if k = 16 then 0x8000000000000000 else 0)

/-- The state after the padded last block. -/
def finalState (w : Nat → UInt64) (len : Nat) : KeccakState :=
  keccakF1600 (xorRate (wordBlocks w (len / 136)) fun k ↦ w (17 * (len / 136) + k) ^^^ padLane len k)

/-- **`keccak256_words(count, len, word)`**: the first four lanes of the final state. -/
def keccak256Words (count len : Nat) (word : Nat → UInt64) : LeanVM.Protocol.Digest256 :=
  Vector.ofFn fun i : Fin 4 ↦
    Keccak.lane (finalState (fun i ↦ if i < count then word i else 0) len) i

end

public section

variable {ws : List UInt64} {len : Nat}

/-- After `j` of the `len / 136` whole blocks, the rest of `keccak256`'s absorption. -/
theorem absorbWith_blocks (hb : HoldsBytes ws len) {w : Nat → UInt64}
    (hw : ∀ i, w i = ws.getD i 0) (j : Nat) (hj : j ≤ len / 136) :
    absorbWith perm (len / 136) (Vector.replicate 25 0) ((wordsBytes ws).take len) =
      absorbWith perm (len / 136 - j) (wordBlocks w j) (((wordsBytes ws).take len).drop (136 * j)) := by
  induction j with
  | zero =>
    rw [Nat.sub_zero, Nat.mul_zero, List.drop_zero]
    rfl
  | succ j ih =>
    rw [ih (by omega), show len / 136 - j = (len / 136 - (j + 1)) + 1 by omega, absorbWith_succ,
      List.drop_drop, show 136 * j + 136 = 136 * (j + 1) by omega]
    have hx : xorRate (wordBlocks w j) (littleEndianLane
        ((((wordsBytes ws).take len).drop (136 * j)).take 136)) =
        xorRate (wordBlocks w j) fun k ↦ w (17 * j + k) :=
      xorRate_congr _ fun k hk ↦ by rw [lane_block hb j hk, hw]
    rw [hx]
    rfl

/-- **The final state is `keccak256`'s.** -/
theorem finalState_eq (hb : HoldsBytes ws len) {w : Nat → UInt64} (hw : ∀ i, w i = ws.getD i 0) :
    finalState w len =
      absorbWith perm (len / 136) (Vector.replicate 25 0) ((wordsBytes ws).take len) := by
  rw [absorbWith_blocks hb hw (len / 136) le_rfl, Nat.sub_self, absorbWith_zero, finalState]
  have hx : xorRate (wordBlocks w (len / 136)) (littleEndianLane
      (padBlock (((wordsBytes ws).take len).drop (136 * (len / 136))))) =
      xorRate (wordBlocks w (len / 136)) fun k ↦ w (17 * (len / 136) + k) ^^^ padLane len k :=
    xorRate_congr _ fun k hk ↦ by rw [lane_padBlock hb hk, hw, padLane, UInt64.xor_assoc]
  rw [hx]

/-- **`keccak256_words` is Keccak-256** of the `len` bytes its words hold. -/
theorem keccak256Words_eq (hb : HoldsBytes ws len) {count : Nat} {word : Nat → UInt64}
    (hw : ∀ i, (if i < count then word i else 0) = ws.getD i 0) :
    keccak256Words count len word = keccak256 ((wordsBytes ws).take len) := by
  apply Vector.ext
  intro i hi
  rw [keccak256Words, Vector.getElem_ofFn, keccak256_lane _ hi, length_held hb,
    finalState_eq hb hw]

/-- Words hold their own bytes. -/
theorem holdsBytes_self (ws : List UInt64) : HoldsBytes ws (8 * ws.length) := by
  refine ⟨by omega, fun b hb ↦ ?_⟩
  rw [List.drop_eq_nil_of_le (by rw [length_wordsBytes])] at hb
  cases hb

/-- **`hashWords`** is `keccak256_words(n, 8 n, ws[·])`. -/
theorem hashWords_eq (ws : List UInt64) :
    hashWords ws.toArray = keccak256Words ws.length (8 * ws.length) fun i ↦ ws.getD i 0 := by
  rw [keccak256Words_eq (holdsBytes_self ws) fun i ↦ by
      split
      · rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl]
  rw [hashWords, List.take_of_length_le (by rw [length_wordsBytes])]

end

/-! ## Eight words

`hash_words` hashes 8 words (64 bytes), one block: rustc's `keccak256_words` for it lays out the
state the block's absorption gives (`eightState`: the words, `1`, zeros, `0x80` in lane 16's top
byte) and permutes it once. -/

@[expose] public section

/-- The lanes of the padded block of 8 words. -/
def eightLanes (w : List UInt64) : List UInt64 :=
  w ++ [1, 0, 0, 0, 0, 0, 0, 0, 0x8000000000000000, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The state of the padded block of 8 words. -/
def eightState (w : List UInt64) (h : w.length = 8) : KeccakState :=
  ⟨(eightLanes w).toArray, by simp [eightLanes, h]⟩

end

public section

theorem xorRate_eight (w : List UInt64) (h : w.length = 8) :
    xorRate (Vector.replicate 25 0)
      (fun k ↦ (if k < 8 then w.getD k 0 else 0) ^^^ padLane 64 k) = eightState w h := by
  apply Vector.ext
  intro k hk
  match w, h with
  | [_, _, _, _, _, _, _, _], _ =>
    interval_cases k <;> simp [xorRate, padLane, eightState, eightLanes, LeanVM.Semantics.Keccak.lane]

/-- **`hashWords` of 8 words**: the first four lanes of the permuted `eightState`. -/
theorem hashWords_eight (w : List UInt64) (h : w.length = 8) :
    (hashWords w.toArray).toList = (keccakF1600 (eightState w h)).toList.take 4 := by
  rw [hashWords_eq, h, keccak256Words, finalState, show 8 * 8 / 136 = 0 from rfl,
    show (8 * 8 : Nat) = 64 from rfl]
  simp only [wordBlocks, Nat.mul_zero, Nat.zero_add]
  rw [xorRate_eight w h]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp at h1
    simp [Keccak.lane]
    interval_cases i <;> rfl

end

end NativeRustcVm.Keccak
