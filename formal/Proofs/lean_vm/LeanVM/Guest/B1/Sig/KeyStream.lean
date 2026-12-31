/-
  LeanVM.Guest.B1.Sig.KeyStream

  `stream_hash`: a key's rows over its stream of values hold exactly at the states of the key's padded
  input and its hash.
-/

module

public import LeanVM.Guest.B1.Sig.ThRow
import Mathlib.Data.List.GetD
import LeanVM.Core.Value.Tower
import LeanVM.ToMathlib.List
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs

/-!
# A key's stream and its rows

A key hashes its input `P ‖ A ‖ values`, `42` bytes then `n` values of twenty (`keyInput`), in blocks
of `136` bytes, one `KECCAK` each (`streamHash`, `WotsRef.lean`). The input lies in memory as a stream
of words: `c0`, `t`, zero, then a word a value, or two for a value that a block boundary cuts
(`streamAt`, `streamCut`). Block `b` reads the words that hold its bytes (`streamMsg`), the padding
after the last value among them, over the words of the state the block before wrote.

* `rate_streamMsg`: block `b`'s words hold bytes `136 b` to `136 b + 135` of the padded input, when the
  places of the words are right, which `StreamOk n` states and the kernel checks at each `n` used;
* `streamCmd_iff`: block `b`'s command, over the state before it, holds exactly when its words hold
  their bytes and it writes the next state, or, the last, the input's hash;
* `streamHash_sound`: the commands give the hash of the input;
* `streamHash_complete`: they hold at the input's states (`streamState`) and its hash.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Core.Value.Keccak LeanVM.Core LeanVM.Guest.Ref

@[expose] public section

/-! ## The input -/

/-- **A key's input** `P ‖ A ‖ values`: the header that `c0`, `t` and a zero word hold, then the `n`
values of the stream `st`. -/
def keyInput (c0 t : E) (st : ℕ → E) (n : ℕ) : List UInt8 :=
  thPre c0 t 0 ++ (List.range n).flatMap (streamValue st)

theorem length_values (st : ℕ → E) (n : ℕ) : ((List.range n).flatMap (streamValue st)).length = 20 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton, length_streamValue,
      Nat.mul_succ]

@[simp] theorem length_keyInput (c0 t : E) (st : ℕ → E) (n : ℕ) : (keyInput c0 t st n).length = 42 + 20 * n := by
  rw [keyInput, List.length_append, length_thPre, length_values]

/-- What the padding puts after an input of `n` values: `0x01`, zeros, and `0x80` at the last block's
end. -/
def padTail (n : ℕ) : List UInt8 :=
  1 :: (List.replicate (136 * streamBlocks n - (42 + 20 * n) - 2) 0 ++ [0x80])

/-- **The padded message in one piece**: a message of `len` bytes in the last of `B` blocks
(`136 (B - 1) ≤ len`, `len + 1 < 136 B`) is followed by `0x01`, zeros and `0x80`. -/
theorem padBytes_eq {I : List UInt8} {B : ℕ} (hlo : 136 * (B - 1) ≤ I.length)
    (hhi : I.length + 1 < 136 * B) :
    padBytes I = I ++ 1 :: (List.replicate (136 * B - I.length - 2) 0 ++ [0x80]) := by
  have hq : I.length / rate + 1 = B := by simp only [rate]; omega
  have hlen : (I ++ 1 :: (List.replicate (136 * B - I.length - 2) 0 ++ [0x80])).length = rate * B := by
    simp only [rate, List.length_append, List.length_cons, List.length_replicate, List.length_nil]
    omega
  apply ext_getD
  · rw [length_padBytes, hq, hlen]
  · intro j hj
    rw [length_padBytes, hq] at hj
    rw [getD_padBytes I (by rwa [hq]), hq]
    by_cases h1 : j < I.length
    · rw [getD_append_left' h1, ite_eq_right (by omega), ite_eq_right (by simp only [rate]; omega)]
      simp
    · by_cases h2 : j = I.length
      · subst h2
        rw [getD_append_right' (Nat.le_refl _), Nat.sub_self, ite_eq_left rfl,
          ite_eq_right (by simp only [rate]; omega), getD_of_length_le (Nat.le_refl _)]
        rfl
      · rw [getD_append_right' (by omega), ite_eq_right h2, getD_of_length_le (by omega)]
        have h3 : j - I.length - 1 < 136 * B - I.length - 2 + 1 := by simp only [rate] at hj; omega
        rw [show j - I.length = (j - I.length - 1) + 1 by omega, List.getD_cons_succ,
          List.getD_eq_getElem?_getD, List.getElem?_append]
        by_cases h4 : j = rate * B - 1
        · rw [ite_eq_left h4]
          simp only [List.length_replicate, rate] at *
          rw [ite_eq_right (by omega)]
          simp [show j - I.length - 1 - (136 * B - I.length - 2) = 0 by omega]
        · rw [ite_eq_right h4]
          simp only [List.length_replicate, rate] at *
          rw [ite_eq_left (by omega)]
          simp [List.getElem?_replicate]
          rw [ite_eq_left (by omega)]
          rfl

/-- Bytes `x` to `y - 1` of value `i`, in the input. -/
theorem keyInput_value (c0 t : E) (st : ℕ → E) {n i x y : ℕ} (hi : i < n) (hy : y ≤ 20) (R : List UInt8) :
    ((keyInput c0 t st n ++ R).take (42 + 20 * i + y)).drop (42 + 20 * i + x) =
      ((streamValue st i).take y).drop x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = i + (m + 1) := ⟨n - i - 1, by omega⟩
  have hs : keyInput c0 t st (i + (m + 1)) ++ R = (thPre c0 t 0 ++ (List.range i).flatMap (streamValue st)) ++
      (streamValue st i ++ (((List.range m).map (i + 1 + ·)).flatMap (streamValue st) ++ R)) := by
    rw [keyInput, List.range_add, List.flatMap_append, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.flatMap_cons, List.append_assoc, Nat.add_zero]
    congr 5
    refine List.map_congr_left fun k _ ↦ ?_
    simp only [Function.comp]
    omega
  have hl : (thPre c0 t 0 ++ (List.range i).flatMap (streamValue st)).length = 42 + 20 * i := by
    rw [List.length_append, length_thPre, length_values]
  rw [hs, List.take_append, List.take_of_length_le (by omega), ← List.drop_drop, List.drop_left' hl, hl,
    Nat.add_sub_cancel_left, List.take_append_of_le_length (by simpa using hy)]

/-! ## The words of a block -/

/-- The layout that block `b` is read in. -/
def streamLayout (b : ℕ) : KeccakLayout := if b = 0 then .head else .packed (streamPack b)

theorem streamLayout_whole (b : ℕ) : (streamLayout b).Whole := by
  unfold streamLayout
  split <;> simp [KeccakLayout.Whole]

/-- **The words of block `b`**: the input's words that hold its bytes, then the padding's. -/
def streamMsg (c0 t : E) (st : ℕ → E) (n b j : ℕ) : E :=
  if b = 0 then [c0, t, 0, st 0, st 1, st 2, st 3, st 4, 0].getD j 0
  else if streamHolds n b j then st (streamFirst b + j) else wordN (streamPadding n b j)

/-- The stream's word `w` holds bytes `a` to `b - 1` of an input of `n` values: a whole value, or one of
the two parts of a cut one. -/
def Covers (n w a b : ℕ) : Prop :=
  42 ≤ a ∧ (a - 42) / 20 < n ∧
    let i := (a - 42) / 20
    (streamCut i = 0 ∧ w = streamAt i ∧ a = 42 + 20 * i ∧ b = 42 + 20 * i + 20) ∨
    (streamCut i ≠ 0 ∧ w = streamAt i ∧ a = 42 + 20 * i ∧ b = 42 + 20 * i + streamCut i) ∨
    (streamCut i ≠ 0 ∧ w = streamAt i + 1 ∧ a = 42 + 20 * i + streamCut i ∧ b = 42 + 20 * i + 20)

instance (n w a b : ℕ) : Decidable (Covers n w a b) := by unfold Covers; infer_instance

/-- The word `w` holds bytes `a` to `b - 1` of the padding after an input of `n` values, or none. -/
def PadsAt (n : ℕ) (w : E) (a b : ℕ) : Prop :=
  WordHolds (b - a) w ∧ (a = b ∨ 42 + 20 * n ≤ a) ∧
    firstBytes (b - a) w = ((padTail n).take (b - (42 + 20 * n))).drop (a - (42 + 20 * n))

instance (n : ℕ) (w : E) (a b : ℕ) : Decidable (PadsAt n w a b) := by unfold PadsAt; infer_instance

/-- **The places of a stream's words are right**: the input of `n` values fills block `0` and ends, with
its padding, in the last block; and in each block every word of the stream lies on the value it holds,
every other word on the padding. -/
def StreamOk (n : ℕ) : Prop :=
  1 < streamBlocks n ∧ 136 * (streamBlocks n - 1) ≤ 42 + 20 * n ∧ 42 + 20 * n + 1 < 136 * streamBlocks n ∧
    (∀ j < 5, Covers n j (KeccakLayout.head.range (3 + j)).1 (KeccakLayout.head.range (3 + j)).2) ∧
    ∀ b < streamBlocks n, b ≠ 0 → ∀ j < 9,
      if streamHolds n b j then
        Covers n (streamFirst b + j) (136 * b + ((streamLayout b).range j).1) (136 * b + ((streamLayout b).range j).2)
      else PadsAt n (wordN (streamPadding n b j)) (136 * b + ((streamLayout b).range j).1)
        (136 * b + ((streamLayout b).range j).2)

instance (n : ℕ) : Decidable (StreamOk n) := by unfold StreamOk; infer_instance

/-- leanXMSS's one-time key. -/
theorem streamOk_80 : StreamOk 80 := by decide +kernel

/-- leanSPHINCS's layer keys. -/
theorem streamOk_40 : StreamOk 40 := by decide +kernel

/-- leanSPHINCS's FORS key. -/
theorem streamOk_17 : StreamOk 17 := by decide +kernel

section Words

variable {c0 t : E} {st : ℕ → E} {n : ℕ}

/-- A stream's word holds, first, the input's bytes it covers. -/
theorem Covers.bytes {w a b : ℕ} (h : Covers n w a b) (R : List UInt8) :
    firstBytes (b - a) (st w) = ((keyInput c0 t st n ++ R).take b).drop a := by
  obtain ⟨-, hi, h⟩ := h
  simp only at h
  generalize (a - 42) / 20 = i at *
  have hv : streamValue st i = cutValue (streamCut i) (streamCells st i) := rfl
  have hcl := streamCut_le i
  rcases h with ⟨h0, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl⟩
  · have := keyInput_value c0 t st (x := 0) hi (Nat.le_refl 20) R
    rw [Nat.add_zero] at this
    rw [this, List.drop_zero, List.take_of_length_le (by simp), hv, cutValue, streamCells, ite_eq_left h0,
      ite_eq_left h0, Nat.add_sub_cancel_left]
    rfl
  · have := keyInput_value c0 t st (x := 0) hi hcl R
    rw [Nat.add_zero] at this
    rw [this, List.drop_zero, hv, cutValue, streamCells, ite_eq_right h0, ite_eq_right h0, Nat.add_sub_cancel_left,
      List.take_left' (length_firstBytes (by omega) _)]
    rfl
  · rw [keyInput_value c0 t st hi (Nat.le_refl 20) R, List.take_of_length_le (by simp), hv, cutValue, streamCells,
      ite_eq_right h0, ite_eq_right h0, List.drop_left' (length_firstBytes (by omega) _),
      Nat.add_sub_add_left]
    rfl

/-- A stream's word holds the bytes it covers when its value's words are a value's. -/
theorem Covers.holds {w a b : ℕ} (h : Covers n w a b)
    (hst : ∀ i < n, ∃ v : List UInt8, v.length = 20 ∧ streamCells st i = cutWords (streamCut i) v) :
    WordHolds (b - a) (st w) := by
  obtain ⟨-, hi, h⟩ := h
  simp only at h
  generalize (a - 42) / 20 = i at *
  obtain ⟨v, hv, hc⟩ := hst i hi
  unfold streamCells cutWords at hc
  rcases h with ⟨h0, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl⟩
  · simp only [h0, ↓reduceIte, List.cons.injEq, and_true] at hc
    rw [hc, Nat.add_sub_cancel_left]
    exact ((eq_valueWord_iff hv).mp rfl).1
  · simp only [h0, ↓reduceIte, List.cons.injEq, and_true] at hc
    rw [hc.1, Nat.add_sub_cancel_left]
    simpa using wordHolds_wordOfBytes v 0 (streamCut i)
  · simp only [h0, ↓reduceIte, List.cons.injEq, and_true] at hc
    rw [hc.2, Nat.add_sub_add_left]
    exact wordHolds_wordOfBytes v _ 20

/-- The padding's word holds, first, the padded input's bytes at its place. -/
theorem PadsAt.bytes {w : E} {a b : ℕ} (h : PadsAt n w a b) (hab : a ≤ b) :
    firstBytes (b - a) w = ((keyInput c0 t st n ++ padTail n).take b).drop a := by
  obtain ⟨-, rfl | ha, h⟩ := h
  · rw [Nat.sub_self, List.drop_eq_nil_of_le (by rw [List.length_take]; exact Nat.min_le_left _ _)]
    rfl
  · have hl : ((keyInput c0 t st n).take b).length = 42 + 20 * n := by
      rw [List.length_take, length_keyInput, Nat.min_eq_right (by omega)]
    have hnil : ((keyInput c0 t st n).take b).drop a = [] := List.drop_eq_nil_of_le (by omega)
    rw [h, List.take_append, length_keyInput, List.drop_append, hnil, hl, List.nil_append]

theorem length_padded (hn : StreamOk n) :
    (keyInput c0 t st n ++ padTail n).length = 136 * streamBlocks n := by
  have := hn.2.2.1
  simp only [padTail, List.length_append, length_keyInput, List.length_cons, List.length_replicate,
    List.length_nil]
  omega

theorem padBytes_keyInput (hn : StreamOk n) :
    padBytes (keyInput c0 t st n) = keyInput c0 t st n ++ padTail n := by
  rw [padBytes_eq (B := streamBlocks n) (by simpa using hn.2.1) (by simpa using hn.2.2.1), length_keyInput]
  rfl

theorem range_le (b : ℕ) {c : ℕ} (hc : c < 9) :
    ((streamLayout b).range c).1 ≤ ((streamLayout b).range c).2 := by
  have key : ∀ l : KeccakLayout, l.Whole → ∀ c < 9, (l.range c).1 ≤ (l.range c).2 := fun l hl ↦ by
    cases l with
    | even => exact absurd rfl hl.1
    | odd => exact absurd rfl hl.2
    | head => decide
    | packed p => revert p; decide
  exact key _ (streamLayout_whole b) c hc

/-- **Block `b`'s words hold bytes `136 b` to `136 b + 135` of the padded input.** -/
theorem rate_streamMsg (hn : StreamOk n) {b : ℕ} (hb : b < streamBlocks n) :
    (streamLayout b).rate (fun c ↦ streamMsg c0 t st n b c) =
      ((padBytes (keyInput c0 t st n)).drop (rate * b)).take rate := by
  rw [padBytes_keyInput hn]
  set T := keyInput c0 t st n ++ padTail n with hT
  have hl : T.length = 136 * streamBlocks n := length_padded hn
  refine rate_eq_take (streamLayout_whole b) (by simp only [List.length_drop, hl, rate]; omega) fun c ↦ ?_
  have hc := c.isLt
  have hle := range_le b hc
  rw [List.take_drop, List.drop_drop, KeccakLayout.size, ← Nat.add_sub_add_left (136 * b)]
  by_cases hb0 : b = 0
  · subst hb0
    have hs : T = firstBytes 16 c0 ++ (firstBytes 18 t ++ (firstBytes 8 0 ++
        ((List.range n).flatMap (streamValue st) ++ padTail n))) := by
      simp only [hT, keyInput, thPre, List.append_assoc]
    have h16 := length_firstBytes (n := 16) (by decide) c0
    have h18 := length_firstBytes (n := 18) (by decide) t
    have h8 := length_firstBytes (n := 8) (by decide) 0
    have hcov := hn.2.2.2.1
    obtain ⟨c, hc'⟩ := c
    have h : c = 0 ∨ c = 1 ∨ c = 2 ∨ (∃ j < 5, c = 3 + j) ∨ c = 8 := by
      by_cases h3 : 3 ≤ c ∧ c < 8
      · exact .inr (.inr (.inr (.inl ⟨c - 3, by omega, by omega⟩)))
      · simp only at hc; omega
    rcases h with rfl | rfl | rfl | ⟨j, hj, rfl⟩ | rfl
    · show firstBytes 16 c0 = (T.take 16).drop 0
      rw [hs, List.take_left' h16, List.drop_zero]
    · show firstBytes 18 t = (T.take 34).drop 16
      rw [hs, List.take_append, List.take_of_length_le (by omega), List.drop_left' h16, h16, List.take_left' h18]
    · show firstBytes 8 0 = (T.take 42).drop 34
      rw [hs, ← List.append_assoc, List.take_append, List.take_of_length_le (by simp; omega),
        List.drop_left' (by simp; omega), List.length_append, h16, h18, List.take_left' h8]
    · have hw : streamMsg c0 t st n 0 (3 + j) = st j := by interval_cases j <;> rfl
      have := (hcov j hj).bytes (c0 := c0) (t := t) (st := st) (padTail n)
      simp only [hw, streamLayout, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
      exact this
    · have hr : (streamLayout 0).range 8 = (136, 136) := by decide
      simp only [hr, Nat.sub_self]
      rw [List.drop_eq_nil_of_le (by rw [List.length_take]; exact Nat.min_le_left _ _)]
      exact List.take_zero
  · have h := hn.2.2.2.2 b hb hb0 c hc
    rw [streamMsg, ite_eq_right hb0]
    split_ifs at h ⊢
    · exact h.bytes _
    · exact h.bytes (by omega)

/-- **Block `b`'s words hold their bytes** when the header's and the stream's do. -/
theorem holds_streamMsg (hn : StreamOk n) {b : ℕ} (hb : b < streamBlocks n) (h0 : WordHolds 16 c0) (ht : WordHolds 18 t)
    (hst : ∀ i < n, ∃ v : List UInt8, v.length = 20 ∧ streamCells st i = cutWords (streamCut i) v) :
    (streamLayout b).holds (fun c ↦ streamMsg c0 t st n b c) = true := by
  refine (holds_iff (streamLayout_whole b)).mpr fun c ↦ ?_
  have hc := c.isLt
  by_cases hb0 : b = 0
  · subst hb0
    have hcov := hn.2.2.2.1
    obtain ⟨c, hc'⟩ := c
    have h : c = 0 ∨ c = 1 ∨ c = 2 ∨ (∃ j < 5, c = 3 + j) ∨ c = 8 := by
      by_cases h3 : 3 ≤ c ∧ c < 8
      · exact .inr (.inr (.inr (.inl ⟨c - 3, by omega, by omega⟩)))
      · simp only at hc; omega
    rcases h with rfl | rfl | rfl | ⟨j, hj, rfl⟩ | rfl
    · exact h0
    · exact ht
    · exact (by decide : WordHolds 8 0)
    · have hw : streamMsg c0 t st n 0 (3 + j) = st j := by interval_cases j <;> rfl
      simp only [hw]
      exact (hcov j hj).holds hst
    · have hs : (streamLayout 0).size 8 = 0 := by decide
      simp only [hs]
      exact wordHolds_zero_iff.mpr rfl
  · have h := hn.2.2.2.2 b hb hb0 c hc
    simp only [streamMsg, hb0, ↓reduceIte]
    rw [KeccakLayout.size, ← Nat.add_sub_add_left (136 * b)]
    split_ifs at h ⊢
    · exact h.holds hst
    · exact h.1

end Words

/-! ## The rows -/

/-- **Word `c` of the state after `k ≥ 1` blocks** of the padded input `I`, as block `k - 1` writes it,
in block `k`'s layout. -/
def streamState (I : List UInt8) (k c : ℕ) : E :=
  stateWord (streamLayout k) (absorbChunks k zeroState (padBytes I)) c

/-- **The truncated hash of a padded input**: the value of the state after its blocks. -/
theorem outputValue_absorb (I : List UInt8) :
    outputValue (absorbChunks (I.length / rate + 1) zeroState (padBytes I)) = kHash I := by
  rw [outputValue_eq_take, ← keccak256_eq_absorbChunks]
  rfl

section Rows

variable {X : Type} {rd : Reader} {ρ : X → E} {c0 t out : Tm X} {st states : ℕ → Tm X} {n : ℕ}

/-- The key's input under a valuation. -/
abbrev keyInputOf (ρ : X → E) (c0 t : Tm X) (st : ℕ → Tm X) (n : ℕ) : List UInt8 :=
  keyInput (c0.eval ρ) (t.eval ρ) (fun k ↦ (st k).eval ρ) n

/-- What block `b` writes: the state after it, or, the last, the input's hash. -/
def StreamWrote (ρ : X → E) (c0 t : Tm X) (st states : ℕ → Tm X) (out : Tm X) (n b : ℕ) : Prop :=
  if b + 1 = streamBlocks n then out.eval ρ = valueWord (kHash (keyInputOf ρ c0 t st n))
  else ∀ c < 13, (states (13 * b + c)).eval ρ = streamState (keyInputOf ρ c0 t st n) (b + 1) c

/-- **Block `b ≥ 1`'s word `j`**: the block's word over the state's. -/
theorem eval_streamX (b j : ℕ) : (streamX st states n b j).eval ρ =
    (states (13 * (b - 1) + j)).eval ρ +
      if streamHolds n b j then (st (streamFirst b + j)).eval ρ else wordN (streamPadding n b j) := by
  unfold streamX
  split_ifs with h1 h2
  · exact add_comm _ _
  · rfl
  · rw [show streamPadding n b j = 0 by simpa using h2, show wordN 0 = 0 from rfl, add_zero]

/-- The words that block `b` reads are its words over the state before it. -/
theorem cellsOf_streamIns {b : ℕ} (hb : b < streamBlocks n)
    (hprev : b ≠ 0 → StreamWrote ρ c0 t st states out n (b - 1)) (c : Fin 13) :
    cellsOf ((streamIns c0 t st states n b).map (Tm.eval ρ)) c =
      stateWord (streamLayout b) (absorbChunks b zeroState (padBytes (keyInputOf ρ c0 t st n))) c +
        if h : c.val < 9 then
          (fun c : Fin 9 ↦ streamMsg (c0.eval ρ) (t.eval ρ) (fun k ↦ (st k).eval ρ) n b c) ⟨c.val, h⟩
        else 0 := by
  by_cases hb0 : b = 0
  · subst hb0
    rw [show absorbChunks 0 zeroState (padBytes (keyInputOf ρ c0 t st n)) = zeroState from rfl, stateWord_zero, zero_add]
    fin_cases c <;> rfl
  · have hw := hprev hb0
    rw [StreamWrote, ite_eq_right (by omega), show b - 1 + 1 = b by omega] at hw
    have hs : stateWord (streamLayout b) (absorbChunks b zeroState (padBytes (keyInputOf ρ c0 t st n))) c =
        (states (13 * (b - 1) + c)).eval ρ := (hw c c.isLt).symm
    rw [hs, cellsOf, streamIns, ite_eq_right hb0, List.map_append, List.map_map, List.map_map]
    by_cases hc : c.val < 9
    · rw [List.getD_append _ _ _ _ (by simpa using hc), List.getD_map_range _ hc, dite_eq_left_of_eq_true (eq_true hc)]
      simp only [Function.comp, eval_streamX, streamMsg, hb0, ↓reduceIte]
    · have := c.isLt
      rw [List.getD_append_right _ _ _ _ (by simpa using hc), List.length_map, List.length_range,
        List.getD_map_range _ (by omega), dite_eq_right_of_eq_false (eq_false hc), add_zero]
      simp only [Function.comp, show 13 * (b - 1) + 9 + (c.val - 9) = 13 * (b - 1) + c.val by omega]

/-- **Block `b`'s command**, over the state before it: its words hold their bytes and it writes the next
state, or, the last, the input's hash. -/
theorem streamCmd_iff (hn : StreamOk n) {b : ℕ} (hb : b < streamBlocks n)
    (hprev : b ≠ 0 → StreamWrote ρ c0 t st states out n (b - 1)) :
    (Cmd.keccak (streamIns c0 t st states n b) (streamOuts states out (streamBlocks n) b)
      (streamFlags (streamBlocks n) b)).Sat rd ρ ↔
    (streamLayout b).holds
        (fun c ↦ streamMsg (c0.eval ρ) (t.eval ρ) (fun k ↦ (st k).eval ρ) n b c) = true ∧
      StreamWrote ρ c0 t st states out n b := by
  have hins : ((streamIns c0 t st states n b).map (Tm.eval ρ)).length = 13 := by
    unfold streamIns
    split <;> simp [zeroRun]
  have houts : ((streamOuts states out (streamBlocks n) b).map (Tm.eval ρ)).length =
      keccakOutCount (streamFlags (streamBlocks n) b) := by
    unfold streamOuts streamFlags keccakOutCount
    split <;> simp [KeccakWrite.words]
  have hS := absorbChunks_succ b zeroState (padBytes (keyInputOf ρ c0 t st n))
  rw [← rate_streamMsg hn hb] at hS
  refine (and_iff_right hins).trans ((and_iff_right houts).trans ?_)
  refine (keccakHolds_block (f := streamFlags (streamBlocks n) b)
    (S := absorbChunks b zeroState (padBytes (keyInputOf ρ c0 t st n)))
    (blk := fun c ↦ streamMsg (c0.eval ρ) (t.eval ρ) (fun k ↦ (st k).eval ρ) n b c) (cellsOf_streamIns hb hprev)).trans ?_
  refine and_congr_right fun _ ↦ ?_
  rw [show (streamFlags (streamBlocks n) b).read = streamLayout b from rfl, ← hS]
  by_cases hl : b + 1 = streamBlocks n
  · have hB : (keyInputOf ρ c0 t st n).length / rate + 1 = b + 1 := by
      have := hn.2.1
      have := hn.2.2.1
      rw [length_keyInput, rate]
      omega
    simp only [streamFlags, streamOuts, StreamWrote, hl, ↓reduceIte, List.map_cons, List.map_nil]
    refine (keccakWrites_value rfl).trans ?_
    rw [← hl, ← hB, outputValue_absorb]
  · simp only [streamFlags, streamOuts, StreamWrote, hl, ↓reduceIte, List.map_map]
    refine (keccakWrites_state rfl).trans (Fin.forall_iff.trans (forall₂_congr fun c hc ↦ ?_))
    rw [List.getD_map_range _ hc]
    simp only [streamState, streamLayout, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rfl

/-- Every command of a mapped list holds. -/
theorem satList_mapCmd {α : Type} {F : α → Cmd X} :
    ∀ {l : List α}, Cmd.SatList rd ρ (l.map F) ↔ ∀ a ∈ l, (F a).Sat rd ρ
  | [] => by simp [Cmd.SatList]
  | a :: l => by
    rw [List.map_cons, Cmd.satList_cons, satList_mapCmd]
    simp

/-- `stream_hash`'s commands hold when every block's does. -/
theorem satList_streamHash : Cmd.SatList rd ρ (streamHash c0 t st states out n) ↔
    ∀ b < streamBlocks n, (Cmd.keccak (streamIns c0 t st states n b) (streamOuts states out (streamBlocks n) b)
      (streamFlags (streamBlocks n) b)).Sat rd ρ := by
  rw [streamHash, satList_mapCmd]
  simp only [List.mem_range]

/-- **`stream_hash`, sound**: its commands write the truncated hash of the key's input. -/
theorem streamHash_sound (hn : StreamOk n) (h : Cmd.SatList rd ρ (streamHash c0 t st states out n)) :
    out.eval ρ = valueWord (kHash (keyInput (c0.eval ρ) (t.eval ρ) (fun k ↦ (st k).eval ρ) n)) := by
  rw [satList_streamHash] at h
  have key : ∀ b < streamBlocks n, StreamWrote ρ c0 t st states out n b := by
    intro b
    induction b with
    | zero => exact fun hb ↦ ((streamCmd_iff hn hb fun h ↦ absurd rfl h).mp (h 0 hb)).2
    | succ b ih => exact fun hb ↦ ((streamCmd_iff hn hb fun _ ↦ ih (by omega)).mp (h _ hb)).2
  have hB := hn.1
  have := key (streamBlocks n - 1) (by omega)
  rwa [StreamWrote, ite_eq_left (by omega)] at this

/-- **`stream_hash`, complete**: its commands hold when the header's and the stream's words hold their
bytes, the states are the input's and the output is its hash. -/
theorem streamHash_complete (hn : StreamOk n) (h0 : WordHolds 16 (c0.eval ρ)) (ht : WordHolds 18 (t.eval ρ))
    (hst : ∀ i < n, ∃ v : List UInt8, v.length = 20 ∧
      (streamCells st i).map (Tm.eval ρ) = cutWords (streamCut i) v)
    (hs : ∀ j < 13 * (streamBlocks n - 1), (states j).eval ρ =
      streamState (keyInput (c0.eval ρ) (t.eval ρ) (fun k ↦ (st k).eval ρ) n) (j / 13 + 1) (j % 13))
    (ho : out.eval ρ = valueWord (kHash (keyInput (c0.eval ρ) (t.eval ρ) (fun k ↦ (st k).eval ρ) n))) :
    Cmd.SatList rd ρ (streamHash c0 t st states out n) := by
  have hw : ∀ b < streamBlocks n, StreamWrote ρ c0 t st states out n b := fun b hb ↦ by
    unfold StreamWrote
    split_ifs with hl
    · exact ho
    · intro c hc
      rw [hs _ (by omega), show (13 * b + c) / 13 = b by omega, show (13 * b + c) % 13 = c by omega]
  have hst' : ∀ i < n, ∃ v : List UInt8, v.length = 20 ∧
      streamCells (fun k ↦ (st k).eval ρ) i = cutWords (streamCut i) v := fun i hi ↦ by
    obtain ⟨v, hv, h⟩ := hst i hi
    refine ⟨v, hv, h ▸ ?_⟩
    unfold streamCells
    split <;> rfl
  exact satList_streamHash.mpr fun b hb ↦ (streamCmd_iff hn hb fun _ ↦ hw _ (by omega)).mpr
    ⟨holds_streamMsg hn hb h0 ht hst', hw b hb⟩

end Rows

end
end LeanVM.Guest.B1.Sig
