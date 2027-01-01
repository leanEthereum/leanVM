/-
  LeanVM.Guest.B1.Sig.Names

  The names of leanXMSS's reference function, each a variable of the guest's, and a key's stream as either
  scheme's words.
-/

module

public import LeanVM.Guest.Ref.Lang
public import LeanVM.Core.Value.KeccakWords
import Mathlib.Tactic.SplitIfs

/-!
# leanXMSS's names, and a key's stream

The reference function `XmssRef` names the words of `verify_lean_xmss`'s variables (`XName`; leanSPHINCS's are in
`SphNames`). The hinted ones carry the signature (`XmssSig`): its randomizer, its chain starts, its siblings, and the
key's stream, whose words are the chain ends, those a digit at its top leaves unwalked among them.

A run of words `buf[k]` is the name `buf k`; a value of `20` bytes is one word (`wordValue`). The stream's words
(`streamCells`) and the value they hold (`streamValue`) are both schemes'.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core.Value.Keccak

@[expose] public section

/-! ## leanXMSS -/

/-- The names of `verify_lean_xmss(signer)`. -/
inductive XName where
  /-- `signer`, the claim's pointer. -/
  | signer
  /-- `h[i]`, the claim's hint (`lx_claim`, `CLAIM_HINT` words). -/
  | h (i : ℕ)
  /-- `rnd[j]` (`lx_rand`): `R`'s first sixteen bytes, then its last four in `K`. -/
  | rnd (j : ℕ)
  /-- The output of the `range_row`. -/
  | spare
  /-- `his[w]`, the index above window `w` (`lx_index`). -/
  | his (w : ℕ)
  /-- `windows[w]`, window `w`'s bits in the exponent (`lx_windows`). -/
  | win (w : ℕ)
  /-- `windows[w]`'s range check: its complement (`j = 0`) and the two words it reads. -/
  | rcw (w j : ℕ)
  /-- `digest[0]`. -/
  | dig
  /-- `groups[g]`, digit group `g` in the exponent (`lx_digits`). -/
  | grp (g : ℕ)
  /-- `groups[g]`'s range check. -/
  | rc (g j : ℕ)
  /-- `starts[i]`, chain `i`'s hinted start (`wots_chain`). -/
  | start (i : ℕ)
  /-- The value chain `i` reaches after `u ≥ 1` steps in arm `v` of its group's dispatch. -/
  | cv (i v u : ℕ)
  /-- `stream[k]`, the one-time key's stream (`lx_stream`). -/
  | st (k : ℕ)
  /-- `digit_product` and `encoded` after group `g`. -/
  | prod (g : ℕ)
  | encd (g : ℕ)
  /-- `states[j]`, the key's blocks' states. -/
  | state (j : ℕ)
  /-- `cur[z]`, node `z` of the path below the root, node `0` the leaf. -/
  | cur (z : ℕ)
  /-- `sib[z]`, node `z`'s sibling (`lx_sibs`). -/
  | sib (z : ℕ)
  /-- `q[k]`, the windows' parts of the address words below them (`lx_q`). -/
  | q (k : ℕ)
  /-- A temporary of the reference function, numbered by its writer. -/
  | tmp (k : ℕ)
  deriving DecidableEq

/-! ## leanXMSS's digits -/

/-- Digit `j` of a byte `v` in base `4`, most significant first. -/
def byteDigit (v j : ℕ) : ℕ := v / 4 ^ (3 - j) % 4

/-- A byte's digit sum (the guest's `DIGIT_SUMS`). -/
def digitSum4 (v : ℕ) : ℕ := byteDigit v 0 + byteDigit v 1 + byteDigit v 2 + byteDigit v 3

/-! ## A key's stream

A key hashes `P ‖ A ‖ values`, the values of `20` bytes from byte `42`, in blocks of `136` bytes.
Its stream is the values' words: one a value, two for a value that a block boundary cuts. -/

/-- `stream_at(i)`: the stream's word that holds value `i`'s first byte. -/
def streamAt (i : ℕ) : ℕ := i + (42 + 20 * i) / 136

/-- `stream_cut(i)`: the bytes of value `i` in the block of its first byte when its last byte is in
the next block, else `0`. -/
def streamCut (i : ℕ) : ℕ :=
  if (42 + 20 * i) / 136 = (42 + 20 * i + 19) / 136 then 0 else 136 - (42 + 20 * i) % 136

/-- `stream_words(n)`: the words of a stream of `n` values. -/
def streamWords (n : ℕ) : ℕ := n + (42 + 20 * n - 1) / 136

/-- `stream_blocks(n)`: the blocks of a stream of `n` values, padded. -/
def streamBlocks (n : ℕ) : ℕ := (42 + 20 * n) / 136 + 1

/-- The words that hold a value `v`: one, or two when it is cut after `cut` bytes. -/
def cutWords (cut : ℕ) (v : List UInt8) : List E :=
  if cut = 0 then [valueWord v] else [wordOfBytes v 0 cut, wordOfBytes v cut 20]

/-- The value that the words `ws` hold, cut after `cut` bytes when `cut > 0`. -/
def cutValue (cut : ℕ) (ws : List E) : List UInt8 :=
  if cut = 0 then wordValue (ws.getD 0 0)
  else firstBytes cut (ws.getD 0 0) ++ firstBytes (20 - cut) (ws.getD 1 0)

/-- The words of the stream `st` that hold value `i`. -/
def streamCells {α : Type} (st : ℕ → α) (i : ℕ) : List α :=
  if streamCut i = 0 then [st (streamAt i)] else [st (streamAt i), st (streamAt i + 1)]

/-- Value `i` of the stream `st`. -/
def streamValue (st : ℕ → E) (i : ℕ) : List UInt8 := cutValue (streamCut i) (streamCells st i)

/-- The value of a value's word. -/
theorem wordValue_valueWord {v : List UInt8} (hv : v.length = 20) : wordValue (valueWord v) = v :=
  ((eq_valueWord_iff hv).mp rfl).2

/-- A value's word holds its twenty bytes. -/
theorem wordHolds_valueWord {v : List UInt8} (hv : v.length = 20) : WordHolds 20 (valueWord v) :=
  ((eq_valueWord_iff hv).mp rfl).1

theorem length_wordValue (w : E) : (wordValue w).length = 20 := length_firstBytes (by decide) w

theorem length_cutValue {cut : ℕ} (h : cut ≤ 20) (ws : List E) : (cutValue cut ws).length = 20 := by
  unfold cutValue
  split_ifs
  · exact length_wordValue _
  · rw [List.length_append, length_firstBytes (by omega), length_firstBytes (by omega)]
    omega

/-- A value is cut nowhere, or where the first word of input layouts `3` to `7` ends. -/
theorem streamCut_eq (i : ℕ) : streamCut i = 0 ∨ ∃ p : Fin 5, streamCut i = firstWordBytes p := by
  unfold streamCut
  split_ifs with h
  · exact .inl rfl
  · refine .inr ⟨⟨(136 - (42 + 20 * i) % 136 - 2) / 4, by omega⟩, ?_⟩
    simp only [firstWordBytes]
    omega

theorem streamCut_le (i : ℕ) : streamCut i ≤ 20 := by
  unfold streamCut
  split_ifs <;> omega

@[simp] theorem length_streamValue (st : ℕ → E) (i : ℕ) : (streamValue st i).length = 20 :=
  length_cutValue (streamCut_le i) _

/-- **A value's words are `cutWords` of it**, and hold it: `cutValue` reads it back. -/
theorem cutValue_cutWords {cut : ℕ} (h : cut ≤ 20) {v : List UInt8} (hv : v.length = 20) :
    cutValue cut (cutWords cut v) = v := by
  unfold cutValue cutWords
  split_ifs with h0
  · exact wordValue_valueWord hv
  · have h1 := (eq_wordOfBytes_iff (bs := v) (a := 0) (b := cut) (by omega) (by omega)).mp rfl
    have h2 := (eq_wordOfBytes_iff (bs := v) (a := cut) (b := 20) (by omega) (by omega)).mp rfl
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [show firstBytes cut _ = _ from h1.2, h2.2, List.drop_zero, ← hv, List.take_length,
      List.take_append_drop]

end
end LeanVM.Guest.B1.Sig
