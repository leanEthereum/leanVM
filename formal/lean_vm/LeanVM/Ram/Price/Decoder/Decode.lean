module

public import LeanVM.Ram.Price.Decoder.Replay

/-!
# The fast decoder's prices

**`decodeR.priceModel_le`**: the fast decoder (`Guest/DecodeR/Decode.lean`) on the RAM, its
readers' price `R` a parameter (`decSeed`, `decStmt`, `decWitN`, `mainValWith`, being redone to
read frames through the table), `Dl` the price of the fallback logarithm `dl₀`:

  `decodeR.priceModel ≤ (1683643 + 16·Dl)·S + 746·2^κ + (746·2^ℓ + 1678817 + 16·Dl) + R`,

`S` the steps, `2^κ` the memory's words, `ℓ` the program's log-size (`19` for the guest:
`decodeR.priceModel_le_guest`). The terms:

* `746` a power of `g` in the lane table (`fillLanes`, its size `2^max(κ, ℓ) ≤ 2^κ + 2^ℓ`);
* per step at most `1683643 + 16·Dl`: the step `5145`, the state filed `1678093 + 16·Dl`, which
  is the pc table's lookup `134521` and at most two functions entered at the pc, each `771442 +
  8·Dl`: its key's words read `477094` (`66` words at `6764`, of which `4945` the power `g^o` by
  squaring), the map's read and write `87194 + 87120` (each packing the key again, `49835`), the
  precondition `119445 + 8·Dl`.

The readers reach frames through `framesR d L` (`Decode.lean`): a lookup of a key of `w` words
costs at most `6w² + 1341w + 2213` (`framesR.priceModel_le`), a word read at an offset below `2^W`
at most `Lc + 688·W + 1756` (`framesR.wordPriceModel_le`), `Lc` the frame cells' lookup.
-/

namespace LeanVM.Guest.Fast

open LeanVM.Ram

@[expose] public section

/-- `canonIndex j`: `isFunctionIndex j` (two comparisons, `&&`), the `if`. -/
def canonIndex.priceModel : ℕ :=
  Price.call 1 + 2 * Glue.wide + Price.case + Price.body + Price.case + Price.body

end

end LeanVM.Guest.Fast

namespace LeanVM.Guest.DecodeR

open LeanVM.Ram LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Located
open LeanVM.Guest.Fast

@[expose] public section

/-! ## The frame map -/

/-- **`framesR d L j args rets`, the frame's lookup**: the callee's canonical index, the call's
key, the map's read, the closure reading the frame. -/
def framesR.priceModel (j : ℕ) (args rets : List E) : ℕ :=
  Price.call 1 + canonIndex.priceModel + Price.call 3 +
    callKey.priceModel args.length rets.length + Price.call 2 +
    emGet.priceModel (callKey (canonIndex j) args rets) + Price.letIn + Price.case +
    Price.fields 1 + Price.closure 4 + Price.body

/-- **A frame's lookup, its key of `w ≤ 94` words: at most `6w² + 1341w + 2213`.** -/
theorem framesR.priceModel_le (j : ℕ) {args rets : List E}
    (hw : args.length + rets.length ≤ 94) :
    framesR.priceModel j args rets ≤ 6 * ((args.length + rets.length) *
      (args.length + rets.length)) + 1341 * (args.length + rets.length) + 2213 := by
  have hk := keyOk_callKey ((canonIndex_lt j).trans nFns_lt) args rets
  have hl : (callKey (canonIndex j) args rets).2.1.length +
      (callKey (canonIndex j) args rets).2.2.length = args.length + rets.length := by
    simp [callKey]
  have h := emGet.priceModel_le hk (by rw [hl]; exact hw)
  rw [hl] at h
  simp only [framesR.priceModel, canonIndex.priceModel, callKey.priceModel_eq, Glue.values]
  omega

/-- **A word of the frame `framesR` found**: the callee's index again, `v`'s cell (its price
`Lc`: the frame cells' lookup `(certOf ·).locs.getD`), `wordWith` at the reader. -/
def framesR.wordPriceModel (Lc o : ℕ) : ℕ :=
  Price.capture 4 + Price.call 1 + canonIndex.priceModel + Lc + Price.field + Price.call 3 +
    wordWith.priceModel rdApp o + Price.body

/-- **A frame's word at an offset below `2^W`: at most `Lc + 688·W + 1756`.** -/
theorem framesR.wordPriceModel_le (Lc : ℕ) {o W : ℕ} (ho : o < 2 ^ W) :
    framesR.wordPriceModel Lc o ≤ Lc + 688 * W + 1756 := by
  have := Cost.powSq.priceModel_le W o ho
  rw [powSq_values.1, powSq_values.2] at this
  simp only [framesR.wordPriceModel, canonIndex.priceModel, wordWith.priceModel, app_values,
    Glue.values]
  omega

/-! ## The decoder -/

/-- **`decodeR D dl₀ prog L S`**, its readers' price `R`: the table's size `2^max(κ, ℓ)`, the
fill, the replay of `S` steps from the initial state, the readers, the decoding's record. -/
noncomputable def decodeR.priceModel (Dl : ℕ) (dl₀ : K → Option ℕ) (prog : LeanIsaProgram)
    {κ : ℕ} (L : MemoryImage κ) (S R : ℕ) : ℕ :=
  2 * Glue.wide + Price.case + Price.field + Price.call 4 +
    fillLanes.priceModel (2 ^ max κ prog.logSize) + Price.letIn + Price.call 7 +
    replayR.priceModel Dl dl₀ prog L S (fillLanes (2 ^ max κ prog.logSize) (DictLike.empty : Dict)
      1 0) Registers.initial + Price.letIn + R + Price.ctor 3 + Price.body

theorem pow_max_le (a b : ℕ) : 2 ^ max a b ≤ 2 ^ a + 2 ^ b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact Nat.le_add_left _ _
  · rw [max_eq_left h]; exact Nat.le_add_right _ _

/-- **The fast decoder's price**: `(1683643 + 16·Dl)` a step, `746` a word of memory and of
code, `1678817 + 16·Dl` once, and the readers'. -/
theorem decodeR.priceModel_le (Dl : ℕ) (dl₀ : K → Option ℕ) (prog : LeanIsaProgram) {κ : ℕ}
    (L : MemoryImage κ) (S R : ℕ) :
    decodeR.priceModel Dl dl₀ prog L S R ≤
      (1683643 + 16 * Dl) * S + 746 * 2 ^ κ + (746 * 2 ^ prog.logSize + 1678817 + 16 * Dl) +
        R := by
  have h1 := replayR.priceModel_le Dl dl₀ prog L S
    (fillLanes (2 ^ max κ prog.logSize) (DictLike.empty : Dict) 1 0) Registers.initial
  have h2 := pow_max_le κ prog.logSize
  simp only [decodeR.priceModel, fillLanes.priceModel_eq, Glue.values]
  omega

/-- **The guest's fast decoder** (`ℓ = 19`): `C₁ = 1683643 + 16·Dl` a step, `C₂ = 746` a word,
`C₃ = 392797665 + 16·Dl`. -/
theorem decodeR.priceModel_le_guest (Dl : ℕ) (dl₀ : K → Option ℕ) {κ : ℕ} (L : MemoryImage κ)
    (S R : ℕ) :
    decodeR.priceModel Dl dl₀ guestProgram L S R ≤
      (1683643 + 16 * Dl) * S + 746 * 2 ^ κ + (392797665 + 16 * Dl) + R := by
  have := decodeR.priceModel_le Dl dl₀ guestProgram L S R
  rw [guest_logSize] at this
  omega

end

end LeanVM.Guest.DecodeR
