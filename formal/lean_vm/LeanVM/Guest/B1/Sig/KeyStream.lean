/-
  LeanVM.Guest.B1.Sig.KeyStream

  `stream_hash`: a key's rows, a chain of `KECCAK` blocks over `EP0`, a T cell, the key pair's cell
  and a stream of cells, the first two values read from slots: their last output's value is
  `Th(P, A, values)` of the values the stream holds.
-/

module

public import LeanVM.Guest.B1.Sig.ThRow
public import LeanVM.Guest.B1.Sig.ClaimHint
import Mathlib.Data.List.GetD
import LeanVM.ToMathlib.List
import Mathlib.Tactic.FinCases

/-!
# A key's stream and its rows

A key hashes `P ‖ A ‖ values` (`P ‖ A` the 42-byte prefix, `values` its chain ends or FORS roots,
20 bytes each) in `B` blocks of one `KECCAK` each. Block `0` reads the first two values from two
value slots and the rest of its input from the stream's cells `5` to `8` (`valBlock`); block `b`
reads its nine cells from stream cell `17 b / 2` in the layout of `b`'s parity, XORed into the
state the block before wrote (`KeyIns`); each block but the last writes its state in the next
block's layout, the last its value at byte `0`. `streamChain_sound`: the last output's value is
that of `B` blocks absorbed from the zero state over the cells `P`, whose first nine are block
`0`'s `valBlock`. Hence the truncated hash of the key's input when `P`'s bytes are its padded
input (`keyHash`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Value.Keccak LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-! ## The blocks -/

/-- The state cells block `k` adds its cells to: none for the first, else the cells the block
before wrote. -/
def prevCells (outs : ℕ → List E) (k : ℕ) (c : ℕ) : E := if k = 0 then 0 else (outs (k - 1)).getD c 0

/-- **Block `k ≥ 1`'s reads** `ins`: its rate cells are `P`'s nine from cell `17 k / 2` XORed into
the state cells `prev`, its capacity cells the state's, its value slots zero. -/
structure KeyIns (P : List E) (prev : ℕ → E) (k : ℕ) (ins : List E) : Prop where
  rate : ∀ c : Fin 13, c.val < 9 → cells13 ins c = P.getD (17 * k / 2 + c) 0 + prev c
  cap : ∀ c : Fin 13, 9 ≤ c.val → cells13 ins c = prev c
  slots : ∀ j : Fin 4, ins.getD (13 + j) 0 = 0

/-- A block's reads have zero top limbs when `P`'s cells and the state cells do. -/
theorem KeyIns.tops {P : List E} {prev : ℕ → E} {k : ℕ} {ins : List E} (h : KeyIns P prev k ins)
    (hP : ∀ i, (P.getD i 0).limb 2 = 0) (hprev : ∀ c < 13, (prev c).limb 2 = 0) : TopsZero (cellsOf ins) :=
  fun c ↦ by
  show (ins.getD c.val 0).limb 2 = 0
  by_cases hc : c.val < 13
  · change (cells13 ins ⟨c.val, hc⟩).limb 2 = 0
    by_cases h9 : c.val < 9
    · rw [h.rate _ h9, limb_add, hP, hprev _ hc, add_zero]
    · rw [h.cap _ (by simp only; omega)]
      exact hprev _ hc
  · have hs := h.slots ⟨c.val - 13, by omega⟩
    simp only [show 13 + (c.val - 13) = c.val by omega] at hs
    rw [hs]
    exact limb_zero 2

/-- **The blocks' flags**: block `0` writes its thirteen state cells in the odd layout; every other
block reads no value, in the layout of its parity; each but the last writes its thirteen state
cells in the next block's layout, the last its value at byte `0`. -/
structure KeyFlags (B : ℕ) (f : ℕ → KeccakFlags) : Prop where
  val : ∀ k, 1 ≤ k → k < B → (f k).val = false
  odd : ∀ k, 1 ≤ k → k < B → (f k).odd = inLayout k
  place : ∀ k, k + 1 < B → (f k).place = none
  state : ∀ k, k + 1 < B → (f k).state = true
  outOdd : ∀ k, k + 1 < B → (f k).outOdd = inLayout (k + 1)
  last : (f (B - 1)).place = some 0

variable {P : List E} {B : ℕ} {f : ℕ → KeccakFlags} {ins outs : ℕ → List E}

/-- The cells of block `k`'s input: the state `S` it continues plus `P`'s nine cells. -/
theorem keyIns_cells {k : ℕ} {prev : ℕ → E} {is : List E} (h : KeyIns P prev k is) {S : KeccakState}
    {odd : Bool} (hS : ∀ c : Fin 13, prev c = cellsOfState S odd c) (c : Fin 13) :
    cells13 is c = cellsOfState S odd c +
      if c.val < 9 then (P.drop (17 * k / 2)).getD c 0 else 0 := by
  by_cases hc : c.val < 9
  · rw [h.rate c hc, hS, ite_eq_left hc, List.getD_drop, add_comm]
  · rw [h.cap c (by omega), hS, ite_eq_right hc, add_zero]

/-- **A key's rows, sound**: the last block's value is that of `B` blocks of `P` absorbed from the
zero state, when block `0` writes the state of its first block of `P` (`h0`). -/
theorem streamChain_sound (hB : 1 < B) (hf : KeyFlags B f)
    (h0 : KeccakWrites (f 0) (absorbBlock zeroState (blockBytes false P)) (outs 0))
    (h0p : (f 0).place = none) (h0s : (f 0).state = true) (h0o : (f 0).outOdd = true)
    (hin : ∀ k, 1 ≤ k → k < B → KeyIns P (prevCells outs k) k (ins k))
    (hrow : ∀ k, 1 ≤ k → k < B → KeccakHolds (f k) (ins k) (outs k)) :
    placedBytes 0 (outs (B - 1)) = outputValue (absorbChunks B zeroState (cellsBytes P)) := by
  let O : ℕ → KeccakState := fun k ↦
    if k = 0 then absorbBlock zeroState (blockBytes false P)
    else keccakF1600 (stateOfCells (cells13 (ins k)) (f k).odd)
  have hw : ∀ k < B, KeccakWrites (f k) (O k) (outs k) := fun k hk ↦ by
    by_cases hk0 : k = 0
    · subst hk0; simpa [O] using h0
    · simp only [O, hk0, ↓reduceIte]
      exact (hrow k (by omega) hk).out_plain (hf.val k (by omega) hk)
  have hO : ∀ k < B, O k = absorbBlock (chainPrev zeroState O k)
      (blockBytes (inLayout k) (P.drop (17 * k / 2))) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp [O, chainPrev, inLayout]
    · have hprev : ∀ c : Fin 13, prevCells outs k c = cellsOfState (chainPrev zeroState O k) (inLayout k) c := by
        intro c
        rw [prevCells, ite_eq_right hk0, chainPrev, ite_eq_right hk0]
        by_cases hk1 : k - 1 = 0
        · have : k = 1 := by omega
          subst this
          have e := (hw 0 (by omega))
          unfold KeccakWrites at e
          rw [h0p, h0o] at e
          rw [e c (by simp [KeccakFlagBits.written, h0p, h0s])]
          simp [inLayout]
        · rw [(hw (k - 1) (by omega)).cell_all (hf.place _ (by omega)) (hf.state _ (by omega)) c,
            hf.outOdd _ (by omega), show k - 1 + 1 = k by omega]
      simp only [O, hk0, ↓reduceIte]
      rw [hf.odd k (by omega) hk]
      exact keccak_block (keyIns_cells (hin k (by omega) hk) hprev)
  have hl := chain_last hO (show 0 < B by omega)
  have hp := (hw (B - 1) (by omega)).placed hf.last
  rw [hp, hl]

/-- **The truncated hash of a key's input**: `B` blocks of its padded input. -/
theorem keyHash {input : List UInt8} (hP : (cellsBytes P).take (rate * B) = padBytes input)
    (hB : input.length / rate + 1 = B) :
    outputValue (absorbChunks B zeroState (cellsBytes P)) = kHash input := by
  rw [← absorbChunks_take, hP, outputValue_eq_take, ← hB, ← keccak256_eq_absorbChunks]
  rfl

end
end LeanVM.Guest.B1.Sig
