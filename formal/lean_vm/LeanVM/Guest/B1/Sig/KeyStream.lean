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

/-! ## The blocks as commands -/

variable {X : Type}

/-- Block `b ≥ 1`'s rate cell `j` (`stream_hash`'s `x[j]`): stream cell `17 b / 2 + j`, the grid's
if it is at most `last`, added to the state cell the block before wrote; past `last` the state
cell alone, cell `8` of the last block plus `CLOSE`. -/
def streamX (grid states : ℕ → Tm X) (last B b j : ℕ) : Tm X :=
  if 17 * b / 2 + j ≤ last then .add (grid (17 * b / 2 + j - gridStart)) (states (13 * (b - 1) + j))
  else if j = 8 ∧ b + 1 = B then .add (states (13 * (b - 1) + j)) kClose
  else states (13 * (b - 1) + j)

/-- Block `b ≥ 1`'s seventeen reads: the nine rate cells, the state's capacity, zero slots. -/
def streamIns (grid states : ℕ → Tm X) (last B b : ℕ) : List (Tm X) :=
  (List.range 9).map (streamX grid states last B b) ++
    (List.range 4).map (fun c => states (13 * (b - 1) + 9 + c)) ++ zeroRun

/-- Block `b ≥ 1`'s flags among `B`: its layout; the last places its value at byte `0`, the others
write their states in the next block's layout. -/
def streamFlags (B b : ℕ) : KeccakFlags :=
  if b + 1 = B then ⟨{ odd := inLayout b, place := some 0 }, by cases inLayout b <;> decide⟩
  else ⟨{ odd := inLayout b, state := true, outOdd := inLayout (b + 1) },
    by cases inLayout b <;> cases inLayout (b + 1) <;> decide⟩

/-- Block `b ≥ 1`'s command. -/
def streamBlock (grid states : ℕ → Tm X) (out : List (Tm X)) (last B b : ℕ) : Cmd X :=
  .keccak (streamIns grid states last B b)
    (if b + 1 = B then out else (List.range 13).map fun c => states (13 * b + c)) (streamFlags B b)

/-- Block `0`'s command: the value slots `vals 0..4`, the stream's cells `0` to `4` and the grid's
first four. -/
def streamFirst (c0 t kp : Tm X) (vals grid states : ℕ → Tm X) : Cmd X :=
  .keccak ([c0, t, kp, kn 0, kn 0, grid 0, grid 1, grid 2, grid 3] ++ zeroRun ++
    [vals 0, vals 1, vals 2, vals 3]) ((List.range 13).map states)
    ⟨{ val := true, state := true, outOdd := true }, by decide⟩

/-- **`stream_hash`'s commands**: `B` blocks. -/
def streamHash (c0 t kp : Tm X) (vals grid states : ℕ → Tm X) (out : List (Tm X)) (last B : ℕ) :
    List (Cmd X) :=
  streamFirst c0 t kp vals grid states ::
    (List.range' 1 (B - 1)).map (streamBlock grid states out last B)

/-- The stream's cells from `9` on under a valuation, `CLOSE` added at the last block's cell `8`. -/
def streamTail (ρ : X → E) (grid : ℕ → Tm X) (last B : ℕ) : List E :=
  (List.range (17 * (B - 1) / 2 + 8 - 8)).map fun i =>
    (if 9 + i ≤ last then (grid (9 + i - gridStart)).eval ρ else 0) +
      if 9 + i = 17 * (B - 1) / 2 + 8 then word (2 ^ 63) 0 else 0

/-- **The stream's cells `P`**: block `0`'s merged cells, then the tail. -/
def streamCells (ρ : X → E) (c0 t kp : Tm X) (vals grid : ℕ → Tm X) (last B : ℕ) : List E :=
  valBlock (c0.eval ρ) (t.eval ρ) (kp.eval ρ) ((grid 0).eval ρ) ((grid 1).eval ρ) ((grid 2).eval ρ)
    ((grid 3).eval ρ) ((vals 0).eval ρ) ((vals 1).eval ρ) ((vals 2).eval ρ) ((vals 3).eval ρ) ++
    streamTail ρ grid last B

/-! ## Sound -/

section Sound

variable {rd : Reader} {ρ : X → E} {c0 t kp : Tm X} {vals grid states : ℕ → Tm X} {out : List (Tm X)}
  {last B : ℕ}

theorem length_thBlock (c0 t a n1 s0 s1 u0 u1 : E) (rest : List E) :
    (thBlock c0 t a n1 s0 s1 u0 u1 rest).length = 42 + 20 + 20 + 6 + 8 + 16 * rest.length := by
  simp [thBlock, K.toBytes, wordBytes]
  omega

/-- A block with at least `136` bytes absorbs the same with anything after them. -/
theorem xorRate_append_of_le {bs : List UInt8} (h : 136 ≤ bs.length) (R : List UInt8) :
    xorRate zeroState (bs ++ R) = xorRate zeroState bs := by
  rw [← xorRate_take _ (bs ++ R), ← xorRate_take _ bs, List.take_append_of_le_length (by simpa [rate] using h)]

/-- The stream's cell `k` for `9 ≤ k ≤ 17 (B - 1) / 2 + 8`. -/
theorem streamCells_getD (ρ : X → E) (c0 t kp : Tm X) (vals grid : ℕ → Tm X) (last B : ℕ) {k : ℕ}
    (h9 : 9 ≤ k) (hk : k ≤ 17 * (B - 1) / 2 + 8) :
    (streamCells ρ c0 t kp vals grid last B).getD k 0 =
      (if k ≤ last then (grid (k - gridStart)).eval ρ else 0) +
        if k = 17 * (B - 1) / 2 + 8 then word (2 ^ 63) 0 else 0 := by
  have hl : (valBlock (c0.eval ρ) (t.eval ρ) (kp.eval ρ) ((grid 0).eval ρ) ((grid 1).eval ρ)
      ((grid 2).eval ρ) ((grid 3).eval ρ) ((vals 0).eval ρ) ((vals 1).eval ρ) ((vals 2).eval ρ)
      ((vals 3).eval ρ)).length = 9 := rfl
  unfold streamCells
  rw [List.getD_append_right _ _ _ _ (by omega)]
  simp only [hl, streamTail]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some, show 9 + (k - 9) = k by omega]

theorem streamCells_getD_eight (ρ : X → E) (c0 t kp : Tm X) (vals grid : ℕ → Tm X) (last B : ℕ) :
    (streamCells ρ c0 t kp vals grid last B).getD 8 0 = (grid 3).eval ρ := rfl

end Sound

end
end LeanVM.Guest.B1.Sig
