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
value slots and the rest of its input from the stream's cells `5` to `8`, the grid's cells `1` to `4`
(`valBlock`), its cell `4`, the grid's cell `0`, being zero; block `b`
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
          rw [e c (by rw [written_of_state h0p h0s]; exact c.isLt)]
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

/-- Block `0`'s command: the value slots `vals 0..4`, the stream's cells `0` to `3` and the grid's
first five. -/
def streamFirst (c0 t kp : Tm X) (vals grid states : ℕ → Tm X) : Cmd X :=
  .keccak ([c0, t, kp, kn 0, grid 0, grid 1, grid 2, grid 3, grid 4] ++ zeroRun ++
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
  valBlock (c0.eval ρ) (t.eval ρ) (kp.eval ρ) ((grid 1).eval ρ) ((grid 2).eval ρ) ((grid 3).eval ρ)
    ((grid 4).eval ρ) ((vals 0).eval ρ) ((vals 1).eval ρ) ((vals 2).eval ρ) ((vals 3).eval ρ) ++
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
  have hl : (valBlock (c0.eval ρ) (t.eval ρ) (kp.eval ρ) ((grid 1).eval ρ) ((grid 2).eval ρ)
      ((grid 3).eval ρ) ((grid 4).eval ρ) ((vals 0).eval ρ) ((vals 1).eval ρ) ((vals 2).eval ρ)
      ((vals 3).eval ρ)).length = 9 := rfl
  unfold streamCells
  rw [List.getD_append_right _ _ _ _ (by omega)]
  simp only [hl, streamTail]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some, show 9 + (k - 9) = k by omega]

theorem streamCells_getD_eight (ρ : X → E) (c0 t kp : Tm X) (vals grid : ℕ → Tm X) (last B : ℕ) :
    (streamCells ρ c0 t kp vals grid last B).getD 8 0 = (grid 4).eval ρ := rfl

/-- Every command of a mapped list holds. -/
theorem satList_mapCmd {α : Type} {F : α → Cmd X} {rd : Reader} {ρ : X → E} :
    ∀ {l : List α}, Cmd.SatList rd ρ (l.map F) ↔ ∀ a ∈ l, (F a).Sat rd ρ
  | [] => by simp [Cmd.SatList]
  | a :: l => by
    rw [List.map_cons, Cmd.satList_cons, satList_mapCmd]
    simp

/-- Block `0`'s reads, evaluated, when the grid's cell `0` is zero: `valWords`. -/
theorem streamFirst_ins (hg0 : (grid 0).eval ρ = word 0 0) :
    ([c0, t, kp, kn 0, grid 0, grid 1, grid 2, grid 3, grid 4] ++ zeroRun ++
      [vals 0, vals 1, vals 2, vals 3]).map (Tm.eval ρ) =
    valWords (c0.eval ρ) (t.eval ρ) (kp.eval ρ) ((grid 1).eval ρ) ((grid 2).eval ρ) ((grid 3).eval ρ)
      ((grid 4).eval ρ) ((vals 0).eval ρ) ((vals 1).eval ρ) ((vals 2).eval ρ) ((vals 3).eval ρ) := by
  simp only [List.map_append, List.map_cons, List.map_nil, valWords, zeroRun, kn, Tm.eval, hg0]
  rfl

/-- The flags of block `k` of `B`: block `0`'s, then `streamFlags`. -/
def streamFlagsAll (B k : ℕ) : KeccakFlags :=
  if k = 0 then ⟨{ val := true, state := true, outOdd := true }, by decide⟩ else streamFlags B k

/-- The output cells of block `k` of `B`, evaluated. -/
def streamOuts (ρ : X → E) (states : ℕ → Tm X) (out : List (Tm X)) (B k : ℕ) : List E :=
  (if k + 1 = B then out else (List.range 13).map fun c => states (13 * k + c)).map (Tm.eval ρ)

theorem streamFlagsAll_keyFlags (B : ℕ) (hB : 1 < B) : KeyFlags B (streamFlagsAll B) where
  val k h1 _ := by simp only [streamFlagsAll, show k ≠ 0 by omega, ↓reduceIte, streamFlags]; split <;> rfl
  odd k h1 _ := by simp only [streamFlagsAll, show k ≠ 0 by omega, ↓reduceIte, streamFlags]; split <;> rfl
  place k hk := by
    by_cases h0 : k = 0
    · subst h0; rfl
    · simp only [streamFlagsAll, h0, ↓reduceIte, streamFlags, show k + 1 ≠ B by omega]
  state k hk := by
    by_cases h0 : k = 0
    · subst h0; rfl
    · simp only [streamFlagsAll, h0, ↓reduceIte, streamFlags, show k + 1 ≠ B by omega]
  outOdd k hk := by
    by_cases h0 : k = 0
    · subst h0; rfl
    · simp only [streamFlagsAll, h0, ↓reduceIte, streamFlags, show k + 1 ≠ B by omega]
  last := by
    simp only [streamFlagsAll, show B - 1 ≠ 0 by omega, ↓reduceIte, streamFlags,
      show B - 1 + 1 = B by omega]

/-- Block `k ≥ 1`'s reads, evaluated: its rate cells are `streamX`. -/
theorem streamIns_rate (ρ : X → E) (grid states : ℕ → Tm X) (last B k : ℕ) {c : ℕ} (hc : c < 9) :
    ((streamIns grid states last B k).map (Tm.eval ρ)).getD c 0 =
      (streamX grid states last B k c).eval ρ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, streamIns, List.append_assoc,
    List.getElem?_append_left (by simpa using hc), List.getElem?_map, List.getElem?_range hc]
  rfl

theorem streamIns_cap (ρ : X → E) (grid states : ℕ → Tm X) (last B k : ℕ) {c : ℕ} (h9 : 9 ≤ c)
    (hc : c < 13) :
    ((streamIns grid states last B k).map (Tm.eval ρ)).getD c 0 =
      (states (13 * (k - 1) + c)).eval ρ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, streamIns, List.append_assoc,
    List.getElem?_append_right (by simp; omega),
    List.getElem?_append_left (by simp; omega), List.getElem?_map]
  simp only [List.length_map, List.length_range, List.getElem?_range (show c - 9 < 4 by omega)]
  simp only [Option.map_some, Option.getD_some, show 9 + (c - 9) = c by omega, add_assoc]

theorem streamIns_slot (ρ : X → E) (grid states : ℕ → Tm X) (last B k : ℕ) {j : ℕ} (hj : j < 4) :
    ((streamIns grid states last B k).map (Tm.eval ρ)).getD (13 + j) 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, streamIns,
    List.getElem?_append_right (by simp)]
  simp only [List.length_append, List.length_map, List.length_range, zeroRun]
  rw [show 9 + 4 = 13 by rfl, show 13 + j - 13 = j by omega]
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> rfl

/-- The stream's cell `k` for `8 ≤ k ≤ 17 (B - 1) / 2 + 8`, the same formula. -/
theorem streamCells_getD' (hB : 1 < B) (hl8 : 8 ≤ last) {k : ℕ} (h8 : 8 ≤ k)
    (hk : k ≤ 17 * (B - 1) / 2 + 8) :
    (streamCells ρ c0 t kp vals grid last B).getD k 0 =
      (if k ≤ last then (grid (k - gridStart)).eval ρ else 0) +
        if k = 17 * (B - 1) / 2 + 8 then word (2 ^ 63) 0 else 0 := by
  by_cases h9 : 9 ≤ k
  · exact streamCells_getD ρ c0 t kp vals grid last B h9 hk
  · have : k = 8 := by omega
    subst this
    rw [streamCells_getD_eight, ite_eq_left (by omega), ite_eq_right (by omega), add_zero]
    rfl

theorem prevCells_streamOuts {k c : ℕ} (hk1 : 1 ≤ k) (hkB : k < B) (hc : c < 13) :
    prevCells (streamOuts ρ states out B) k c = (states (13 * (k - 1) + c)).eval ρ := by
  rw [prevCells, ite_eq_right (by omega), streamOuts, ite_eq_right (by omega),
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_range hc]
  rfl

/-- Block `k ≥ 1`'s rate cell `j`, evaluated: the stream's cell plus the state's. -/
theorem streamX_eval (hB : 1 < B) (hl8 : 8 ≤ last) (hlt : last < 17 * (B - 1) / 2 + 8) {k j : ℕ}
    (hk1 : 1 ≤ k) (hkB : k < B) (hj : j < 9) :
    (streamX grid states last B k j).eval ρ =
      (streamCells ρ c0 t kp vals grid last B).getD (17 * k / 2 + j) 0 +
        (states (13 * (k - 1) + j)).eval ρ := by
  rw [streamCells_getD' hB hl8 (by omega) (by omega)]
  unfold streamX
  by_cases h1 : 17 * k / 2 + j ≤ last
  · have hne : 17 * k / 2 + j ≠ 17 * (B - 1) / 2 + 8 := by omega
    simp only [ite_eq_left h1, ite_eq_right hne, add_zero]
    rfl
  · by_cases h2 : j = 8 ∧ k + 1 = B
    · have he : 17 * k / 2 + j = 17 * (B - 1) / 2 + 8 := by omega
      simp only [ite_eq_right h1, ite_eq_left h2, ite_eq_left he, zero_add]
      show _ + _ = _ + _
      rw [add_comm]
      rfl
    · have hne : 17 * k / 2 + j ≠ 17 * (B - 1) / 2 + 8 := by omega
      simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right hne, zero_add, add_zero]

theorem streamIns_keyIns (hB : 1 < B) (hl8 : 8 ≤ last) (hlt : last < 17 * (B - 1) / 2 + 8) {k : ℕ}
    (hk1 : 1 ≤ k) (hkB : k < B) :
    KeyIns (streamCells ρ c0 t kp vals grid last B) (prevCells (streamOuts ρ states out B) k) k
      ((streamIns grid states last B k).map (Tm.eval ρ)) where
  rate c hc := by
    show ((streamIns grid states last B k).map (Tm.eval ρ)).getD c.val 0 = _
    rw [streamIns_rate ρ grid states last B k hc, streamX_eval hB hl8 hlt hk1 hkB hc,
      prevCells_streamOuts hk1 hkB c.isLt]
  cap c hc := by
    show ((streamIns grid states last B k).map (Tm.eval ρ)).getD c.val 0 = _
    rw [streamIns_cap ρ grid states last B k hc c.isLt, prevCells_streamOuts hk1 hkB c.isLt]
  slots j := by
    simpa using streamIns_slot ρ grid states last B k j.isLt

theorem streamOuts_zero (hB : 1 < B) :
    streamOuts ρ states out B 0 = ((List.range 13).map states).map (Tm.eval ρ) := by
  simp [streamOuts, show 0 + 1 ≠ B by omega]

/-- **`stream_hash`, sound**: when its commands hold, the output cells hold, at byte `0`, the value
of `B` blocks absorbed from the zero state over the cells `streamCells`. -/
theorem streamHash_sound (hB : 1 < B) (hBo : (B - 1) % 2 = 0) (hl8 : 8 ≤ last)
    (hlt : last < 17 * (B - 1) / 2 + 8) (hg0 : (grid 0).eval ρ = word 0 0)
    (h : Cmd.SatList rd ρ (streamHash c0 t kp vals grid states out last B)) :
    placedBytes 0 (out.map (Tm.eval ρ)) =
      outputValue (absorbChunks B zeroState (cellsBytes (streamCells ρ c0 t kp vals grid last B))) := by
  rw [streamHash, Cmd.satList_cons, satList_mapCmd] at h
  obtain ⟨h0, hr⟩ := h
  have h0' : KeccakWrites (streamFlagsAll B 0)
      (absorbBlock zeroState (blockBytes false (streamCells ρ c0 t kp vals grid last B)))
      (streamOuts ρ states out B 0) := by
    obtain ⟨-, -, hk⟩ := h0
    have hk' : KeccakHolds ⟨{ val := true, state := true, outOdd := true }, by decide⟩
        (valWords (c0.eval ρ) (t.eval ρ) (kp.eval ρ) ((grid 1).eval ρ) ((grid 2).eval ρ)
          ((grid 3).eval ρ) ((grid 4).eval ρ) ((vals 0).eval ρ) ((vals 1).eval ρ) ((vals 2).eval ρ)
          ((vals 3).eval ρ))
        (((List.range 13).map states).map (Tm.eval ρ)) := by
      rw [← streamFirst_ins hg0]
      exact hk
    obtain ⟨-, ⟨ha, h5, hs, hu⟩, hw⟩ := (valRow_iff rfl).mp hk'
    rw [streamOuts_zero hB]
    have e : blockBytes false (streamCells ρ c0 t kp vals grid last B) =
        thBlock (c0.eval ρ) (t.eval ρ) (kp.eval ρ) ((grid 1).eval ρ) ((vals 0).eval ρ)
          ((vals 1).eval ρ) ((vals 2).eval ρ) ((vals 3).eval ρ)
          [(grid 2).eval ρ, (grid 3).eval ρ, (grid 4).eval ρ] ++
        cellsBytes (streamTail ρ grid last B) := by
      rw [← blockBytes_valBlock ha h5 hs hu]
      simp only [blockBytes, Bool.false_eq_true, ↓reduceIte, streamCells, cellsBytes_append]
    have hlen := length_thBlock (c0.eval ρ) (t.eval ρ) (kp.eval ρ) ((grid 1).eval ρ) ((vals 0).eval ρ)
      ((vals 1).eval ρ) ((vals 2).eval ρ) ((vals 3).eval ρ)
      [(grid 2).eval ρ, (grid 3).eval ρ, (grid 4).eval ρ]
    rw [e, absorbBlock_eq, xorRate_append_of_le (by simp at hlen; omega)]
    exact hw
  have key := streamChain_sound (P := streamCells ρ c0 t kp vals grid last B) (B := B)
    (f := streamFlagsAll B) (ins := fun k ↦ (streamIns grid states last B k).map (Tm.eval ρ))
    (outs := streamOuts ρ states out B) hB (streamFlagsAll_keyFlags B hB) h0' rfl rfl rfl
    (fun k hk1 hkB ↦ streamIns_keyIns hB hl8 hlt hk1 hkB)
    (fun k hk1 hkB ↦ by
      have hs := hr k (List.mem_range'_1.mpr ⟨hk1, by omega⟩)
      simp only [streamFlagsAll, show k ≠ 0 by omega, ↓reduceIte]
      exact hs.2.2)
  rw [← key, streamOuts, ite_eq_left (by omega)]

/-! ## The padded input -/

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
        rw [getD_append_right' (le_refl _), Nat.sub_self, ite_eq_left rfl,
          ite_eq_right (by simp only [rate]; omega), getD_of_length_le (le_refl _)]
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

/-! ## The stream's bytes -/

/-- The key's grid, the stream's cells `4` to `last`, evaluated. -/
def streamGrid (ρ : X → E) (grid : ℕ → Tm X) (last : ℕ) : List E :=
  (List.range (last + 1 - gridStart)).map fun k => (grid k).eval ρ

/-- The closing cell `CLOSE`'s bytes: byte `7` is `0x80`. -/
theorem cellBytes_close : cellBytes (word (2 ^ 63) 0) = List.replicate 7 0 ++ 0x80 :: List.replicate 8 0 := by
  native_decide

theorem cellsBytes_replicate_zero' (n : ℕ) :
    cellsBytes (List.replicate n (0 : E)) = List.replicate (16 * n) 0 := by
  have h0 : cellBytes (0 : E) = List.replicate 16 0 := rfl
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, cellsBytes_cons, ih, h0, show 16 * (n + 1) = 16 + 16 * n by omega,
      List.replicate_add]

theorem range_add_succ (a m : ℕ) :
    List.range (a + (m + 1)) = List.range a ++ ((List.range m).map (a + ·) ++ [a + m]) := by
  rw [List.range_add, List.range_succ, List.map_append]
  simp

/-- The stream's cells past the first nine: the grid's from cell `9` to `last`, zeros, `CLOSE`. -/
theorem streamTail_eq (hl8 : 8 ≤ last) (hlt : last < 17 * (B - 1) / 2 + 8) :
    streamTail ρ grid last B =
      (List.range (last - 8)).map (fun i => (grid (5 + i)).eval ρ) ++
        (List.replicate (17 * (B - 1) / 2 + 8 - last - 1) 0 ++ [word (2 ^ 63) 0]) := by
  unfold streamTail
  rw [show 17 * (B - 1) / 2 + 8 - 8 = (last - 8) + ((17 * (B - 1) / 2 + 8 - last - 1) + 1) by omega,
    range_add_succ]
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
  congr 1
  · refine List.map_congr_left fun i hi ↦ ?_
    have hi := List.mem_range.mp hi
    simp only [ite_eq_left (show 9 + i ≤ last by omega),
      ite_eq_right (show 9 + i ≠ 17 * (B - 1) / 2 + 8 by omega), add_zero,
      show 9 + i - gridStart = 5 + i by simp only [gridStart]; omega]
  · congr 1
    · rw [List.eq_replicate_iff]
      simp only [List.length_map, List.length_range, List.mem_map, List.mem_range]
      refine ⟨trivial, ?_⟩
      rintro _ ⟨i, hi, rfl⟩
      simp only [Function.comp, ite_eq_right (show ¬ 9 + (last - 8 + i) ≤ last by omega),
        ite_eq_right (show 9 + (last - 8 + i) ≠ 17 * (B - 1) / 2 + 8 by omega), add_zero]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), zero_add]

theorem length_toBytes (k : K) : (K.toBytes k).length = 8 := by simp [K.toBytes]

theorem streamGrid_eq (hl8 : 8 ≤ last) :
    streamGrid ρ grid last =
      [(grid 0).eval ρ, (grid 1).eval ρ, (grid 2).eval ρ, (grid 3).eval ρ, (grid 4).eval ρ] ++
        (List.range (last - 8)).map (fun i => (grid (5 + i)).eval ρ) := by
  unfold streamGrid
  rw [show last + 1 - gridStart = 5 + (last - 8) by simp only [gridStart]; omega, List.range_add,
    List.map_append, List.map_map]
  rfl

/-- **The stream's bytes**: the key's input from its first byte (`thPre`, the two slots' values,
the grid's bytes from its byte `18`), then zeros to the closing byte `0x80` of the last block, whose
cell is `CLOSE`'s. Block `0`'s conditions are `valRow_iff`'s. -/
theorem streamCells_bytes (hl8 : 8 ≤ last) (hlt : last < 17 * (B - 1) / 2 + 8)
    (ha : (((kp.eval ρ).limb 1).lane >>> 16 = 0)) (h5 : (((grid 1).eval ρ).limb 0).lane &&& 0xFFFF = 0)
    (hs : SlotTail ((vals 1).eval ρ)) (hu : SlotTail ((vals 3).eval ρ)) :
    cellsBytes (streamCells ρ c0 t kp vals grid last B) =
      thPre (c0.eval ρ) (t.eval ρ) (kp.eval ρ) ++ slotValue ((vals 0).eval ρ) ((vals 1).eval ρ) ++
        slotValue ((vals 2).eval ρ) ((vals 3).eval ρ) ++ (cellsBytes (streamGrid ρ grid last)).drop 18 ++
        (List.replicate (16 * (17 * (B - 1) / 2 + 8 - last) - 9) 0 ++ 0x80 :: List.replicate 8 0) := by
  have e := blockBytes_valBlock (c0 := c0.eval ρ) (t := t.eval ρ) (a := kp.eval ρ)
    (n1 := (grid 1).eval ρ) (n2 := (grid 2).eval ρ) (n3 := (grid 3).eval ρ) (n4 := (grid 4).eval ρ)
    (s0 := (vals 0).eval ρ) (s1 := (vals 1).eval ρ) (u0 := (vals 2).eval ρ) (u1 := (vals 3).eval ρ)
    ha h5 hs hu
  simp only [blockBytes, Bool.false_eq_true, ↓reduceIte] at e
  have hsg : (cellsBytes (streamGrid ρ grid last)).drop 18 =
      (cellsBytes ([(grid 1).eval ρ, (grid 2).eval ρ, (grid 3).eval ρ, (grid 4).eval ρ] ++
        (List.range (last - 8)).map (fun i => (grid (5 + i)).eval ρ))).drop 2 := by
    rw [streamGrid_eq hl8, List.cons_append, cellsBytes_cons,
      show 18 = (cellBytes ((grid 0).eval ρ)).length + 2 by simp, List.drop_append]
    simp
  rw [streamCells, cellsBytes_append, e, streamTail_eq hl8 hlt, hsg, cellsBytes_append,
    cellsBytes_append, cellsBytes_append, thBlock]
  have hc : cellsBytes (List.replicate (17 * (B - 1) / 2 + 8 - last - 1) (0 : E)) ++
      cellsBytes [word (2 ^ 63) 0] =
      List.replicate (16 * (17 * (B - 1) / 2 + 8 - last) - 9) 0 ++ 0x80 :: List.replicate 8 0 := by
    rw [cellsBytes_replicate_zero', cellsBytes_cons, cellsBytes_nil, cellBytes_close, List.append_nil,
      ← List.append_assoc, ← List.replicate_add, show 16 * (17 * (B - 1) / 2 + 8 - last - 1) + 7 =
        16 * (17 * (B - 1) / 2 + 8 - last) - 9 by omega]
  rw [hc]
  simp only [cellsBytes, List.flatMap_cons, List.flatMap_nil, cellBytes, List.append_nil, List.append_assoc]
  rw [List.drop_append_of_le_length (by simp [length_toBytes])]
  simp only [List.append_assoc]

theorem length_streamGrid (hl8 : 8 ≤ last) : (streamGrid ρ grid last).length = last - 3 := by
  simp only [streamGrid, List.length_map, List.length_range, gridStart]
  omega

/-- **The stream's padded bytes**: when the grid's bytes from `18` are the key's values `vb` (`n`
values in all, the first two in the slots), `0x01` and zeros, the first `136 B` bytes of the stream
are the padded input `thPre ‖ values` of `B` blocks, `42 + 20 n` bytes. -/
theorem keyInput_pad (hBo : (B - 1) % 2 = 0) (hl8 : 8 ≤ last) (hlt : last < 17 * (B - 1) / 2 + 8)
    (ha : (((kp.eval ρ).limb 1).lane >>> 16 = 0)) (h5 : (((grid 1).eval ρ).limb 0).lane &&& 0xFFFF = 0)
    (hs : SlotTail ((vals 1).eval ρ)) (hu : SlotTail ((vals 3).eval ρ)) {vb : List UInt8} {n z : ℕ}
    (hG : (cellsBytes (streamGrid ρ grid last)).drop 18 = vb ++ 1 :: List.replicate z 0)
    (hvb : vb.length + 40 = 20 * n) (hlo : 136 * (B - 1) ≤ 42 + 20 * n) (hhi : 42 + 20 * n + 1 < 136 * B) :
    (cellsBytes (streamCells ρ c0 t kp vals grid last B)).take (136 * B) =
      padBytes (thPre (c0.eval ρ) (t.eval ρ) (kp.eval ρ) ++ slotValue ((vals 0).eval ρ) ((vals 1).eval ρ) ++
        slotValue ((vals 2).eval ρ) ((vals 3).eval ρ) ++ vb) := by
  have hlen : (thPre (c0.eval ρ) (t.eval ρ) (kp.eval ρ) ++ slotValue ((vals 0).eval ρ) ((vals 1).eval ρ) ++
      slotValue ((vals 2).eval ρ) ((vals 3).eval ρ) ++ vb).length = 42 + 20 * n := by
    simp only [List.length_append, length_thPre, length_slotValue]
    omega
  have hGl := congrArg List.length hG
  simp only [List.length_drop, length_cellsBytes, length_streamGrid hl8, List.length_append,
    List.length_cons, List.length_replicate] at hGl
  rw [padBytes_eq (B := B) (by rw [hlen]; exact hlo) (by rw [hlen]; exact hhi), hlen,
    streamCells_bytes hl8 hlt ha h5 hs hu, hG]
  have hk : 136 * B - (42 + 20 * n) - 2 = z + (16 * (17 * (B - 1) / 2 + 8 - last) - 9) := by omega
  rw [hk, List.replicate_add]
  set m := 16 * (17 * (B - 1) / 2 + 8 - last) - 9
  have lT := length_thPre (c0.eval ρ) (t.eval ρ) (kp.eval ρ)
  have lS1 := length_slotValue ((vals 0).eval ρ) ((vals 1).eval ρ)
  have lS2 := length_slotValue ((vals 2).eval ρ) ((vals 3).eval ρ)
  generalize thPre (c0.eval ρ) (t.eval ρ) (kp.eval ρ) = T at *
  generalize slotValue ((vals 0).eval ρ) ((vals 1).eval ρ) = S1 at *
  generalize slotValue ((vals 2).eval ρ) ((vals 3).eval ρ) = S2 at *
  have e1 : T ++ S1 ++ S2 ++ (vb ++ 1 :: List.replicate z 0) ++
      (List.replicate m 0 ++ 0x80 :: List.replicate 8 0) =
      ((T ++ S1 ++ S2 ++ vb ++ 1 :: (List.replicate z 0 ++ List.replicate m 0)) ++ [0x80]) ++
        List.replicate 8 0 := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have e2 : T ++ S1 ++ S2 ++ vb ++ 1 :: (List.replicate z 0 ++ List.replicate m 0) ++ [0x80] =
      T ++ S1 ++ S2 ++ vb ++ 1 :: (List.replicate z 0 ++ List.replicate m 0 ++ [0x80]) := by
    simp only [List.append_assoc, List.cons_append]
  rw [e1, ← e2, List.take_left']
  simp only [List.length_append, List.length_cons, List.length_replicate, List.length_nil]
  omega

/-- Block `0`'s conditions, from its command. -/
theorem streamFirst_conds (hg0 : (grid 0).eval ρ = word 0 0) (h : (streamFirst c0 t kp vals grid states).Sat rd ρ) :
    ((kp.eval ρ).limb 1).lane >>> 16 = 0 ∧ (((grid 1).eval ρ).limb 0).lane &&& 0xFFFF = 0 ∧
      SlotTail ((vals 1).eval ρ) ∧ SlotTail ((vals 3).eval ρ) := by
  obtain ⟨-, -, hk⟩ := h
  have hk' : KeccakHolds ⟨{ val := true, state := true, outOdd := true }, by decide⟩
      (valWords (c0.eval ρ) (t.eval ρ) (kp.eval ρ) ((grid 1).eval ρ) ((grid 2).eval ρ)
        ((grid 3).eval ρ) ((grid 4).eval ρ) ((vals 0).eval ρ) ((vals 1).eval ρ) ((vals 2).eval ρ)
        ((vals 3).eval ρ))
      (((List.range 13).map states).map (Tm.eval ρ)) := by
    rw [← streamFirst_ins hg0]
    exact hk
  exact ((valRow_iff rfl).mp hk').2.1

/-- **`stream_hash`'s value**: when its commands hold, the output cells hold, at byte `0`, the
truncated hash of the key's input `thPre ‖ values`, `42 + 20 n` bytes, when the grid's bytes from
`2` are the values `vb` after the first two, `0x01` and zeros (`keyInput_pad`). -/
theorem streamHash_value (hBo : (B - 1) % 2 = 0) (hl8 : 8 ≤ last) (hlt : last < 17 * (B - 1) / 2 + 8)
    {vb : List UInt8} {n z : ℕ}
    (hG : (cellsBytes (streamGrid ρ grid last)).drop 18 = vb ++ 1 :: List.replicate z 0)
    (hvb : vb.length + 40 = 20 * n) (hlo : 136 * (B - 1) ≤ 42 + 20 * n) (hhi : 42 + 20 * n + 1 < 136 * B)
    (hg0 : (grid 0).eval ρ = word 0 0) (h : Cmd.SatList rd ρ (streamHash c0 t kp vals grid states out last B)) :
    placedBytes 0 (out.map (Tm.eval ρ)) =
      kHash (thPre (c0.eval ρ) (t.eval ρ) (kp.eval ρ) ++ slotValue ((vals 0).eval ρ) ((vals 1).eval ρ) ++
        slotValue ((vals 2).eval ρ) ((vals 3).eval ρ) ++ vb) := by
  have hB : 1 < B := by omega
  have hc := h
  rw [streamHash, Cmd.satList_cons] at hc
  obtain ⟨ha, h5, hs, hu⟩ := streamFirst_conds hg0 hc.1
  rw [streamHash_sound hB hBo hl8 hlt hg0 h]
  refine keyHash (input := thPre (c0.eval ρ) (t.eval ρ) (kp.eval ρ) ++
    slotValue ((vals 0).eval ρ) ((vals 1).eval ρ) ++ slotValue ((vals 2).eval ρ) ((vals 3).eval ρ) ++ vb)
    (keyInput_pad hBo hl8 hlt ha h5 hs hu hG hvb hlo hhi) ?_
  simp only [List.length_append, length_thPre, length_slotValue, rate]
  omega

end Sound

/-! ## The grid's values -/

theorem cellsBytes_take (cs : List E) (m : ℕ) (h : m ≤ cs.length) :
    cellsBytes (cs.take m) = (cellsBytes cs).take (16 * m) := by
  conv_rhs => rw [← List.take_append_drop m cs, cellsBytes_append]
  rw [List.take_left']
  simp only [length_cellsBytes, List.length_take]
  omega

/-- **A grid's value**: value `i ≥ 2` of the grid `G` (stream cells `4` on) is the `20` bytes at
byte `42 + 20 i - 64` of its cells, when its cells are in `G`. -/
theorem gridValue_bytes (G : List E) {i : ℕ} (hi : 2 ≤ i)
    (h : (42 + 20 * i) / 16 - gridStart + placedCells (gridPlace i) ≤ G.length) :
    gridValue (fun k ↦ G.getD k 0) i = ((cellsBytes G).drop (42 + 20 * i - 64)).take 20 := by
  set s := (42 + 20 * i) / 16 - gridStart with hs
  set c := gridPlace i with hc
  have hcnt : placedCells c = (2 * c.val + 20 + 15) / 16 := rfl
  have hcells : (List.range (placedCells c)).map (fun k ↦ G.getD (s + k) 0) =
      (G.drop s).take (placedCells c) := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, List.length_take, List.length_drop]
      omega
    · intro k h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
      rw [List.getD_eq_getElem _ _ (by omega)]
  have hcv : c.val = (42 + 20 * i) % 16 / 2 := rfl
  have hc2 : 16 * s + 2 * c.val = 42 + 20 * i - 64 := by
    simp only [hs, gridStart]
    omega
  have hmin : min keccakValueBytes (16 * placedCells c - 2 * c.val) = 20 := by
    rw [hcnt]
    simp only [keccakValueBytes]
    omega
  rw [gridValue, placedBytes_cellBytes, hcells, cellsBytes_take _ _ (by simp; omega), cellsBytes_drop,
    List.drop_take, List.take_take]
  change List.take (min keccakValueBytes (16 * placedCells c - 2 * c.val))
    (List.drop (2 * c.val) (List.drop (16 * s) (cellsBytes G))) = _
  rw [List.drop_drop, hmin, hc2]

/-- A list's first `20 n` bytes are its `n` values of `20` bytes. -/
theorem take_eq_flatMap_values (bs : List UInt8) (n : ℕ) :
    bs.take (20 * n) = (List.range n).flatMap fun i ↦ (bs.drop (20 * i)).take 20 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ← ih, List.flatMap_singleton,
      show 20 * (n + 1) = 20 * n + 20 by omega, List.take_add]

/-- **A key's grid's values**: values `2` to `n - 1` are the first `20 (n - 2)` bytes of the grid's
bytes from `18`, when they lie in the grid's cells. -/
theorem gridValues_bytes (G : List E) {n : ℕ} (hr : 20 * n ≤ 16 * G.length + 22) :
    (List.range (n - 2)).flatMap (fun j ↦ gridValue (fun k ↦ G.getD k 0) (j + 2)) =
      ((cellsBytes G).drop 18).take (20 * (n - 2)) := by
  rw [take_eq_flatMap_values]
  refine List.flatMap_congr fun j hj ↦ ?_
  rw [List.mem_range] at hj
  have hcnt : placedCells (gridPlace (j + 2)) = (2 * ((42 + 20 * (j + 2)) % 16 / 2) + 20 + 15) / 16 := rfl
  rw [gridValue_bytes G (by omega) (by simp only [gridStart, hcnt]; omega), List.drop_drop]
  congr 2
  omega

end
end LeanVM.Guest.B1.Sig
