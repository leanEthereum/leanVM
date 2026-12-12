/-
  LeanVM.Guest.B1.Sig.KeyGrid

  A key's rows, a chain of `KECCAK` blocks over `EP0`, a T cell and a hinted grid: their last
  output's value is `Th(P, A, values)` of the values the grid holds.
-/

module

public import LeanVM.Guest.B1.Sig.WotsChain
import Mathlib.Data.List.GetD
import LeanVM.ToMathlib.List
import Mathlib.Tactic.FinCases

/-!
# A key's grid and its rows

A key hashes `P ‖ A ‖ values` (`P ‖ A` the 40-byte prefix, `values` its chain ends or FORS roots,
18 bytes each) in `B` blocks of one `KECCAK` each, over the cells `P = c0 :: t :: G`: the cell
`EP0`, the T cell and the key's grid `G` (the hinted grid, then the guest's padding cells). Grid
cell `k` is input cell `k + 2`, so value `i` is at byte `8 + 18 i` of the grid's bytes, where
`gridValue` reads it (`gridValue_bytes`).

* `keyChain_sound`: block `k` reads its nine cells from cell `17 k / 2` of `P` in the layout of
  `k`'s parity, XORed into the state the block before wrote (`KeyIns`); each block but the last
  writes its state in the next block's layout, the last its value at byte `0` (`KeyFlags`). The
  last output's value is then that of `B` blocks absorbed from the zero state, and that is the
  truncated hash `kHash` of the key's input when `P`'s bytes are its padded input (`keyHash`).
  `keyChain_holds` is the converse: rows whose outputs are the absorbed states hold.
* `keyInput`: `P`'s bytes are the padded input `P ‖ A ‖ values` when the grid's bytes past the
  values are the padding (the grid's edges: `xmssKey_input`, `otsKey_input`, `forsKey_input`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Value.Keccak LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-! ## The blocks -/

/-- The state cells block `k` adds its cells to: none for the first, else the cells the block
before wrote. -/
def prevCells (outs : ℕ → List E) (k : ℕ) (c : ℕ) : E := if k = 0 then 0 else (outs (k - 1)).getD c 0

/-- **Block `k`'s reads** `ins`: its rate cells are `P`'s nine from cell `17 k / 2` XORed into the
state cells `prev`, its capacity cells the state's, its value slots zero. -/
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

/-- **The blocks' flags**: no value read, block `k` in the layout of `k`'s parity; each but the
last writes its thirteen state cells in the next block's layout, the last its value at byte `0`. -/
structure KeyFlags (B : ℕ) (f : ℕ → KeccakFlags) : Prop where
  val : ∀ k < B, (f k).val = false
  odd : ∀ k < B, (f k).odd = inLayout k
  place : ∀ k, k + 1 < B → (f k).place = none
  all : ∀ k, k + 1 < B → (f k).outAll = true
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
zero state. -/
theorem keyChain_sound (hB : 0 < B) (hf : KeyFlags B f) (hin : ∀ k < B, KeyIns P (prevCells outs k) k (ins k))
    (hrow : ∀ k < B, KeccakHolds (f k) (ins k) (outs k)) :
    placedBytes 0 ((outs (B - 1)).getD 0 0) ((outs (B - 1)).getD 1 0) =
      outputValue (absorbChunks B zeroState (cellsBytes P)) := by
  let O : ℕ → KeccakState := fun k ↦ keccakF1600 (stateOfCells (cells13 (ins k)) (f k).odd)
  have hw : ∀ k < B, KeccakWrites (f k) (O k) (outs k) := fun k hk ↦
    (hrow k hk).out_plain (hf.val k hk)
  have hO : ∀ k < B, O k = absorbBlock (chainPrev zeroState O k)
      (blockBytes (inLayout k) (P.drop (17 * k / 2))) := by
    intro k hk
    show keccakF1600 (stateOfCells (cells13 (ins k)) (f k).odd) = _
    rw [hf.odd k hk]
    refine keccak_block (keyIns_cells (hin k hk) fun c ↦ ?_)
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [prevCells, chainPrev, cellsOfState_zero]
    · rw [prevCells, ite_eq_right (by omega), chainPrev, ite_eq_right (by omega),
        (hw (k - 1) (by omega)).cell_all (hf.place _ (by omega)) (hf.all _ (by omega)) c,
        hf.outOdd _ (by omega), show k - 1 + 1 = k by omega]
  have hl := chain_last hO hB
  have hp := (hw (B - 1) (by omega)).placed hf.last
  rw [hp, hl]

/-- **A key's rows hold** when each block but the last writes the state of the blocks so far, in
the next block's layout, and the last writes the value of all `B`, the key's cells and the last
block's output cells with zero top limbs. -/
theorem keyChain_holds (hf : KeyFlags B f) (hP : ∀ i, (P.getD i 0).limb 2 = 0)
    (hin : ∀ k < B, KeyIns P (prevCells outs k) k (ins k))
    (hst : ∀ k, k + 1 < B → ∀ c : Fin 13,
      (outs k).getD c 0 = cellsOfState (absorbChunks (k + 1) zeroState (cellsBytes P)) (inLayout (k + 1)) c)
    (hl0 : ((outs (B - 1)).getD 0 0).limb 2 = 0) (hl1 : ((outs (B - 1)).getD 1 0).limb 2 = 0)
    (hlast : placedBytes 0 ((outs (B - 1)).getD 0 0) ((outs (B - 1)).getD 1 0) =
      outputValue (absorbChunks B zeroState (cellsBytes P))) :
    ∀ k < B, KeccakHolds (f k) (ins k) (outs k) := by
  intro k hk
  have habs : absorbBlock (absorbChunks k zeroState (cellsBytes P))
      (blockBytes (inLayout k) (P.drop (17 * k / 2))) = absorbChunks (k + 1) zeroState (cellsBytes P) := by
    rw [blockBytes_drop, ← absorbBlock_take, ← absorbChunks_succ]
  have hprev : ∀ c < 13, (prevCells outs k c).limb 2 = 0 := fun c hc ↦ by
    unfold prevCells
    split
    · exact limb_zero 2
    · exact (congrArg (E.limb · 2) (hst (k - 1) (by omega) ⟨c, hc⟩)).trans rfl
  refine KeccakHolds.of_block (hf.val k hk) ((hin k hk).tops hP hprev) (hin k hk).slots
    (S := absorbChunks k zeroState (cellsBytes P)) (blk := P.drop (17 * k / 2)) ?_ ?_
  · rw [hf.odd k hk]
    refine keyIns_cells (hin k hk) fun c ↦ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [prevCells, absorbChunks, cellsOfState_zero]
    · rw [prevCells, ite_eq_right (by omega), hst (k - 1) (by omega) c, show k - 1 + 1 = k by omega]
  · rw [hf.odd k hk, habs]
    unfold KeccakWrites
    by_cases hkl : k + 1 < B
    · rw [hf.place k hkl, hf.outOdd k hkl]
      exact fun c _ ↦ hst k hkl c
    · obtain rfl : k = B - 1 := by omega
      rw [hf.last, show B - 1 + 1 = B by omega]
      exact ⟨hl0, hl1, hlast⟩

/-- **The truncated hash of a key's input**: `B` blocks of its padded input. -/
theorem keyHash {input : List UInt8} (hP : (cellsBytes P).take (rate * B) = padBytes input)
    (hB : input.length / rate + 1 = B) :
    outputValue (absorbChunks B zeroState (cellsBytes P)) = kHash input := by
  rw [← absorbChunks_take, hP, outputValue_eq_take, ← hB, ← keccak256_eq_absorbChunks]
  rfl

/-! ## The key's input -/

/-- **A padded message** shorter than its last block's last byte: the message, `0x01`, zeros and
`0x80`. -/
theorem padBytes_eq {d : List UInt8} (h : d.length % rate < 135) :
    padBytes d = d ++ 1 :: List.replicate (rate * (d.length / rate + 1) - d.length - 2) 0 ++ [0x80] := by
  have hq := Nat.mod_add_div d.length rate
  have hlen : (d.drop (rate * (d.length / rate))).length = d.length % rate := by
    rw [List.length_drop]; omega
  rw [padBytes, padBlock_short (by rw [hlen]; exact h), hlen,
    show rate * (d.length / rate + 1) - d.length - 2 = 134 - d.length % rate by
      simp only [rate] at *; omega]
  simp only [← List.append_assoc, List.take_append_drop]

/-- **A grid's value**: value `i` of the grid `G` is the 18 bytes at byte `8 + 18 i` of its
cells. -/
theorem gridValue_bytes (G : List E) {i : ℕ} (h : (8 + 18 * i) / 16 + 1 < G.length) :
    gridValue (fun k ↦ G.getD k 0) i = ((cellsBytes G).drop (8 + 18 * i)).take 18 := by
  set m := (8 + 18 * i) / 16 with hm
  have hG : G = G.take m ++ (G.getD m 0 :: G.getD (m + 1) 0 :: G.drop (m + 2)) := by
    conv_lhs => rw [← List.take_append_drop m G]
    congr 1
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
      List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  have hlen : (cellsBytes (G.take m)).length = 16 * m := by
    rw [length_cellsBytes, List.length_take, Nat.min_eq_left (by omega)]
  have hi : 8 + 18 * i = (cellsBytes (G.take m)).length + 2 * ((4 + i) % 8) := by rw [hlen]; omega
  conv_rhs => rw [hG, cellsBytes_append, cellsBytes_cons, cellsBytes_cons, hi, ← List.drop_drop,
    List.drop_left, ← List.append_assoc]
  have hab : (cellBytes (G.getD m 0) ++ cellBytes (G.getD (m + 1) 0)).length = 32 := by simp
  rw [List.drop_append_of_le_length (by rw [hab]; omega),
    List.take_append_of_le_length (by rw [List.length_drop, hab]; omega)]
  rfl

/-- A list's first `18 n` bytes are its `n` 18-byte values. -/
theorem take_eq_flatMap_values (bs : List UInt8) (n : ℕ) :
    bs.take (18 * n) = (List.range n).flatMap fun i ↦ (bs.drop (18 * i)).take 18 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ← ih, List.flatMap_singleton,
      show 18 * (n + 1) = 18 * n + 18 by omega, List.take_add]

/-- **A key's grid's values**: the `n` values at bytes `8`, `26`, … of the grid. -/
theorem gridValues_bytes (G : List E) {n : ℕ} (h : 8 + 18 * n ≤ 16 * G.length) :
    (List.range n).flatMap (gridValue fun k ↦ G.getD k 0) = ((cellsBytes G).drop 8).take (18 * n) := by
  rw [take_eq_flatMap_values]
  refine List.flatMap_congr fun i hi ↦ ?_
  rw [List.mem_range] at hi
  rw [gridValue_bytes G (by omega), List.drop_drop]

/-- **A key's cells are its padded input** `P ‖ A ‖ values` when the grid's bytes past the values
are the padding. -/
theorem keyInput {c0 t : E} {G : List E} {n B : ℕ} (hr : 40 + 18 * n + 2 ≤ rate * B)
    (hB : (40 + 18 * n) / rate + 1 = B) (hlen : rate * B ≤ 16 * (G.length + 2))
    (hpad : ((cellsBytes G).drop (8 + 18 * n)).take (rate * B - (40 + 18 * n)) =
      1 :: List.replicate (rate * B - (40 + 18 * n) - 2) 0 ++ [0x80]) :
    (cellsBytes (c0 :: t :: G)).take (rate * B) =
      padBytes (thPre c0 t (G.getD 0 0) ++ (List.range n).flatMap (gridValue fun k ↦ G.getD k 0)) := by
  have hG8 : 8 + 18 * n ≤ 16 * G.length := by simp only [rate] at *; omega
  obtain ⟨g0, G', rfl⟩ : ∃ g0 G', G = g0 :: G' := by
    cases G with
    | nil => simp at hG8
    | cons g0 G' => exact ⟨g0, G', rfl⟩
  rw [gridValues_bytes (g0 :: G') hG8, List.getD_cons_zero]
  set V := ((cellsBytes (g0 :: G')).drop 8).take (18 * n) with hVdef
  set D := (cellsBytes (g0 :: G')).drop (8 + 18 * n) with hD
  have hL : (thPre c0 t g0 ++ V).length = 40 + 18 * n := by
    simp only [List.length_append, length_thPre, hVdef, List.length_take, List.length_drop,
      length_cellsBytes]
    omega
  have e0 : (cellsBytes (g0 :: G')).take 8 = K.toBytes (g0.limb 0) := by
    rw [cellsBytes_cons, show cellBytes g0 = K.toBytes (g0.limb 0) ++ K.toBytes (g0.limb 1) from rfl,
      List.append_assoc, List.take_left' (by simp [K.toBytes])]
  have hVD : (cellsBytes (g0 :: G')).drop 8 = V ++ D := by
    rw [hVdef, hD, show (cellsBytes (g0 :: G')).drop (8 + 18 * n) =
      ((cellsBytes (g0 :: G')).drop 8).drop (18 * n) by simp [List.drop_drop], List.take_append_drop]
  have e : cellsBytes (c0 :: t :: g0 :: G') = (thPre c0 t g0 ++ V) ++ D := by
    rw [cellsBytes_cons, cellsBytes_cons, ← List.take_append_drop 8 (cellsBytes (g0 :: G')), e0, hVD,
      thPre]
    simp only [List.append_assoc]
  rw [padBytes_eq (by rw [hL]; simp only [rate] at *; omega), hL, hB, e,
    show rate * B = (thPre c0 t g0 ++ V).length + (rate * B - (40 + 18 * n)) by
      rw [hL]; simp only [rate] at *; omega, List.take_length_add_append, hpad]
  rw [hL, show 40 + 18 * n + (rate * B - (40 + 18 * n)) = rate * B by omega]
  simp only [List.append_assoc]

/-- The grid's values read through cells that agree with `st` where the values lie. -/
theorem gridValues_congr {G : List E} {st : ℕ → E} {n M : ℕ} (hM : 8 + 18 * n ≤ 16 * M)
    (hst : ∀ k < M, G.getD k 0 = st k) :
    (List.range n).flatMap (gridValue fun k ↦ G.getD k 0) = (List.range n).flatMap (gridValue st) := by
  refine List.flatMap_congr fun i hi ↦ ?_
  rw [List.mem_range] at hi
  simp only [gridValue]
  rw [hst _ (by omega), hst _ (by omega)]

/-- The bytes of cells from a whole number of cells in. -/
theorem drop_cellsBytes_append (A G : List E) (r : ℕ) :
    (cellsBytes (A ++ G)).drop (16 * A.length + r) = (cellsBytes G).drop r := by
  rw [cellsBytes_append, ← length_cellsBytes, List.drop_length_add_append]

/-! ## The three keys

A key's cells past `EP0` and its T cell, `G`: its hinted grid's cells, then the padding cells the
guest sets: none for leanXMSS's one-time key, whose grid ends with `lane + y` (the padding's
`0x01`) and `(0, 2^63)`; for leanSPHINCS's one-time key (`otsPad`) the padding's `0x01`, zeros and
`0x80`; for the FORS key, whose grid ends with `lane + y`, zeros and `0x80` (`forsPad`). -/

/-- The padding cells after a leanSPHINCS one-time key's grid. -/
def otsPad : List E :=
  [word 1 0, word 0 0, word 0 0, word 0 0, word 0 0, word 0 0, word 0 0, word 0 (2 ^ 63)]

/-- The padding cells after the FORS key's grid. -/
def forsPad : List E := [word 0 0, word 0 0, word 0 0, word 0 0, word (2 ^ 63) 0]

/-- The leanXMSS one-time key's cells: its grid's `83`. -/
def xmssKeyCells (st : ℕ → E) : List E := (List.range 83).map st

/-- The leanSPHINCS one-time key's cells: its grid's `41`, then `otsPad`. -/
def otsKeyCells (st : ℕ → E) : List E := (List.range 41).map st ++ otsPad

/-- The FORS key's cells: its grid's `19`, then `forsPad`. -/
def forsKeyCells (st : ℕ → E) : List E := (List.range 19).map st ++ forsPad

/-- A key's cells have zero top limbs when its grid's and its padding's do. -/
theorem cellsPad_limb2 {st : ℕ → E} {L : List E} (hst : ∀ k, (st k).limb 2 = 0)
    (hL : ∀ j, (L.getD j 0).limb 2 = 0) (N k : ℕ) : (((List.range N).map st ++ L).getD k 0).limb 2 = 0 := by
  by_cases hk : k < N
  · rw [List.getD_append _ _ _ _ (by simpa using hk), List.getD_eq_getElem _ _ (by simpa using hk),
      List.getElem_map, List.getElem_range]
    exact hst k
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    exact hL _

theorem otsPad_limb2 (j : ℕ) : (otsPad.getD j 0).limb 2 = 0 := by
  unfold otsPad
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> rfl

theorem forsPad_limb2 (j : ℕ) : (forsPad.getD j 0).limb 2 = 0 := by
  unfold forsPad
  rcases j with _ | _ | _ | _ | _ | j <;> rfl

theorem getD_map_range (st : ℕ → E) {N k : ℕ} (hk : k < N) : ((List.range N).map st).getD k 0 = st k := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

/-- **The leanXMSS one-time key's input**: 72 values, ten blocks, when the grid's last two cells
are `lane + y` and `(0, 2^63)`. -/
theorem xmssKey_input (c0 t : E) {st : ℕ → E} (h81 : (st 81).limb 1 = K.ofBits 1)
    (h82 : st 82 = word 0 (2 ^ 63)) :
    (cellsBytes (c0 :: t :: xmssKeyCells st)).take (rate * 10) =
      padBytes (thPre c0 t (st 0) ++ (List.range 72).flatMap (gridValue st)) := by
  have hst : ∀ k < 83, (xmssKeyCells st).getD k 0 = st k := fun k hk ↦ getD_map_range st hk
  rw [← gridValues_congr (G := xmssKeyCells st) (M := 83) (by omega) hst, ← hst 0 (by omega)]
  refine keyInput (by decide) (by decide) (by simp [xmssKeyCells, rate]) ?_
  have e : xmssKeyCells st = (List.range 81).map st ++ [st 81, st 82] := by
    simp [xmssKeyCells, List.range_succ]
  rw [e, show 8 + 18 * 72 = 16 * ((List.range 81).map st).length + 8 by simp, drop_cellsBytes_append,
    h82, cellsBytes_cons, show cellBytes (st 81) = K.toBytes ((st 81).limb 0) ++ K.toBytes ((st 81).limb 1)
      from rfl, h81, List.append_assoc, List.drop_left' (by simp [K.toBytes])]
  decide

/-- **The leanSPHINCS one-time key's input**: 36 values, six blocks. -/
theorem otsKey_input (c0 t : E) (st : ℕ → E) :
    (cellsBytes (c0 :: t :: otsKeyCells st)).take (rate * 6) =
      padBytes (thPre c0 t (st 0) ++ (List.range 36).flatMap (gridValue st)) := by
  have hst : ∀ k < 41, (otsKeyCells st).getD k 0 = st k := fun k hk ↦ by
    rw [otsKeyCells, List.getD_append _ _ _ _ (by simpa using hk), getD_map_range st hk]
  rw [← gridValues_congr (G := otsKeyCells st) (M := 41) (by omega) hst, ← hst 0 (by omega)]
  refine keyInput (by decide) (by decide) (by simp [otsKeyCells, otsPad, rate]) ?_
  rw [otsKeyCells, show 8 + 18 * 36 = 16 * ((List.range 41).map st).length + 0 by simp,
    drop_cellsBytes_append]
  decide

/-- **The FORS key's input**: 16 values, three blocks, when the grid's last cell is `lane + y`. -/
theorem forsKey_input (c0 t : E) {st : ℕ → E} (h18 : (st 18).limb 1 = K.ofBits 1) :
    (cellsBytes (c0 :: t :: forsKeyCells st)).take (rate * 3) =
      padBytes (thPre c0 t (st 0) ++ (List.range 16).flatMap (gridValue st)) := by
  have hst : ∀ k < 19, (forsKeyCells st).getD k 0 = st k := fun k hk ↦ by
    rw [forsKeyCells, List.getD_append _ _ _ _ (by simpa using hk), getD_map_range st hk]
  rw [← gridValues_congr (G := forsKeyCells st) (M := 19) (by omega) hst, ← hst 0 (by omega)]
  refine keyInput (by decide) (by decide) (by simp [forsKeyCells, forsPad, rate]) ?_
  have e : forsKeyCells st = (List.range 18).map st ++ (st 18 :: forsPad) := by
    simp [forsKeyCells, List.range_succ]
  rw [e, show 8 + 18 * 16 = 16 * ((List.range 18).map st).length + 8 by simp, drop_cellsBytes_append,
    cellsBytes_cons, show cellBytes (st 18) = K.toBytes ((st 18).limb 0) ++ K.toBytes ((st 18).limb 1)
      from rfl, h18, List.append_assoc, List.drop_left' (by simp [K.toBytes])]
  decide

/-! ## The blocks as commands (`key_blocks`) -/

section Cmds

variable {X : Type} {rd : Reader} {ρ : X → E} {c0 t : Tm X} {grid state : ℕ → Tm X}

/-- The thirteen state cells block `b` writes: `state (13 b)` on. -/
def stateRun (state : ℕ → Tm X) (b : ℕ) : List (Tm X) := (List.range 13).map fun j ↦ state (13 * b + j)

/-- Block `b`'s seventeen reads: the first block `c0`, `t` and the grid's first seven cells, a zero
capacity; block `b ≥ 1` the grid's nine cells from `17 b / 2 - 2` plus the rate cells of the state
block `b - 1` wrote, then that state's capacity; both value slots zero. -/
def keyBlockIns (c0 t : Tm X) (grid state : ℕ → Tm X) (b : ℕ) : List (Tm X) :=
  if b = 0 then [c0, t] ++ (List.range 7).map grid ++ zeroRun ++ zeroRun
  else (List.range 9).map (fun j ↦ .add (grid (17 * b / 2 - 2 + j)) (state (13 * (b - 1) + j))) ++
    (List.range 4).map (fun j ↦ state (13 * (b - 1) + 9 + j)) ++ zeroRun

/-- Block `b`'s flags: its parity's layout, its state written whole in the next block's. -/
def keyFlags (b : ℕ) : KeccakFlags :=
  if b = 0 then .mk { outAll := true, outOdd := true }
  else .mk { odd := b % 2 == 1, outAll := true, outOdd := (b + 1) % 2 == 1 } rfl

/-- Block `b` of `key_blocks`. -/
def keyBlock (c0 t : Tm X) (grid state : ℕ → Tm X) (b : ℕ) : Cmd X :=
  .keccak (keyBlockIns c0 t grid state b) (stateRun state b) (keyFlags b)

/-- **`key_blocks(c0, t, grid, states, n)`**: a key's first `n` blocks over its input
`[c0, t] ‖ grid`, the states written into `state`. -/
def keyBlocks (c0 t : Tm X) (grid state : ℕ → Tm X) (n : ℕ) : List (Cmd X) :=
  (List.range n).map (keyBlock c0 t grid state)

theorem keyFlags_facts (b : ℕ) : (keyFlags b).val = false ∧ (keyFlags b).odd = inLayout b ∧
    (keyFlags b).place = none ∧ (keyFlags b).outAll = true ∧ (keyFlags b).outOdd = inLayout (b + 1) := by
  unfold keyFlags inLayout
  by_cases hb : b = 0
  · subst hb; simp
  · simp [hb]

/-- A block's evaluated reads, cell `c`. -/
theorem cells13_keyBlockIns {b : ℕ} (c : Fin 13) :
    cells13 ((keyBlockIns c0 t grid state b).map (Tm.eval ρ)) c =
      if b = 0 then (if c.val = 0 then c0.eval ρ else if c.val = 1 then t.eval ρ
        else if c.val < 9 then (grid (c.val - 2)).eval ρ else 0)
      else if c.val < 9 then (grid (17 * b / 2 - 2 + c.val)).eval ρ + (state (13 * (b - 1) + c.val)).eval ρ
      else (state (13 * (b - 1) + c.val)).eval ρ := by
  by_cases hb : b = 0
  · subst hb
    fin_cases c <;> rfl
  · simp only [hb, ↓reduceIte, keyBlockIns]
    fin_cases c <;> rfl

theorem slots_keyBlockIns {b : ℕ} (j : Fin 4) :
    ((keyBlockIns c0 t grid state b).map (Tm.eval ρ)).getD (13 + j) 0 = 0 := by
  by_cases hb : b = 0
  · subst hb
    fin_cases j <;> rfl
  · simp only [hb, ↓reduceIte, keyBlockIns]
    fin_cases j <;> rfl

theorem getD_stateRun {b c : ℕ} (hc : c < 13) :
    ((stateRun state b).map (Tm.eval ρ)).getD c 0 = (state (13 * b + c)).eval ρ := by
  rw [List.getD_eq_getElem _ _ (by simpa [stateRun] using hc)]
  simp [stateRun]

/-- **Block `b`'s reads** over the key's cells `c0 :: t :: G`, `G`'s cells the grid's. -/
theorem keyIns_keyBlock {G : List E} {b : ℕ} (hG : ∀ k < 17 * b / 2 + 7, G.getD k 0 = (grid k).eval ρ) :
    KeyIns (c0.eval ρ :: t.eval ρ :: G)
      (if b = 0 then fun _ ↦ 0 else fun c ↦ (state (13 * (b - 1) + c)).eval ρ) b
      ((keyBlockIns c0 t grid state b).map (Tm.eval ρ)) where
  rate c hc := by
    rw [cells13_keyBlockIns]
    by_cases hb : b = 0
    · subst hb
      simp only [↓reduceIte, Nat.mul_zero, Nat.zero_div, Nat.zero_add, add_zero]
      rcases c with ⟨c, hc13⟩
      simp only at hc ⊢
      rcases c with _ | _ | c
      · rfl
      · rfl
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hc, List.getD_cons_succ, List.getD_cons_succ,
          hG c (by omega)]
        rfl
    · simp only [hb, ↓reduceIte, hc]
      rw [show 17 * b / 2 + c.val = (17 * b / 2 - 2 + c.val) + 1 + 1 by omega, List.getD_cons_succ,
        List.getD_cons_succ, hG _ (by omega)]
  cap c hc := by
    rw [cells13_keyBlockIns]
    by_cases hb : b = 0
    · subst hb
      simp only [↓reduceIte, show ¬ c.val = 0 by omega, show ¬ c.val = 1 by omega,
        show ¬ c.val < 9 by omega]
    · simp only [hb, ↓reduceIte, show ¬ c.val < 9 by omega]
  slots := slots_keyBlockIns

theorem KeyIns.congr_prev {G : List E} {prev prev' : ℕ → E} {k : ℕ} {is : List E}
    (h : KeyIns G prev k is) (hp : ∀ c < 13, prev c = prev' c) : KeyIns G prev' k is where
  rate c hc := by rw [h.rate c hc, hp c c.isLt]
  cap c hc := by rw [h.cap c hc, hp c c.isLt]
  slots := h.slots

/-- The flags, reads and writes of a key's `n` blocks and its last row. -/
def rowsF (n : ℕ) (fl : KeccakFlags) (k : ℕ) : KeccakFlags := if k < n then keyFlags k else fl

def rowsIns (c0 t : Tm X) (grid state : ℕ → Tm X) (ρ : X → E) (n : ℕ) (insL : List E) (k : ℕ) : List E :=
  if k < n then (keyBlockIns c0 t grid state k).map (Tm.eval ρ) else insL

def rowsOuts (state : ℕ → Tm X) (ρ : X → E) (n : ℕ) (outL : List E) (k : ℕ) : List E :=
  if k < n then (stateRun state k).map (Tm.eval ρ) else outL

theorem keyFlags_rows {n : ℕ} {fl : KeccakFlags} (hv : fl.val = false) (hodd : fl.odd = inLayout n)
    (hp : fl.place = some 0) : KeyFlags (n + 1) (rowsF n fl) where
  val k hk := by
    unfold rowsF; split
    · exact (keyFlags_facts k).1
    · exact hv
  odd k hk := by
    unfold rowsF; split
    · exact (keyFlags_facts k).2.1
    · rw [show k = n by omega]; exact hodd
  place k hk := by rw [rowsF, ite_eq_left (by omega)]; exact (keyFlags_facts k).2.2.1
  all k hk := by rw [rowsF, ite_eq_left (by omega)]; exact (keyFlags_facts k).2.2.2.1
  outOdd k hk := by rw [rowsF, ite_eq_left (by omega)]; exact (keyFlags_facts k).2.2.2.2
  last := by rw [rowsF, ite_eq_right (by omega)]; exact hp

theorem keyIns_rows {G : List E} {n : ℕ} (hn : 0 < n)
    (hG : ∀ k < 17 * n / 2 + 7, G.getD k 0 = (grid k).eval ρ) {insL outL : List E}
    (hLin : KeyIns (c0.eval ρ :: t.eval ρ :: G) (fun c ↦ (state (13 * (n - 1) + c)).eval ρ) n insL) :
    ∀ k < n + 1, KeyIns (c0.eval ρ :: t.eval ρ :: G) (prevCells (rowsOuts state ρ n outL) k) k
      (rowsIns c0 t grid state ρ n insL k) := by
  intro k hk
  have hprev : ∀ c < 13, (if k = 0 then fun _ ↦ (0 : E) else fun c ↦ (state (13 * (k - 1) + c)).eval ρ) c =
      prevCells (rowsOuts state ρ n outL) k c := by
    intro c hc
    unfold prevCells rowsOuts
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte, show k - 1 < n by omega, getD_stateRun hc]
  by_cases hkn : k < n
  · rw [rowsIns, ite_eq_left hkn]
    exact (keyIns_keyBlock fun j hj ↦ hG j (by omega)).congr_prev hprev
  · obtain rfl : k = n := by omega
    rw [rowsIns, ite_eq_right hkn]
    refine hLin.congr_prev fun c hc ↦ ?_
    rw [← hprev c hc, ite_eq_right (by omega)]

/-- **A key's rows, sound**: when `key_blocks`'s `n` blocks hold over the grid `G`'s cells and the
caller's last row holds, reading the cells from `17 n / 2` of `c0 :: t :: G`, the value the last
row places at byte `0` is that of `n + 1` blocks of those cells (`keyHash`, `xmssKey_input`). -/
theorem keyRows_sound {G : List E} {n : ℕ} (hn : 0 < n)
    (hG : ∀ k < 17 * n / 2 + 7, G.getD k 0 = (grid k).eval ρ)
    (hs : Cmd.SatList rd ρ (keyBlocks c0 t grid state n))
    {fl : KeccakFlags} {insL : List E} {o0 o1 : E}
    (hv : fl.val = false) (hodd : fl.odd = inLayout n) (hp : fl.place = some 0)
    (hL : KeccakHolds fl insL [o0, o1])
    (hLin : KeyIns (c0.eval ρ :: t.eval ρ :: G) (fun c ↦ (state (13 * (n - 1) + c)).eval ρ) n insL) :
    placedBytes 0 o0 o1 =
      outputValue (absorbChunks (n + 1) zeroState (cellsBytes (c0.eval ρ :: t.eval ρ :: G))) := by
  rw [keyBlocks, satList_map] at hs
  have h := keyChain_sound (B := n + 1) (f := rowsF n fl) (ins := rowsIns c0 t grid state ρ n insL)
    (outs := rowsOuts state ρ n [o0, o1]) (by omega) (keyFlags_rows hv hodd hp) (keyIns_rows hn hG hLin)
    (fun k hk ↦ by
      unfold rowsF rowsIns rowsOuts
      by_cases hkn : k < n
      · simp only [hkn, ↓reduceIte]
        exact (hs k (List.mem_range.mpr hkn)).2.2
      · simp only [hkn, ↓reduceIte]
        exact hL)
  simpa [rowsOuts] using h

/-- The state cells an honest run of a key's blocks writes, from the key's cells `P`: state cell
`k` is cell `k mod 13` of the state after `k / 13 + 1` blocks, in the next block's layout. -/
def keyStates (P : List E) (k : ℕ) : E :=
  cellsOfState (absorbChunks (k / 13 + 1) zeroState (cellsBytes P)) (inLayout (k / 13 + 1))
    ⟨k % 13, Nat.mod_lt _ (by decide)⟩

/-- **A key's honest rows hold**: when the state cells are the honest states (`keyStates`) and the
last row places the value of all `n + 1` blocks, the key's cells and the output cells with zero top
limbs, `key_blocks`'s commands and the last row hold. -/
theorem keyRows_holds {G : List E} {n : ℕ} (hn : 0 < n)
    (hG : ∀ k < 17 * n / 2 + 7, G.getD k 0 = (grid k).eval ρ) (hc0 : (c0.eval ρ).limb 2 = 0)
    (ht : (t.eval ρ).limb 2 = 0) (hGt : ∀ k, (G.getD k 0).limb 2 = 0)
    (hst : ∀ k < 13 * n, (state k).eval ρ = keyStates (c0.eval ρ :: t.eval ρ :: G) k)
    {fl : KeccakFlags} {insL : List E} {o0 o1 : E}
    (hv : fl.val = false) (hodd : fl.odd = inLayout n) (hp : fl.place = some 0)
    (hLin : KeyIns (c0.eval ρ :: t.eval ρ :: G) (fun c ↦ (state (13 * (n - 1) + c)).eval ρ) n insL)
    (ho0 : o0.limb 2 = 0) (ho1 : o1.limb 2 = 0) (hlast : placedBytes 0 o0 o1 =
      outputValue (absorbChunks (n + 1) zeroState (cellsBytes (c0.eval ρ :: t.eval ρ :: G)))) :
    Cmd.SatList rd ρ (keyBlocks c0 t grid state n) ∧ KeccakHolds fl insL [o0, o1] := by
  have h := keyChain_holds (B := n + 1) (P := c0.eval ρ :: t.eval ρ :: G) (f := rowsF n fl)
    (ins := rowsIns c0 t grid state ρ n insL)
    (outs := rowsOuts state ρ n [o0, o1]) (keyFlags_rows hv hodd hp)
    (fun | 0 => hc0 | 1 => ht | k + 2 => hGt k) (keyIns_rows hn hG hLin)
    (fun k hk c ↦ by
      rw [rowsOuts, ite_eq_left (by omega), getD_stateRun c.isLt, hst _ (by omega), keyStates,
        show (13 * k + c.val) / 13 = k by omega]
      congr 1
      exact Fin.ext (by simp only; omega))
    (by simpa [rowsOuts] using ho0) (by simpa [rowsOuts] using ho1) (by simpa [rowsOuts] using hlast)
  refine ⟨?_, ?_⟩
  · rw [keyBlocks, satList_map]
    intro k hk
    have hk' := List.mem_range.mp hk
    have hr := h k (by omega)
    simp only [rowsF, rowsIns, rowsOuts, hk', ↓reduceIte] at hr
    refine ⟨?_, ?_, hr⟩
    · by_cases hk0 : k = 0
      · subst hk0; rfl
      · simp [keyBlockIns, hk0, zeroRun]
    · simp [stateRun, keccakOutCount, KeccakFlagBits.written, (keyFlags_facts k).2.2.2.1]
  · have hr := h n (by omega)
    simpa [rowsF, rowsIns, rowsOuts] using hr

end Cmds

end
end LeanVM.Guest.B1.Sig
