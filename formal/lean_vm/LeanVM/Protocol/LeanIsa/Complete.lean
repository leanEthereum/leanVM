/-
  LeanVM.Protocol.LeanIsa.Complete

  The adaptor's completeness direction: a witness satisfying leanISA's constraint system stacks
  into a column satisfying the leanISA instance's relation, and is read back off it.
-/

module

import LeanVM.Protocol.LeanIsa.Sound
import LeanVM.Arithmetization.Completeness.Satisfied
public import LeanVM.Protocol.LeanIsa.Read
import LeanVM.Protocol.LeanIsa.Relation
import LeanVM.Protocol.EndToEnd.Complete.Flushes
import LeanVM.Protocol.EndToEnd.Complete.FlushesCount
public import LeanVM.Protocol.LeanIsa.Bus

/-!
# The adaptor, completeness

`m3Holds_stackOf`: a witness `w` satisfying `SatisfiedBy prog input w` stacks, at the sizes it
carries (`Sizes.ofWitness`, which `sizes_of_satisfiedBy` shows it has), into a column satisfying
`M3Holds` of the leanISA instance; `m3Honest_stackOf` adds that every padding row of the stack
holds its table's public padding row (`paddingHonest_stackOf`), the relation the protocol's
completeness starts from. `witnessOf_stackOf`: reading a witness back off that stack
gives `w`'s opcode tables within their widths, its two blocks, its public input and its image.

The stack agrees with the witness (`agrees_stackOf`): its committed columns are the witness's
cells (`column_stackOf`); its input lanes are the slots `0 … 24` of the honest `QKECCAK`, which
are the witness's input lanes (`word_stackOf`, `keccakWitness_getElem`), and the columns riding
its spare slots `50 … 63` are the witness's cells of them (`column_spare`); its derived columns
are the witness's because its `KECCAK` table is valid (`SatisfiedBy.keccak_valid`): the output
words the permutation of the input lanes (`outCol_stackOf`, `outWord_of_satisfiedBy`), the
previous-row words the row before's output words, the index `g^x`, the input words those of the
input lanes, `F` and `fill1` (`inwCol_stackOf`, `inWord_of_satisfiedBy`). Past a table's rows the
stack holds the padding row off the derived columns, at the count columns and in every flush
(`paddingHonest_stackOf`): zero committed cells, spare columns, input lanes and input words, output
words Keccak-f[1600] of the zero state (`padOut_stackOf`); the previous-row words and index,
derived from the rows before and the row number, differ from the padding row's zeros, but every
flush term reading them reads a column the padding zeroes (`keccak_flushes_padSafe`). Then the bus and count clauses follow from the equivalences of
`LeanIsa/Relation.lean`, the constraint clause from them on the executed rows and, on the others,
from every constraint term reading a column the padding zeroes (`padConstraints_stackOf`); the
public lines from the two public words of the image (`image_words`), which the seed rows put in
the memory columns (`memLimb_stackOf`); and the Keccak region clause from how the honest `QKECCAK`
is built: its slots `25 … 49` are the first twelve rounds of its slots `0 … 24`, step by step
(`keccakHolds_stackOf`).

A witness's rows may carry cells past their component's width, which no constraint reads and
the stack drops: the read-back is cell for cell within the width.
-/

namespace LeanVM.Protocol.LeanIsa

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization CompPoly CMlPolynomialEval
open Air.Flat (Component EnsembleWitness)

@[expose] public section

variable (prog : LeanIsaProgram) (s : Sizes) {κ : ℕ} (w : EnsembleWitness (leanIsaEnsemble prog κ))

/-! ## Reading the stack of a witness -/

/-- A cell of a stack inside a block's window is the block's cell. -/
private theorem stackColumn_get (t : (blocks prog s).Tables K) (b : Fin (blocks prog s).n)
    (x : Fin (2 ^ (blocks prog s).size b)) :
    ((blocks prog s).stackColumn t (leanIsaμ prog s)).values[x.val + (blocks prog s).offset b]'(by
      have := (blocks prog s).offset_add_pow_le_total b
      have := blocks_fits prog s
      have := x.isLt
      omega) = (t b)[x] := by
  rw [← (blocks prog s).unstack_getElem (blocks_fits prog s) _ b x.isLt]
  exact congrArg (·[x]) ((blocks prog s).unstack_stackAt t (blocks_fits prog s) 0 b)

/-- A witness's column, transported along an equality of columns. -/
private theorem witnessColumn_congr {c c' : Col} (h : c' = c) (x : Fin (2 ^ kappa prog s c')) :
    (witnessColumn prog s w c')[x] =
      (witnessColumn prog s w c)[(Fin.cast (by rw [h]) x : Fin (2 ^ kappa prog s c))] := by
  subst h
  rfl

/-- A committed column of the stack of a witness is the witness's column. -/
theorem column_stackOf (c : Col) (h : ¬ IsVirtual c) (x : Fin (2 ^ kappa prog s c)) :
    ((leanIsaInstance prog s).column (stackOf prog s w) c).values.get x =
      (witnessColumn prog s w c)[x] := by
  refine (column_committed prog s _ c h x).trans ?_
  have hsz := size_blockOf prog s c h
  have hx : x.val < 2 ^ (blocks prog s).size (blockOf c h) := by rw [hsz]; exact x.isLt
  refine (stackColumn_get prog s _ (blockOf c h) ⟨x.val, hx⟩).trans ?_
  exact witnessColumn_congr prog s w (stackOrder_blockOf prog s c h) _

/-- Word `x` of slot `slot` of the Keccak region of the stack of a witness is the witness's
`QKECCAK` there. -/
theorem word_stackOf (slot : ℕ) (hslot : slot < 64) (x : Fin (2 ^ s.τ 5)) :
    (keccakRegion prog s).word
        ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s) (stackOf prog s w)) slot x =
      (keccakWitness prog s w)[x.val + 2 ^ s.τ 5 * slot]'(slot_lt x slot hslot) :=
  (word_eq_column prog s _ slot hslot x).trans
    (column_stackOf prog s w keccakCol not_isVirtual_keccakCol _)

/-- The witness's `QKECCAK` at word `x` of slot `slot`: an input lane, a lane after twelve
rounds, or the row's cell of a spare column. -/
theorem keccakWitness_getElem (slot : ℕ) (hslot : slot < 64) (x : ℕ) (hx : x < 2 ^ s.τ 5)
    (h : x + 2 ^ s.τ 5 * slot < 2 ^ (s.τ 5 + 6)) :
    (keccakWitness prog s w)[x + 2 ^ s.τ 5 * slot]'h =
      if h : slot < 25 then inLaneOf prog s w x ⟨slot, h⟩
      else if h' : slot < 50 then
        stateLanes (keccakSegment 0 (laneState (inLaneOf prog s w x))) ⟨slot - 25, by omega⟩
      else cellOf (tableAt w 5) x (spareColumn (slot - 50)) := by
  have hp : 0 < 2 ^ s.τ 5 := Nat.two_pow_pos _
  have hd : (x + 2 ^ s.τ 5 * slot) / 2 ^ s.τ 5 = slot := by
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx, Nat.zero_add]
  have hm : (x + 2 ^ s.τ 5 * slot) % 2 ^ s.τ 5 = x := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  unfold keccakWitness
  simp only [Vector.getElem_ofFn, hd, hm]

/-- **The Keccak region of the stack of a witness holds**: at every step, its slots `25 … 49`
are the first twelve rounds of its slots `0 … 24`, as the honest `QKECCAK` is built. -/
theorem keccakHolds_stackOf :
    (keccakRegion prog s).Holds
      ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s) (stackOf prog s w)) := by
  intro x
  have hin : (fun l : Fin 25 ↦ (keccakRegion prog s).word
      ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s) (stackOf prog s w)) (0 + l)
        x) = inLaneOf prog s w x := by
    funext l
    rw [Nat.zero_add]
    refine (word_stackOf prog s w l (by omega) x).trans ?_
    rw [keccakWitness_getElem prog s w l (by omega) _ x.isLt, dite_eq_left l.isLt]
  have hmid : (fun l : Fin 25 ↦ (keccakRegion prog s).word
      ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s) (stackOf prog s w)) (25 + l)
        x) = stateLanes (keccakSegment 0 (laneState (inLaneOf prog s w x))) := by
    funext l
    refine (word_stackOf prog s w (25 + l) (by omega) x).trans ?_
    rw [keccakWitness_getElem prog s w (25 + l) (by omega) _ x.isLt,
      dite_eq_right (by omega), dite_eq_left (by omega)]
    congr 1
    ext
    simp
  simp only [KeccakRegion.state]
  rw [hin, hmid, laneState_stateLanes]

/-- The stack of a witness satisfies the Keccak predicate. -/
theorem aux_stackOf : (leanIsaInstance prog s).aux (stackOf prog s w) := by
  intro r hr
  obtain rfl := (Option.some.inj hr).symm
  exact keccakHolds_stackOf prog s w

/-- The state `QKECCAK` holds in slots `0 … 24` at step `x` of the stack of a witness: the row's
input lanes. -/
theorem state_stackOf (x : Fin (2 ^ s.τ 5)) :
    (keccakRegion prog s).state
        ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s) (stackOf prog s w)) 0 x =
      laneState (inLaneOf prog s w x) := by
  simp only [KeccakRegion.state]
  congr 1
  funext l
  rw [Nat.zero_add]
  refine (word_stackOf prog s w l (by omega) x).trans ?_
  rw [keccakWitness_getElem prog s w l (by omega) _ x.isLt, dite_eq_left l.isLt]

/-- Output word `o` of the stack of a witness at step `x`: the word of Keccak-f[1600] of the row's
input lanes. -/
theorem outCol_stackOf (o : Fin 35) (x : Fin (2 ^ s.τ 5)) :
    ((leanIsaInstance prog s).column (stackOf prog s w) (outCol o)).values.get x =
      (outWordsOf (keccakF1600 (laneState (inLaneOf prog s w x))))[o] := by
  rw [column_outCol_of_aux prog s _ (aux_stackOf prog s w), state_stackOf]

/-- Previous-row word `p` of the stack of a witness at step `x`: zero at step `0`, else output
word `prevWord p` of Keccak-f[1600] of the input lanes of the row before. -/
theorem prevCol_stackOf (p : Fin 29) (x : Fin (2 ^ s.τ 5)) :
    ((leanIsaInstance prog s).column (stackOf prog s w) (prevCol p)).values.get x =
      if x.val = 0 then 0 else
        (outWordsOf (keccakF1600 (laneState (inLaneOf prog s w (x.val - 1)))))[prevWord p] := by
  rw [column_prevCol]
  split_ifs with h0
  · rfl
  · have e := column_outCol prog s (stackOf prog s w) (prevWord p)
      ⟨x.val - 1, (Nat.sub_le _ _).trans_lt x.isLt⟩
    rw [outCol_stackOf] at e
    exact e.symm

/-- Input word `v` of the stack of a witness at step `x`: the word of the row's input lanes, its
`F` and its `fill1` (the `KECCAK` table's columns `2` and `3`). -/
theorem inwCol_stackOf (v : Fin 39) (x : Fin (2 ^ s.τ 5)) :
    ((leanIsaInstance prog s).column (stackOf prog s w) (inwCol v)).values.get x =
      (inWordsOf (laneState (inLaneOf prog s w x)) (cellOf (tableAt w 5) x 2)
        (cellOf (tableAt w 5) x 3))[v] := by
  rw [column_inwCol, state_stackOf, word_stackOf prog s w _ (by decide) x,
    word_stackOf prog s w _ (by decide) x, keccakWitness_getElem prog s w _ (by decide) _ x.isLt,
    keccakWitness_getElem prog s w _ (by decide) _ x.isLt]
  rfl

/-! ## Rows of the two blocks -/

/-- The cells of a memory-block row: the limbs at `0, 1`, the finalize count at `3`. -/
private theorem memRow_cells (m : Vector K 2) (idx cnt : K) :
    (toElements (⟨m, idx, cnt⟩ : MemRow K)).toArray[0]?.getD 0 = m[0] ∧
    (toElements (⟨m, idx, cnt⟩ : MemRow K)).toArray[1]?.getD 0 = m[1] ∧
    (toElements (⟨m, idx, cnt⟩ : MemRow K)).toArray[3]?.getD 0 = cnt := by
  simp [explicit_provable_type, ProvableStruct.componentsToElements, ProvableStruct.toComponents,
    toComponents, circuit_norm]
  refine ⟨?_, ?_, ?_⟩ <;> rw [Vector.getElem_append] <;> simp

/-- Cell `memRowCell k` of a memory-block row is its column `k`: a limb, or the finalize count. -/
private theorem memRow_cell (m : Vector K 2) (idx cnt : K) (k : Fin 3) :
    (toElements (⟨m, idx, cnt⟩ : MemRow K)).toArray[memRowCell k]?.getD 0 =
      ![m[0], m[1], cnt] k := by
  obtain ⟨c0, c1, c3⟩ := memRow_cells m idx cnt
  fin_cases k
  exacts [c0, c1, c3]

/-- The finalize count of a bytecode-block row is its cell `1`. -/
private theorem bytecodeRow_cell (i : Fin (2 ^ prog.logSize)) (c : K) :
    (toElements (bytecodeRowOf prog i c)).toArray[1]?.getD 0 = c := by
  simp [bytecodeRowOf, explicit_provable_type, ProvableStruct.componentsToElements,
    ProvableStruct.toComponents, toComponents, circuit_norm]
  rw [Vector.getElem_append]
  simp only [lt_self_iff_false, ↓reduceDIte, tsub_self]
  rw [Vector.getElem_append]
  simp

/-! ## The sizes of a witness -/

variable {prog s w}

/-- The sizes a witness carries: its memory size and its tables' row counts. -/
def witnessSizes (w : EnsembleWitness (leanIsaEnsemble prog κ)) (h : 0 < (imageOf w.data).1) :
    Sizes :=
  ⟨(imageOf w.data).1, h, fun j ↦ (opTable w j).table.length⟩

/-- `Sizes.ofWitness` returns the sizes the witness carries. -/
theorem eq_of_ofWitness (hs : Sizes.ofWitness w = some s) :
    ∃ h, s = witnessSizes w h := by
  unfold Sizes.ofWitness at hs
  split_ifs at hs with h
  exact ⟨h, (Option.some.inj hs).symm⟩

/-- A witness satisfying the constraint system has its sizes. -/
theorem sizes_of_satisfiedBy {input : PublicInput} (h : SatisfiedBy prog input w) :
    ∃ s, Sizes.ofWitness w = some s := by
  unfold Sizes.ofWitness
  have hp : 0 < (imageOf w.data).1 := lt_of_lt_of_le (by decide) h.caps.minLogMem_le
  simp only [hp, dite_true]
  exact ⟨_, rfl⟩

/-! ## The stack of a witness agrees with it -/

/-- A cell of a table, as a row's cell. -/
private theorem cellOf_eq (t : Air.Flat.Table K) {x : ℕ} (hx : x < t.table.length) (i : ℕ) :
    cellOf t x i = (t.table[x]'hx)[i]?.getD 0 := by
  rw [cellOf, List.getElem?_eq_getElem hx]
  rfl

/-- The input lanes of an executed `KECCAK` row of a witness are its cells `16 … 40`. -/
private theorem inLaneOf_executed (x : ℕ) (hx : x < s.rows 5) (l : Fin 25) :
    inLaneOf prog s w x l = cellOf (tableAt w 5) x (16 + l) := by
  simp [inLaneOf, hx]

/-- The row of an executed `KECCAK` row of a witness: its lanes are the row's input lanes. -/
private theorem lanes_executed (x : ℕ) (hx : x < s.rows 5) (hx' : x < (keccakRows w).length) :
    (keccakRowAt w (keccakRows w)[x]).lanes = laneState (inLaneOf prog s w x) := by
  unfold KeccakRow.lanes laneState
  refine congrArg Vector.ofFn (funext fun l ↦ congrArg K.lane ?_)
  rw [keccakRowAt_lin, inLaneOf_executed x hx, cellOf_eq _ hx']

section Valid

variable {input : PublicInput} (h : SatisfiedBy prog input w) (hs : Sizes.ofWitness w = some s)
include h hs

/-- Output word `o` of an executed `KECCAK` row of a witness satisfying the constraint system: the
word of Keccak-f[1600] of its input lanes. -/
theorem outWord_of_satisfiedBy (x : ℕ) (hx : x < s.rows 5) (o : Fin 35) :
    cellOf (tableAt w 5) x (41 + o) =
      (outWordsOf (keccakF1600 (laneState (inLaneOf prog s w x))))[o] := by
  obtain ⟨hp, rfl⟩ := eq_of_ofWitness hs
  have hx' : x < (keccakRows w).length := hx
  have hv := (h.keccak_valid x hx').1.1 o
  rw [keccakRowAt_out, lanes_executed x hx hx'] at hv
  rw [cellOf_eq _ hx', hv, outputWordK, outWordsOf, Fin.getElem_fin, Vector.getElem_ofFn, K.ofBits,
    UInt64.ofNat_toNat]

/-- Input word `v` of an executed `KECCAK` row of a witness satisfying the constraint system: the
word of its input lanes, its `F` and its `fill1`. -/
theorem inWord_of_satisfiedBy (x : ℕ) (hx : x < s.rows 5) (v : Fin 39) :
    cellOf (tableAt w 5) x (106 + v) =
      (inWordsOf (laneState (inLaneOf prog s w x)) (cellOf (tableAt w 5) x 2)
        (cellOf (tableAt w 5) x 3))[v] := by
  obtain ⟨hp, rfl⟩ := eq_of_ofWitness hs
  have hx' : x < (keccakRows w).length := hx
  have hv := (h.keccak_valid x hx').1.2 v
  rw [keccakRowAt_inw, keccakRowAt_fword, keccakRowAt_fill1, lanes_executed x hx hx'] at hv
  rw [cellOf_eq _ hx', hv, cellOf_eq _ hx', cellOf_eq _ hx', inputWordK, inWordsOf,
    Fin.getElem_fin, Vector.getElem_ofFn, K.ofBits, UInt64.ofNat_toNat]

/-- Previous-row word `p` of an executed `KECCAK` row of a witness satisfying the constraint
system: zero at row `0`, else output word `keccakPrevWords[p]` of the row before. -/
theorem prevWord_of_satisfiedBy (x : ℕ) (hx : x < s.rows 5) (p : Fin 29) :
    cellOf (tableAt w 5) x (76 + p) = if x = 0 then 0 else
      cellOf (tableAt w 5) (x - 1) (41 + Verifier.keccakPrevWords.getD p 0) := by
  obtain ⟨hp, rfl⟩ := eq_of_ofWitness hs
  have hx' : x < (tableAt w 5).table.length := hx
  have hv := (h.keccak_valid x hx').2.2 p
  rw [keccakRowAt_prev] at hv
  rw [cellOf_eq _ hx', hv]
  split_ifs with h0
  · rfl
  · have hlt : Verifier.keccakPrevWords.getD p 0 < 35 := prevWord_eq p ▸ (prevWord p).isLt
    rw [cellOf_eq _ (by omega : x - 1 < (tableAt w 5).table.length)]
    simp only [KeccakRow.outCol, hlt, ↓reduceDIte]
    exact keccakRowAt_out w _ ⟨_, hlt⟩

/-- The index of an executed `KECCAK` row of a witness satisfying the constraint system is
`g^x`. -/
theorem idx_of_satisfiedBy (x : ℕ) (hx : x < s.rows 5) :
    cellOf (tableAt w 5) x 105 = addressOfIndex x := by
  obtain ⟨hp, rfl⟩ := eq_of_ofWitness hs
  have hx' : x < (tableAt w 5).table.length := hx
  have hv := (h.keccak_valid x hx').2.1
  rw [keccakRowAt_idx] at hv
  rw [cellOf_eq _ hx', hv]

end Valid

/-- Within its width, an opcode table of a witness satisfying the constraint system is the
stack's executed rows: a committed column its cells, a `KECCAK` input lane or spare column
`QKECCAK`'s slots, a `KECCAK` derived column its output words, previous-row words, index and input
words. -/
private theorem cells_stackOf {input : PublicInput} (h : SatisfiedBy prog input w)
    (hp : 0 < (imageOf w.data).1) (j : Fin 6) (x : Fin ((witnessSizes w hp).rows j))
    (i : Fin (opcodeComponent j).width) :
    cellOf (opTable w j) x i =
      (leanIsaInstance prog (witnessSizes w hp)).row
        (stackOf prog (witnessSizes w hp) w) (opIdx j)
          (Fin.castLE ((witnessSizes w hp).rows_le j) x) i := by
  have hs : Sizes.ofWitness w = some (witnessSizes w hp) := by
    unfold Sizes.ofWitness
    simp only [hp, dite_true]
    rfl
  by_cases hv : IsVirtual ⟨opIdx j, i⟩
  swap
  · refine Eq.symm ((column_stackOf prog _ w ⟨opIdx j, i⟩ hv _).trans ?_)
    exact Vector.getElem_ofFn _
  have hj : j = 5 := Fin.ext (by have := congrArg Fin.val hv.1; simp [opIdx] at this; omega)
  subst hj
  have hw : (opcodeComponent 5).width = 159 := width_keccak
  have hx : x.val < 2 ^ (witnessSizes w hp).τ 5 :=
    lt_of_lt_of_le x.isLt ((witnessSizes w hp).rows_le 5)
  rcases hv.cases with hl | hsp | hd
  · have hl1 : 16 ≤ i.val := hl.2.1
    have hl2 : i.val < 41 := hl.2.2
    obtain ⟨l, hil⟩ : ∃ l : Fin 25, i = ⟨16 + l.val, by have := l.isLt; rw [hw]; omega⟩ :=
      ⟨⟨i.val - 16, by omega⟩, Fin.ext (by simp only; omega)⟩
    rw [hil]
    refine Eq.trans ?_ (column_inCol prog _ _ l _).symm
    refine Eq.trans ?_ (word_stackOf prog _ w l (by omega) _).symm
    refine Eq.trans ?_ (keccakWitness_getElem prog _ w l (by omega) x.val hx _).symm
    rw [dite_eq_left l.isLt]
    exact (inLaneOf_executed x x.isLt l).symm
  · obtain ⟨h50, hcol⟩ := qSlot_spare hsp
    refine Eq.trans ?_ (column_spare prog _ _ _ hsp
      (Fin.castLE ((witnessSizes w hp).rows_le 5) x)).symm
    refine Eq.trans ?_ (word_stackOf prog _ w _ (qSlot _).isLt _).symm
    refine Eq.trans ?_ (keccakWitness_getElem prog _ w _ (qSlot _).isLt x.val hx _).symm
    rw [dite_eq_right (by omega), dite_eq_right (by omega), hcol]
    rfl
  · have h41 : 41 ≤ i.val := hd.2.1
    have h145 : i.val < 145 := hd.2.2
    by_cases h76 : i.val < 76
    · obtain ⟨o, hio⟩ : ∃ o : Fin 35, i = ⟨41 + o.val, by have := o.isLt; rw [hw]; omega⟩ :=
        ⟨⟨i.val - 41, by omega⟩, Fin.ext (by simp only; omega)⟩
      rw [hio]
      refine Eq.trans ?_ (outCol_stackOf prog _ w o _).symm
      exact outWord_of_satisfiedBy h hs x x.isLt o
    by_cases h105 : i.val < 105
    · obtain ⟨p, hip⟩ : ∃ p : Fin 29, i = ⟨76 + p.val, by have := p.isLt; rw [hw]; omega⟩ :=
        ⟨⟨i.val - 76, by omega⟩, Fin.ext (by simp only; omega)⟩
      rw [hip]
      refine Eq.trans ?_ (prevCol_stackOf prog _ w p _).symm
      refine (prevWord_of_satisfiedBy h hs x x.isLt p).trans ?_
      have hpw := prevWord_eq p
      split_ifs with h0 h1 h1
      · rfl
      · exact absurd h0 h1
      · exact absurd h1 h0
      · rw [← hpw]
        exact outWord_of_satisfiedBy h hs (x.val - 1) (by omega) (prevWord p)
    by_cases h106 : i.val = 105
    · have hi : i = ⟨105, by rw [hw]; omega⟩ := Fin.ext h106
      rw [hi]
      refine Eq.trans ?_ (column_idxCol prog _ _ _).symm
      exact idx_of_satisfiedBy h hs x x.isLt
    obtain ⟨v, hiv⟩ : ∃ v : Fin 39, i = ⟨106 + v.val, by have := v.isLt; rw [hw]; omega⟩ :=
      ⟨⟨i.val - 106, by omega⟩, Fin.ext (by simp only; omega)⟩
    rw [hiv]
    refine Eq.trans ?_ (inwCol_stackOf prog _ w v _).symm
    exact inWord_of_satisfiedBy h hs x x.isLt v

/-- The memory block of a witness satisfying the constraint system is the stack's. -/
private theorem memRows_stackOf {input : PublicInput} (h : SatisfiedBy prog input w)
    (hp : 0 < (imageOf w.data).1) :
    memBlockRows w = memBlockRowsOf prog (witnessSizes w hp)
      (stackOf prog (witnessSizes w hp) w) := by
  obtain ⟨idx, cnt, hrows⟩ := h.seed_rows
  have hlen : (memBlockRows w).length = 2 ^ (imageOf w.data).1 := by
    rw [hrows, List.length_ofFn]
  have hrow : ∀ x : Fin (2 ^ (imageOf w.data).1),
      (memBlockRows w)[x.val]'(by rw [hlen]; exact x.isLt) =
        (toElements (⟨#v[((imageOf w.data).2 x).limb 0, ((imageOf w.data).2 x).limb 1], idx x,
          cnt x⟩ : MemRow K)).toArray :=
    fun x ↦ by simp only [hrows, List.getElem_ofFn]
  have hidx : ∀ x : Fin (2 ^ (imageOf w.data).1), idx x = addressOfIndex x := fun x ↦ by
    have := h.index_columns x.val (by rw [hlen]; exact x.isLt)
    rw [hrow, memRowAt_toElements] at this
    exact this
  have hcell : ∀ (k : Fin 3) (x : Fin (2 ^ (imageOf w.data).1)),
      cell prog (witnessSizes w hp) (stackOf prog (witnessSizes w hp) w) (memCol k) x =
        ((memBlockRows w)[x.val]'(by rw [hlen]; exact x.isLt))[memRowCell k]?.getD 0 :=
    fun k x ↦ (column_stackOf prog (witnessSizes w hp) w (memCol k) (fun hk ↦ by
      have := congrArg Fin.val hk.1; simp [memCol, opIdx] at this) x).trans
        ((Vector.getElem_ofFn _).trans (cellOf_eq _ _ _))
  rw [hrows, memBlockRowsOf]
  refine congrArg List.ofFn (funext fun x ↦ ?_)
  simp only [hcell, hrow x, hidx x, memRow_cell]
  rfl

/-- The bytecode block of a witness satisfying the constraint system is the stack's. -/
private theorem bytecodeRows_stackOf {input : PublicInput} (h : SatisfiedBy prog input w)
    (hp : 0 < (imageOf w.data).1) :
    bytecodeBlockRows w = bytecodeBlockRowsOf prog (witnessSizes w hp)
      (stackOf prog (witnessSizes w hp) w) := by
  obtain ⟨cntFin, hrows⟩ := h.bytecode_rows
  have hlen : (bytecodeBlockRows w).length = 2 ^ prog.logSize := by
    rw [hrows, List.length_ofFn]
  have hrow : ∀ i : Fin (2 ^ prog.logSize),
      (bytecodeBlockRows w)[i.val]'(by rw [hlen]; exact i.isLt) =
        (toElements (bytecodeRowOf prog i (cntFin i))).toArray :=
    fun i ↦ by simp only [hrows, List.getElem_ofFn]
  have hcell : ∀ i : Fin (2 ^ prog.logSize),
      cell prog (witnessSizes w hp) (stackOf prog (witnessSizes w hp) w) bfcntCol i =
        ((bytecodeBlockRows w)[i.val]'(by rw [hlen]; exact i.isLt))[1]?.getD 0 :=
    fun i ↦ (column_stackOf prog (witnessSizes w hp) w bfcntCol (by decide) i).trans
      ((Vector.getElem_ofFn _).trans (cellOf_eq _ _ _))
  rw [hrows, bytecodeBlockRowsOf]
  refine congrArg List.ofFn (funext fun i ↦ ?_)
  simp only [hcell, hrow i, bytecodeRow_cell]

/-- The stack of a witness satisfying the constraint system agrees with it. -/
theorem agrees_stackOf {input : PublicInput} (h : SatisfiedBy prog input w)
    (hs : Sizes.ofWitness w = some s) : Agrees s (stackOf prog s w) w := by
  obtain ⟨hp, rfl⟩ := eq_of_ofWitness hs
  exact ⟨fun j ↦ rfl, cells_stackOf h hp, memRows_stackOf h hp, bytecodeRows_stackOf h hp⟩

/-! ## The relation of the stack -/

/-- A limb column of the memory on the stack of a witness satisfying the constraint system is
that limb of the image the data names. -/
private theorem memLimb_stackOf {input : PublicInput} (h : SatisfiedBy prog input w)
    (hp : 0 < (imageOf w.data).1) (k : Fin 2) (x : Fin (2 ^ (imageOf w.data).1)) :
    cell prog (witnessSizes w hp) (stackOf prog (witnessSizes w hp) w) (memCol k.castSucc) x =
      ((imageOf w.data).2 x).limb k := by
  obtain ⟨idx, cnt, hrows⟩ := h.seed_rows
  have hlen : (memBlockRows w).length = 2 ^ (imageOf w.data).1 := by
    rw [hrows, List.length_ofFn]
  refine (column_stackOf prog (witnessSizes w hp) w (memCol k.castSucc) (fun hk ↦ by
    have := congrArg Fin.val hk.1; simp [memCol, opIdx] at this) x).trans
      ((Vector.getElem_ofFn _).trans ((cellOf_eq _ (by rw [hlen]; exact x.isLt) _).trans ?_))
  have hrow : (memBlockRows w)[x.val]'(by rw [hlen]; exact x.isLt) =
      (toElements (⟨#v[((imageOf w.data).2 x).limb 0, ((imageOf w.data).2 x).limb 1], idx x,
        cnt x⟩ : MemRow K)).toArray := by
    simp only [hrows, List.getElem_ofFn]
  simp only [hrow, memRow_cell]
  fin_cases k <;> rfl

/-- The image a witness satisfying the constraint system names holds the public words at
`g^0` and `g^1`. -/
private theorem image_words {input : PublicInput} (h : SatisfiedBy prog input w)
    (h0 : 0 < 2 ^ (imageOf w.data).1) (h1 : 1 < 2 ^ (imageOf w.data).1) :
    (imageOf w.data).2 ⟨0, h0⟩ = input.word0 ∧ (imageOf w.data).2 ⟨1, h1⟩ = input.word1 := by
  have hκ : (imageOf w.data).1 < 64 := lt_of_le_of_lt h.caps.le_maxLogMem (by decide)
  have e0 := (MemoryImage.read_gpow hκ (imageOf w.data).2 ⟨0, h0⟩).symm.trans h.word0_eq
  have e1 := (MemoryImage.read_gpow hκ (imageOf w.data).2 ⟨1, h1⟩).symm.trans h.word1_eq
  exact ⟨Option.some.inj e0, Option.some.inj e1⟩

/-- The stack of a witness satisfying the constraint system holds the public lines: its memory
columns' first two cells are the public words' limbs. -/
private theorem publicLinesHold_stackOf {input : PublicInput} (h : SatisfiedBy prog input w)
    (hs : Sizes.ofWitness w = some s) :
    (leanIsaInstance prog s).PublicLinesHold input (stackOf prog s w) := by
  obtain ⟨hp, rfl⟩ := eq_of_ofWitness hs
  have h0 : 0 < 2 ^ (imageOf w.data).1 := Nat.two_pow_pos _
  have h1 : 1 < 2 ^ (imageOf w.data).1 := Nat.one_lt_two_pow hp.ne'
  obtain ⟨w0, w1⟩ := image_words h h0 h1
  have hl : ∀ k : Fin 2,
      cell prog (witnessSizes w hp) (stackOf prog (witnessSizes w hp) w) (memCol k.castSucc)
        ⟨0, h0⟩ = input.word0.limb k ∧
      cell prog (witnessSizes w hp) (stackOf prog (witnessSizes w hp) w) (memCol k.castSucc)
        ⟨1, h1⟩ = input.word1.limb k := fun k ↦
    ⟨(memLimb_stackOf h hp k _).trans (congrArg (·.limb k) w0),
      (memLimb_stackOf h hp k _).trans (congrArg (·.limb k) w1)⟩
  intro l hl'
  have hls : (publicLines prog (witnessSizes w hp) input).toList =
      [⟨memCol 0, input.lanes 0, input.lanes 2, false, hp⟩,
        ⟨memCol 1, input.lanes 1, input.lanes 3, false, hp⟩] := rfl
  change l ∈ (publicLines prog (witnessSizes w hp) input).toList at hl'
  rw [hls] at hl'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
  rcases hl' with rfl | rfl
  · exact ⟨(hl 0).1.trans (by simp [PublicInput.word0]),
      (hl 0).2.trans (by simp [PublicInput.word1])⟩
  · exact ⟨(hl 1).1.trans (by simp [PublicInput.word0]),
      (hl 1).2.trans (by simp [PublicInput.word1])⟩

/-! ## Honest padding

Past a table's rows the stack of a witness holds zero committed cells, input lanes, spare columns
and input words, and the output words of Keccak-f[1600] of the zero state: the public padding row
off the `KECCAK` previous-row words and index, which the stack derives from the rows before and the
row number (`padAgree_stackOf`). Every flush term reading a previous-row word or the index also
reads a column the padding zeroes (`keccak_flushes_padSafe`), so the flushes of a padding row are
the padding row's; every `KECCAK` constraint term reads such a column, so they vanish there. -/

/-- A column the instance does not derive is no derived column. -/
private theorem not_isDerived_of_isNone {c : Col}
    (h : ((leanIsaInstance prog s).derived c).isNone = true) : ¬ IsDerived c := fun hd ↦ by
  have e : derived prog s c = some fun q ↦ derivedColumn prog s q c hd := by
    unfold derived
    rw [dite_eq_left hd]
  change (derived prog s c).isNone = true at h
  simp [e] at h

/-- A count column is no derived column. -/
private theorem not_isDerived_of_count (j : Fin 6) {c : Fin (width (opIdx j))}
    (hc : c ∈ counts (opIdx j)) : ¬ IsDerived ⟨opIdx j, c⟩ := by
  rintro ⟨hj, h47, h99⟩
  have hj5 : j = 5 := Fin.ext (by have := congrArg Fin.val hj; simp [opIdx] at this; omega)
  subst hj5
  have hm : c.val ∈ countCols 5 := by
    rw [← EndToEnd.Complete.counts_eq 5]
    exact List.mem_map_of_mem hc
  simp only [countCols, List.mem_map, List.mem_range] at hm
  obtain ⟨k, -, hk⟩ := hm
  have h99' : c.val < 145 := h99
  omega

/-- The padding row is zero off the derived columns. -/
theorem padRow_of_not_isDerived (j : Fin 6) (i : Fin (width (opIdx j)))
    (h : ¬ IsDerived ⟨opIdx j, i⟩) : padRow (opIdx j) i = 0 := by
  by_cases hj : j = 5
  · subst hj
    rw [padRow_keccak, dite_eq_right]
    exact fun h' ↦ h ⟨rfl, h'.1, show i.val < 145 by omega⟩
  · exact padRow_of_ne_keccak j hj i

variable (hp : 0 < (imageOf w.data).1)
include hp

/-- **A padding cell off the derived columns** of the stack of a witness is the padding row's,
zero: past its table's rows a witness has no cell, and its input lanes are zero. -/
theorem padCell_stackOf (j : Fin 6) (x : Fin (2 ^ (witnessSizes w hp).τ j))
    (hx : (witnessSizes w hp).rows j ≤ x.val) (i : Fin (width (opIdx j)))
    (hd : ¬ IsDerived ⟨opIdx j, i⟩) :
    (leanIsaInstance prog (witnessSizes w hp)).row (stackOf prog (witnessSizes w hp) w)
      (opIdx j) x i = padRow (opIdx j) i := by
  rw [padRow_of_not_isDerived j i hd]
  have hrows : (opTable w j).table.length ≤ x.val := hx
  have hnone : (opTable w j).table[x.val]? = none := List.getElem?_eq_none hrows
  by_cases hv : IsVirtual ⟨opIdx j, i⟩
  · have hj : j = 5 := Fin.ext (by have := congrArg Fin.val hv.1; simp [opIdx] at this; omega)
    subst hj
    have hw : width (opIdx 5) = 159 := width_keccak
    rcases hv.cases with hl | hsp | hd'
    · have hl1 : 16 ≤ i.val := hl.2.1
      have hl2 : i.val < 41 := hl.2.2
      obtain ⟨l, hil⟩ : ∃ l : Fin 25, i = ⟨16 + l.val, by have := l.isLt; rw [hw]; omega⟩ :=
        ⟨⟨i.val - 16, by omega⟩, Fin.ext (by simp only; omega)⟩
      rw [hil]
      refine (column_inCol prog _ _ l x).trans ?_
      refine (word_stackOf prog _ w l (by omega) x).trans ?_
      rw [keccakWitness_getElem prog _ w l (by omega) _ x.isLt, dite_eq_left l.isLt]
      simp [inLaneOf, Nat.not_lt.mpr hx]
    · obtain ⟨h50, hcol⟩ := qSlot_spare hsp
      refine (column_spare prog _ _ _ hsp x).trans ?_
      refine (word_stackOf prog _ w _ (qSlot _).isLt x).trans ?_
      rw [keccakWitness_getElem prog _ w _ (qSlot _).isLt _ x.isLt, dite_eq_right (by omega),
        dite_eq_right (by omega), hcol]
      have hnone' : (tableAt w 5).table[x.val]? = none := hnone
      simp [cellOf, hnone']
    · exact absurd hd' hd
  · refine (column_stackOf prog _ w ⟨opIdx j, i⟩ hv x).trans ?_
    refine (Vector.getElem_ofFn _).trans ?_
    have hnone' : (tableAt w ⟨j, by omega⟩).table[x.val]? = none := hnone
    simp [cellOf, hnone']

/-- Past its rows, the stack's `KECCAK` input lanes are zero. -/
private theorem padLanes_stackOf (x : Fin (2 ^ (witnessSizes w hp).τ 5))
    (hx : (witnessSizes w hp).rows 5 ≤ x.val) :
    inLaneOf prog (witnessSizes w hp) w x = fun _ ↦ 0 := by
  funext l
  simp [inLaneOf, Nat.not_lt.mpr hx]

/-- Past its rows, the stack's `KECCAK` output words are the padding row's: those of
Keccak-f[1600] of the zero state, the input lanes being zero. -/
private theorem padOut_stackOf (x : Fin (2 ^ (witnessSizes w hp).τ 5))
    (hx : (witnessSizes w hp).rows 5 ≤ x.val) (o : Fin 35) :
    ((leanIsaInstance prog (witnessSizes w hp)).column (stackOf prog (witnessSizes w hp) w)
      (outCol o)).values.get x =
        padRow (opIdx 5) ⟨41 + o.val, by have := o.isLt; rw [width_keccak]; omega⟩ := by
  rw [outCol_stackOf, padLanes_stackOf hp x hx, padRow_keccak,
    dite_eq_left (show 41 ≤ 41 + o.val ∧ 41 + o.val < 76 by omega)]
  have e : ∀ {V : Vector K 35} (n : ℕ) (hn : n < 35), n = o.val → V[o] = V[n]'hn := by
    intro V n hn hno
    subst hno
    rfl
  exact e _ _ (by show 41 + o.val - 41 = o.val; omega)

omit hp in
/-- A word of zero slots is zero. -/
private theorem wordOf_zeros (ws : List Verifier.Window) : Verifier.wordOf ws (fun _ ↦ 0) = 0 := by
  unfold Verifier.wordOf
  exact List.foldl_fixed' (fun w ↦ by split <;> simp) ws

/-- Past its rows, the stack's `KECCAK` input words are zero: words of zero lanes, a zero `F` and a
zero `fill1`. -/
private theorem padInw_stackOf (x : Fin (2 ^ (witnessSizes w hp).τ 5))
    (hx : (witnessSizes w hp).rows 5 ≤ x.val) (v : Fin 39) :
    ((leanIsaInstance prog (witnessSizes w hp)).column (stackOf prog (witnessSizes w hp) w)
      (inwCol v)).values.get x = 0 := by
  have hnone : (tableAt w 5).table[x.val]? = none := List.getElem?_eq_none hx
  have hc : ∀ i, cellOf (tableAt w 5) x i = 0 := fun i ↦ by simp [cellOf, hnone]
  rw [inwCol_stackOf, padLanes_stackOf hp x hx, hc, hc, inWordsOf, Fin.getElem_fin,
    Vector.getElem_ofFn, Verifier.inputWords]
  have hz : (fun s ↦ if s = Verifier.flagSlot then (0 : K).lane else if s = Verifier.fillSlot then
      (0 : K).lane else Keccak.lane (laneState fun _ : Fin 25 ↦ (0 : K)) s) = fun _ ↦ 0 := by
    funext s
    split_ifs
    · rfl
    · rfl
    · unfold laneState Keccak.lane
      rw [Vector.toArray_ofFn, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
      split <;> rfl
  rw [hz]
  simp only [wordOf_zeros, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (List.range Verifier.keccakInputWords)[v.val]? <;> rfl

/-- **A padding row of the stack agrees with the padding row** at every column but the `KECCAK`
previous-row words and index, and is zero, as the padding row, below the output words and from
the input words on. -/
private theorem padAgree_stackOf (x : Fin (2 ^ (witnessSizes w hp).τ 5))
    (hx : (witnessSizes w hp).rows 5 ≤ x.val) (v : ℕ) :
    (¬ (76 ≤ v ∧ v < 106) →
      EndToEnd.Complete.rowK ((leanIsaInstance prog (witnessSizes w hp)).row
        (stackOf prog (witnessSizes w hp) w) (opIdx 5) x) v =
          EndToEnd.Complete.rowK (padRow (opIdx 5)) v) ∧
    (v < 41 ∨ 106 ≤ v →
      EndToEnd.Complete.rowK ((leanIsaInstance prog (witnessSizes w hp)).row
        (stackOf prog (witnessSizes w hp) w) (opIdx 5) x) v = 0 ∧
          EndToEnd.Complete.rowK (padRow (opIdx 5)) v = 0) := by
  have hw : width (opIdx 5) = 159 := width_keccak
  by_cases hv : v < width (opIdx 5)
  swap
  · have hv' : ¬ v < (shape prog (witnessSizes w hp)).width (opIdx 5) := hv
    simp [EndToEnd.Complete.rowK, hv, hv']
  have hcell : ∀ hd : ¬ (41 ≤ v ∧ v < 145),
      (leanIsaInstance prog (witnessSizes w hp)).row (stackOf prog (witnessSizes w hp) w) (opIdx 5)
        x ⟨v, hv⟩ = padRow (opIdx 5) ⟨v, hv⟩ ∧ padRow (opIdx 5) ⟨v, hv⟩ = 0 := fun hd ↦ by
    have hnd : ¬ IsDerived ⟨opIdx 5, ⟨v, hv⟩⟩ := fun h ↦ hd ⟨h.2.1, h.2.2⟩
    exact ⟨padCell_stackOf hp 5 x hx _ hnd, padRow_of_not_isDerived 5 _ hnd⟩
  have hinw : 106 ≤ v → v < 145 →
      (leanIsaInstance prog (witnessSizes w hp)).row (stackOf prog (witnessSizes w hp) w) (opIdx 5)
        x ⟨v, hv⟩ = 0 ∧ padRow (opIdx 5) ⟨v, hv⟩ = 0 := fun h1 h2 ↦ by
    obtain ⟨u, rfl⟩ : ∃ u : Fin 39, v = 106 + u.val := ⟨⟨v - 106, by omega⟩, by simp only; omega⟩
    refine ⟨padInw_stackOf hp x hx u, ?_⟩
    rw [padRow_keccak, dite_eq_right (by simp only; omega)]
  have hv' : v < (shape prog (witnessSizes w hp)).width (opIdx 5) := hv
  simp only [EndToEnd.Complete.rowK, hv, hv', dite_true]
  refine ⟨fun hpv ↦ ?_, fun hz ↦ ?_⟩
  · by_cases h41 : 41 ≤ v ∧ v < 145
    · by_cases h76 : v < 76
      · obtain ⟨o, rfl⟩ : ∃ o : Fin 35, v = 41 + o.val := ⟨⟨v - 41, by omega⟩, by simp only; omega⟩
        exact padOut_stackOf hp x hx o
      · obtain ⟨h1, h2⟩ := hinw (by omega) h41.2
        exact h1.trans h2.symm
    · exact (hcell h41).1
  · by_cases h41 : 41 ≤ v ∧ v < 145
    · exact hinw (by omega) h41.2
    · obtain ⟨h1, h2⟩ := hcell h41
      exact ⟨h1.trans h2, h2⟩

omit hp in
/-- Two assignments give a list of terms one value when every term reads columns on which they
agree, or a column zero in both. -/
private theorem termsEval_congr_safe {r r' : ℕ → K} (l : EndToEnd.Complete.Terms K)
    (h : ∀ t ∈ l, (∀ v ∈ t.1, r v = r' v) ∨ ∃ v ∈ t.1, r v = 0 ∧ r' v = 0) :
    EndToEnd.Complete.termsEval r l = EndToEnd.Complete.termsEval r' l := by
  induction l with
  | nil => rw [EndToEnd.Complete.termsEval_nil, EndToEnd.Complete.termsEval_nil]
  | cons t l ih =>
    rw [EndToEnd.Complete.termsEval_cons, EndToEnd.Complete.termsEval_cons,
      ih fun t' ht' ↦ h t' (List.mem_cons_of_mem _ ht')]
    rcases h t List.mem_cons_self with ha | ⟨v, hv, h0, h0'⟩
    · rw [List.map_congr_left ha]
    · rw [List.prod_eq_zero (List.mem_map.mpr ⟨v, hv, h0⟩),
        List.prod_eq_zero (List.mem_map.mpr ⟨v, hv, h0'⟩)]

omit hp in
/-- A term of the `KECCAK` table is safe at a padding row: it reads no previous-row word or index,
or it reads a column below the output words or from the input words on. -/
def padSafe (t : List ℕ × K) : Bool :=
  t.1.all (fun v ↦ v < 76 || 106 ≤ v) || t.1.any (fun v ↦ v < 41 || 106 ≤ v)

omit hp in
/-- Every term of the `KECCAK` table's flushes is safe at a padding row. -/
theorem keccak_flushes_padSafe :
    ((EndToEnd.Complete.refNF 5 .push ++ EndToEnd.Complete.refNF 5 .pull).all fun fl ↦
      fl.all fun l ↦ l.all padSafe) = true := by
  decide +kernel

/-- **The flushes of a padding row are the padding row's.** -/
theorem padFlush_stackOf (j : Fin 6) (x : Fin (2 ^ (witnessSizes w hp).τ j))
    (hx : (witnessSizes w hp).rows j ≤ x.val) :
    ∀ fl ∈ flushes (opIdx j),
      fl.2.map (·.eval ((leanIsaInstance prog (witnessSizes w hp)).row
        (stackOf prog (witnessSizes w hp) w) (opIdx j) x)) =
      fl.2.map (·.eval (padRow (opIdx j))) := by
  intro fl hfl
  by_cases hj : j = 5
  swap
  · have hrow : (leanIsaInstance prog (witnessSizes w hp)).row (stackOf prog (witnessSizes w hp) w)
        (opIdx j) x = padRow (opIdx j) := funext fun i ↦
      padCell_stackOf hp j x hx i fun hd ↦ hj (Fin.ext (by
        have := congrArg Fin.val hd.1; simp [opIdx] at this; omega))
    exact congrArg (fun r ↦ fl.2.map (·.eval r)) hrow
  subst hj
  rw [EndToEnd.Complete.flushes_opIdx] at hfl
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hfl
  refine Vector.ext fun k hk ↦ ?_
  simp only [Vector.getElem_map]
  have e1 := EndToEnd.Complete.flushPolys_slot_eval
    ((leanIsaInstance prog (witnessSizes w hp)).row (stackOf prog (witnessSizes w hp) w)
      (opIdx 5) x) i ⟨k, hk⟩
  have e2 := EndToEnd.Complete.flushPolys_slot_eval (padRow (opIdx 5)) i ⟨k, hk⟩
  refine e1.trans (Eq.trans ?_ e2.symm)
  rw [← EndToEnd.Complete.termsEval_canon _ (EndToEnd.Complete.coordTerms i k),
    ← EndToEnd.Complete.termsEval_canon (EndToEnd.Complete.rowK (padRow (opIdx 5)))]
  refine termsEval_congr_safe _ fun t ht ↦ ?_
  -- the canonical slot is one of the verifier's, whose terms are safe
  have hmem : EndToEnd.Complete.canon (EndToEnd.Complete.coordTerms i k) ∈
      (EndToEnd.Complete.refNF 5 .push ++ EndToEnd.Complete.refNF 5 .pull).flatten := by
    have hc : (List.range 16).map (fun k ↦ EndToEnd.Complete.canon
        (EndToEnd.Complete.coordTerms i k)) ∈
          EndToEnd.Complete.clNF 5 (sideOf (channelDir i.channel)) :=
      List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨hi, by simp⟩, rfl⟩
    rw [← EndToEnd.Complete.refNF_eq_clNF] at hc
    refine List.mem_flatten.mpr ⟨_, ?_, List.mem_map_of_mem
      (f := fun k ↦ EndToEnd.Complete.canon (EndToEnd.Complete.coordTerms i k))
      (List.mem_range.mpr hk)⟩
    generalize sideOf (channelDir i.channel) = sd at hc
    cases sd with
    | push => exact List.mem_append_left _ hc
    | pull => exact List.mem_append_right _ hc
  have hsafe : padSafe t = true := by
    obtain ⟨l, hl, hl'⟩ := List.mem_flatten.mp hmem
    have := List.all_eq_true.mp keccak_flushes_padSafe l hl
    exact List.all_eq_true.mp (List.all_eq_true.mp this _ hl') t ht
  simp only [padSafe, Bool.or_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at hsafe
  rcases hsafe with ha | ⟨v, hv, hz⟩
  · exact .inl fun v hv ↦ (padAgree_stackOf hp x hx v).1 (by have := ha v hv; omega)
  · exact .inr ⟨v, hv, (padAgree_stackOf hp x hx v).2 hz⟩

/-- **The padding is honest.** On the stack of any witness, at the sizes it carries, every padding
row holds its table's public padding row off the derived columns, at its count columns, and in
every flush. -/
theorem paddingHonest_stackOf' :
    (leanIsaInstance prog (witnessSizes w hp)).PaddingHonest (stackOf prog (witnessSizes w hp) w) := by
  rintro ⟨j, hj⟩ x hx
  have h9 : (leanIsaInstance prog (witnessSizes w hp)).ntab = 9 := rfl
  match j, hj, x, hx with
  | 0, _, x, hx => exact absurd (lt_of_lt_of_le x.isLt hx) (lt_irrefl _)
  | 1, _, x, hx => exact absurd (lt_of_lt_of_le x.isLt hx) (lt_irrefl _)
  | 2, _, x, hx => exact absurd (lt_of_lt_of_le x.isLt hx) (lt_irrefl _)
  | j + 3, hj, x, hx =>
    refine ⟨fun i hi ↦ padCell_stackOf hp ⟨j, by omega⟩ x hx i (not_isDerived_of_isNone hi),
      fun c hc ↦ padCell_stackOf hp ⟨j, by omega⟩ x hx c
        (not_isDerived_of_count ⟨j, by omega⟩ hc), fun f ↦ ?_⟩
    exact padFlush_stackOf hp ⟨j, by omega⟩ x hx _ (List.getElem_mem f.isLt)

omit hp

/-- **The padding is honest** (`paddingHonest_stackOf'`), at the sizes a witness carries. -/
theorem paddingHonest_stackOf (hs : Sizes.ofWitness w = some s) :
    (leanIsaInstance prog s).PaddingHonest (stackOf prog s w) := by
  obtain ⟨hp, rfl⟩ := eq_of_ofWitness hs
  exact paddingHonest_stackOf' hp

/-- The zero row of the `JUMP` table. -/
private def jumpZeroRow : JumpRow K := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The zero row with zero local witnesses is fourteen zeros. -/
private theorem jumpRaw_zero : jumpRaw jumpZeroRow 0 0 = Array.replicate 14 0 := by
  simp [jumpRaw, rawRow, jumpZeroRow, explicit_provable_type,
    ProvableStruct.componentsToElements, ProvableStruct.toComponents, toComponents, circuit_norm]
  rfl

/-- The `JUMP` table has fourteen columns. -/
private theorem width_jump : (opcodeComponent 4).width = 14 := by decide +kernel

/-- `JUMP`'s constraint polynomials vanish at the zero row: `b + v_cond · w` and
`v_cond · (b + 1)` at zero. -/
theorem jump_constraints_zero :
    ∀ C ∈ (opcodeTable 4).constraints, C.eval (fun _ ↦ (0 : K)) = 0 := by
  have hl := List.isEmpty_iff.mp (opcode_lookups 4)
  refine (toM3_constraints_iff (opcodeComponent 4) channelSep channelDir counted hl (fun _ ↦ 0)
    (fun _ _ ↦ #[])).mpr ?_
  have he : (Array.ofFn fun _ : Fin (opcodeComponent 4).width ↦ (0 : K)) =
      jumpRaw jumpZeroRow 0 0 := by
    rw [jumpRaw_zero]
    exact Array.ext (by simp [width_jump]) (fun i _ _ ↦ by simp)
  rw [he]
  exact jumpRaw_constraints jumpZeroRow 0 0 (by simp [jumpZeroRow]) (by simp [jumpZeroRow]) _

/-- A list of terms each reading a column zero at `r` is zero at `r`. -/
private theorem termsEval_eq_zero {r : ℕ → K} (l : EndToEnd.Complete.Terms K)
    (h : ∀ t ∈ l, ∃ v ∈ t.1, r v = 0) : EndToEnd.Complete.termsEval r l = 0 := by
  induction l with
  | nil => exact EndToEnd.Complete.termsEval_nil r
  | cons t l ih =>
    obtain ⟨v, hv, h0⟩ := h t List.mem_cons_self
    rw [EndToEnd.Complete.termsEval_cons, ih fun t' ht' ↦ h t' (List.mem_cons_of_mem _ ht'),
      List.prod_eq_zero (List.mem_map.mpr ⟨v, hv, h0⟩)]
    ring

/-- Every term of `KECCAK`'s constraints reads an input lane or an input word. -/
private theorem keccak_constraint_terms :
    ∀ l ∈ (opcodeComponent 5).rowOperations.constraints.map
      (EndToEnd.Complete.canon ∘ EndToEnd.Complete.exprTerms), ∀ t ∈ l,
        ∃ v ∈ t.1, v < 41 ∨ 106 ≤ v := by
  rw [EndToEnd.Complete.keccak_constraints_canon]
  decide +kernel

include hp in
/-- **The constraints vanish on a padding row of the stack**: `JUMP`'s at the zero row, every term
of `KECCAK`'s reads an input lane or an input word, zero there, and the other tables have none. -/
theorem padConstraints_stackOf (j : Fin 6) (x : Fin (2 ^ (witnessSizes w hp).τ j))
    (hx : (witnessSizes w hp).rows j ≤ x.val) :
    ∀ C ∈ (opcodeTable j).constraints, C.eval ((leanIsaInstance prog (witnessSizes w hp)).row
      (stackOf prog (witnessSizes w hp) w) (opIdx j) x) = 0 := by
  intro C hC
  by_cases h5 : j = 5
  · subst h5
    let r : Fin (width (opIdx 5)) → K := (leanIsaInstance prog (witnessSizes w hp)).row
      (stackOf prog (witnessSizes w hp) w) (opIdx 5) x
    show C.eval r = 0
    have hm : ofK (C.eval r) ∈ (LeanIsa.constraints (opIdx 5)).map fun P ↦ ofK (P.eval r) :=
      List.mem_map_of_mem hC
    rw [EndToEnd.Complete.instConstraints_eval 5 r] at hm
    obtain ⟨l, hl, he⟩ := List.mem_map.mp hm
    have hterms := keccak_constraint_terms l hl
    refine (map_eq_zero_iff (algebraMap K E) (algebraMap K E).injective).mp (he.symm.trans ?_)
    rw [termsEval_eq_zero _ fun t ht ↦ ?_]
    · exact _root_.map_zero (algebraMap K E)
    · obtain ⟨v, hv, h47⟩ := hterms t ht
      exact ⟨v, hv, ((padAgree_stackOf hp x hx v).2 h47).1⟩
  · have hrow : (leanIsaInstance prog (witnessSizes w hp)).row (stackOf prog (witnessSizes w hp) w)
        (opIdx j) x = padRow (opIdx j) := funext fun i ↦
      padCell_stackOf hp j x hx i fun hd ↦ h5 (Fin.ext (by
        have := congrArg Fin.val hd.1; simp [opIdx] at this; omega))
    have hz : padRow (opIdx j) = fun _ ↦ 0 := funext fun i ↦
      padRow_of_not_isDerived j i fun hd ↦ h5 (Fin.ext (by
        have := congrArg Fin.val hd.1; simp [opIdx] at this; omega))
    rw [hrow, hz]
    by_cases h4 : j = 4
    · subst h4
      exact jump_constraints_zero C hC
    · have hnil := EndToEnd.Complete.constraints_opIdx_ne_jump j h4 h5
      have hlen := congrArg List.length (EndToEnd.Complete.instConstraints_eval j (fun _ ↦ 0))
      simp only [List.length_map, hnil, List.map_nil, List.length_nil] at hlen
      exact absurd (List.length_pos_of_mem hC) (by
        change ¬ 0 < (LeanIsa.constraints (opIdx j)).length
        omega)

/-- **The adaptor, completeness.** A witness satisfying leanISA's constraint system on the input
stacks, at the sizes it carries, into a column satisfying the leanISA instance's relation: the
executed rows are the witness's, the padding rows its tables' padding rows. -/
theorem m3Holds_stackOf {input : PublicInput} (h : SatisfiedBy prog input w)
    (hs : Sizes.ofWitness w = some s) :
    M3Holds (leanIsaInstance prog s) input (stackOf prog s w) := by
  have hA := agrees_stackOf h hs
  refine ⟨?_, (balanced_iff_pairs hA).mpr fun k ↦ ?_, (countsNonzero_iff hA).mp h.counts_nonzero,
    ?_, ?_⟩
  · intro j' C hC x
    have h9 : (leanIsaInstance prog s).ntab = 9 := rfl
    rcases j' with ⟨_ | _ | _ | j, hj⟩
    · exact absurd hC List.not_mem_nil
    · exact absurd hC List.not_mem_nil
    · exact absurd hC List.not_mem_nil
    · by_cases hx : x.val < s.rows ⟨j, by omega⟩
      · have hmem : opTable w ⟨j, by omega⟩ ∈ w.tables := mem_tables_iff.mpr ⟨⟨j, by omega⟩, rfl⟩
        exact (opcode_constraints_iff hA ⟨j, by omega⟩).mp (h.constraints _ hmem) ⟨x.val, hx⟩ C hC
      · obtain ⟨hp, rfl⟩ := eq_of_ofWitness hs
        exact padConstraints_stackOf hp ⟨j, by omega⟩ x (Nat.not_lt.mp hx) C hC
  · fin_cases k
    exacts [h.state_balanced, h.mem_balanced, h.bytecode_balanced]
  · exact publicLinesHold_stackOf h hs
  · intro r hr
    obtain rfl := Option.mem_def.mp hr |> Option.some.inj |>.symm
    exact keccakHolds_stackOf prog s w

/-- **The adaptor, completeness, with honest padding.** A witness satisfying leanISA's constraint
system stacks, at the sizes it carries, into a column satisfying the leanISA instance's relation
whose padding rows hold the public padding row, the relation the protocol's completeness starts
from. -/
theorem m3Honest_stackOf {input : PublicInput} (h : SatisfiedBy prog input w)
    (hs : Sizes.ofWitness w = some s) :
    M3Honest (leanIsaInstance prog s) input (stackOf prog s w) :=
  ⟨m3Holds_stackOf h hs, paddingHonest_stackOf hs⟩

/-- **The witness read back.** Reading a witness back off the stack of a witness satisfying the
constraint system gives the witness's opcode tables within their widths, its memory and bytecode
blocks, its public input and the image its data names. -/
theorem witnessOf_stackOf {input : PublicInput} (h : SatisfiedBy prog input w)
    (hs : Sizes.ofWitness w = some s) :
    (∀ (j : Fin 6) (x : Fin (s.rows j)) (i : Fin (opcodeComponent j).width),
      cellOf (opTable (witnessOf prog s (stackOf prog s w)) j) x i = cellOf (opTable w j) x i) ∧
    memBlockRows (witnessOf prog s (stackOf prog s w)) = memBlockRows w ∧
    bytecodeBlockRows (witnessOf prog s (stackOf prog s w)) = bytecodeBlockRows w ∧
    (witnessOf prog s (stackOf prog s w)).publicInput = w.publicInput ∧
    imageOf (witnessOf prog s (stackOf prog s w)).data = imageOf w.data := by
  have hA := agrees_stackOf h hs
  have hκ : s.logMem < 64 := by
    obtain ⟨hp, rfl⟩ := eq_of_ofWitness hs
    exact lt_of_le_of_lt h.caps.le_maxLogMem (by decide)
  have hr : ∀ j, s.rows j ≤ UInt64.size := by
    obtain ⟨hp, rfl⟩ := eq_of_ofWitness hs
    exact fun j ↦ (opTable w j).length_le
  have hB := agrees_witnessOf prog s (stackOf prog s w) hκ hr
  refine ⟨fun j x i ↦ (hB.cells j x i).trans (hA.cells j x i).symm,
    hB.memRows.trans hA.memRows.symm, hB.bytecodeRows.trans hA.bytecodeRows.symm, ?_, ?_⟩
  · obtain ⟨c00, c01, c10, c11⟩ := publicLines_cells prog s _ (publicLinesHold_stackOf h hs)
    show publicInputOf prog s (stackOf prog s w) = _
    rw [h.public_input_eq, publicInputOf, PublicIO.ofInput, c00, c01, c10, c11]
  · obtain ⟨hp, rfl⟩ := eq_of_ofWitness hs
    rw [imageOf_witnessOf prog _ _ h.caps.le_maxLogMem]
    refine image_sigma_eq rfl _ _ fun x ↦ ?_
    exact (congr (congrArg E.ofLimbs (memLimb_stackOf h hp 0 x))
      (memLimb_stackOf h hp 1 x)).trans (ofLimbs_limb _)

end

end LeanVM.Protocol.LeanIsa
