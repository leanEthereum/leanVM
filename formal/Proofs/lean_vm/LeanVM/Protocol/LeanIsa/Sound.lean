/-
  LeanVM.Protocol.LeanIsa.Sound

  The adaptor's soundness direction: a stack satisfying the leanISA instance's relation carries a
  witness satisfying leanISA's constraint system.
-/

module

import LeanVM.Protocol.LeanIsa.Relation
import LeanVM.Arithmetization.Soundness.MemChannel
public import LeanVM.Protocol.LeanIsa.Bus
import LeanVM.Protocol.LeanIsa.Read

/-!
# The adaptor, soundness

`satisfiedBy_witnessOf`: if the announced sizes are admissible and the stack `q` satisfies
`M3Holds` of the leanISA instance on the input, then the witness read off `q` (`witnessOf`)
satisfies `SatisfiedBy` on it. Every conjunct of `SatisfiedBy` comes from one clause of `M3Holds`,
from admissibility, or from how the witness is read:

* the Clean constraints, the three channel pairs' balances and the nonzero read counts from the bus
  and the count clauses, through the witness agreeing with its stack (`agrees_witnessOf`, with
  `LeanIsa/Relation.lean`): balance gives the opcode tables' constraints, whose `assert` expressions
  their constraint pairs carry (`opcode_constraints_of_balanced`, §6 `sec:constraints`), and with
  them, the pairs cancelling, the three channel pairs;
* the public input from the memory channel: the witness with the statement's public input in place
  of the stack's cells balances as the instance does, its verifier's reads the instance's two
  boundary reads, so the memory lookup puts the input's words in cells `g^0` and `g^1` of the image
  (`input_reads_sound`), which are the cells `publicInputOf` reads (`imageOf_witnessOf`);
* the caps from admissibility. The index column, the seed rows and the bytecode rows are no
  conjuncts of `SatisfiedBy` any more: the witness's preallocated blocks match their fixed columns
  by construction (`witnessOf`), and the statement derives the three from them;
* **the `KECCAK` validity** (`keccakTableValid_witnessOf`) from the Keccak clause. A `KECCAK`
  row's input lanes, flag word and partial fills are read off `QKECCAK`'s slots; its output words and
  its input words are derived. An output word is the second segment
  of the middle state `QKECCAK` commits for the row (`column_outCol`), and the Keccak clause says
  every middle state is the first segment of its input state, so an output word is a word of the
  permutation of the input lanes (`column_outCol_of_aux`, `keccakF_eq_segments`). The input words
  are the words of the lanes, flag word and partial fills (`column_inwCol`). The permutation is proved,
  not assumed.

Admissibility is a hypothesis because `Caps` does not follow from `M3Holds`: the compiled
verifier checks the announced sizes before the protocol starts. It also keeps every table within
Clean's `2^64` rows, which `witnessOf` needs to hold the stack's rows (`Sizes.Admissible.logMem_lt`,
`Sizes.Admissible.rows_le_size`).
-/

namespace LeanVM.Protocol.LeanIsa

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization CompPoly CMlPolynomialEval
open Air.Flat (Component EnsembleWitness)

@[expose] public section

/-- A raw `KECCAK` row, its cells read from `0`. -/
private theorem keccakRowAt_eq {prog : LeanIsaProgram} {κ : ℕ}
    (w : EnsembleWitness (leanIsaEnsemble prog κ)) (row : Array K) :
    keccakRowAt w row =
      fromElements (M := KeccakRow) (Vector.mapRange (size KeccakRow) fun i ↦ row[i]?.getD 0) := by
  simp only [keccakRowAt, valueFromOffset, Nat.zero_add]

/-- The flag word of a typed `KECCAK` row is its cell `2`, likewise. -/
private theorem keccakRow_fromElements_fword (v : Vector K (size KeccakRow)) :
    (fromElements (M := KeccakRow) v).fword = v[2]'(by show 2 < 137; omega) := by
  simp only [fromElements, ProvableStruct.structFromElements_eq, components,
    ProvableStruct.componentsFromElements, KeccakRow.fromComponents_cons]
  split
  next x a heq =>
    have h0 := congrArg (fun w : Vector K 1 ↦ w[0]) heq
    simp only [Vector.getElem_cast, Vector.getElem_take, Vector.getElem_drop, Vector.getElem_mk,
      List.getElem_toArray, List.getElem_cons_zero] at h0
    rw [← h0]
    congr 1

/-- The partial fill `part_b` of a typed `KECCAK` row is its cell `3`, likewise. -/
private theorem keccakRow_fromElements_partB (v : Vector K (size KeccakRow)) :
    (fromElements (M := KeccakRow) v).partB = v[3]'(by show 3 < 137; omega) := by
  simp only [fromElements, ProvableStruct.structFromElements_eq, components,
    ProvableStruct.componentsFromElements, KeccakRow.fromComponents_cons]
  split
  next x a heq =>
    have h0 := congrArg (fun w : Vector K 1 ↦ w[0]) heq
    simp only [Vector.getElem_cast, Vector.getElem_take, Vector.getElem_drop, Vector.getElem_mk,
      List.getElem_toArray, List.getElem_cons_zero] at h0
    rw [← h0]
    congr 1

/-- The partial fill `part_a` of a typed `KECCAK` row is its cell `4`, likewise. -/
private theorem keccakRow_fromElements_partA (v : Vector K (size KeccakRow)) :
    (fromElements (M := KeccakRow) v).partA = v[4]'(by show 4 < 137; omega) := by
  simp only [fromElements, ProvableStruct.structFromElements_eq, components,
    ProvableStruct.componentsFromElements, KeccakRow.fromComponents_cons]
  split
  next x a heq =>
    have h0 := congrArg (fun w : Vector K 1 ↦ w[0]) heq
    simp only [Vector.getElem_cast, Vector.getElem_take, Vector.getElem_drop, Vector.getElem_mk,
      List.getElem_toArray, List.getElem_cons_zero] at h0
    rw [← h0]
    congr 1

/-- The input lanes of a typed `KECCAK` row are its cells from `18`, likewise. -/
private theorem keccakRow_fromElements_lin (v : Vector K (size KeccakRow)) (i : Fin 25) :
    (fromElements (M := KeccakRow) v).lin[i] =
      v[18 + i.val]'(by have := i.isLt; show 18 + i.val < 137; omega) := by
  simp only [fromElements, ProvableStruct.structFromElements_eq, components,
    ProvableStruct.componentsFromElements, KeccakRow.fromComponents_cons, Fin.getElem_fin,
    Vector.getElem_cast, Vector.getElem_take, Vector.getElem_drop]
  congr 1
  simp only [size]
  omega

/-- The output words of a typed `KECCAK` row are its cells from `43`, likewise. -/
private theorem keccakRow_fromElements_out (v : Vector K (size KeccakRow)) (i : Fin 36) :
    (fromElements (M := KeccakRow) v).out[i] =
      v[43 + i.val]'(by have := i.isLt; show 43 + i.val < 137; omega) := by
  simp only [fromElements, ProvableStruct.structFromElements_eq, components,
    ProvableStruct.componentsFromElements, KeccakRow.fromComponents_cons, Fin.getElem_fin,
    Vector.getElem_cast, Vector.getElem_take, Vector.getElem_drop]
  congr 1
  simp only [size]
  omega

/-- The input words of a typed `KECCAK` row are its cells from `79`, likewise. -/
private theorem keccakRow_fromElements_inw (v : Vector K (size KeccakRow)) (i : Fin 27) :
    (fromElements (M := KeccakRow) v).inw[i] =
      v[79 + i.val]'(by have := i.isLt; show 79 + i.val < 137; omega) := by
  simp only [fromElements, ProvableStruct.structFromElements_eq, components,
    ProvableStruct.componentsFromElements, KeccakRow.fromComponents_cons, Fin.getElem_fin,
    Vector.getElem_cast, Vector.getElem_take, Vector.getElem_drop]
  congr 1
  simp only [size]
  omega

/-- The `pc` of a raw `KECCAK` row is its cell `0`. -/
theorem keccakRowAt_fword {prog : LeanIsaProgram} {κ : ℕ}
    (w : EnsembleWitness (leanIsaEnsemble prog κ)) (row : Array K) :
    (keccakRowAt w row).fword = row[2]?.getD 0 := by
  rw [keccakRowAt_eq, keccakRow_fromElements_fword, Vector.getElem_mapRange]

/-- The partial fill `part_b` of a raw `KECCAK` row is its cell `3`. -/
theorem keccakRowAt_partB {prog : LeanIsaProgram} {κ : ℕ}
    (w : EnsembleWitness (leanIsaEnsemble prog κ)) (row : Array K) :
    (keccakRowAt w row).partB = row[3]?.getD 0 := by
  rw [keccakRowAt_eq, keccakRow_fromElements_partB, Vector.getElem_mapRange]

/-- The partial fill `part_a` of a raw `KECCAK` row is its cell `4`. -/
theorem keccakRowAt_partA {prog : LeanIsaProgram} {κ : ℕ}
    (w : EnsembleWitness (leanIsaEnsemble prog κ)) (row : Array K) :
    (keccakRowAt w row).partA = row[4]?.getD 0 := by
  rw [keccakRowAt_eq, keccakRow_fromElements_partA, Vector.getElem_mapRange]

/-- The input lanes of a raw `KECCAK` row is its cell `18 + i`. -/
theorem keccakRowAt_lin {prog : LeanIsaProgram} {κ : ℕ}
    (w : EnsembleWitness (leanIsaEnsemble prog κ)) (row : Array K) (i : Fin 25) :
    (keccakRowAt w row).lin[i] = row[18 + i.val]?.getD 0 := by
  rw [keccakRowAt_eq, keccakRow_fromElements_lin, Vector.getElem_mapRange]

/-- The output words of a raw `KECCAK` row is its cell `43 + i`. -/
theorem keccakRowAt_out {prog : LeanIsaProgram} {κ : ℕ}
    (w : EnsembleWitness (leanIsaEnsemble prog κ)) (row : Array K) (i : Fin 36) :
    (keccakRowAt w row).out[i] = row[43 + i.val]?.getD 0 := by
  rw [keccakRowAt_eq, keccakRow_fromElements_out, Vector.getElem_mapRange]

/-- The input words of a raw `KECCAK` row are its cells `79 + i`. -/
theorem keccakRowAt_inw {prog : LeanIsaProgram} {κ : ℕ}
    (w : EnsembleWitness (leanIsaEnsemble prog κ)) (row : Array K) (i : Fin 27) :
    (keccakRowAt w row).inw[i] = row[79 + i.val]?.getD 0 := by
  rw [keccakRowAt_eq, keccakRow_fromElements_inw, Vector.getElem_mapRange]

variable (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s))

/-- The opcode tables of the witness read off a stack are the stack's rows, when they number at
most `2^64`. -/
private theorem opTable_witnessOf (j : Fin 6) (h : s.rows j ≤ UInt64.size) :
    (opTable (witnessOf prog s q) j).table = opcodeRows prog s q j := by
  rw [opTable, witnessOf_table]
  fin_cases j <;> exact opTableOf_table prog s q h

/-- Opcode table `j` of the witness read off a stack has the announced rows, when they number at
most `2^64`. -/
theorem opTable_witnessOf_length (j : Fin 6) (h : s.rows j ≤ UInt64.size) :
    (opTable (witnessOf prog s q) j).table.length = s.rows j := by
  rw [opTable_witnessOf prog s q j h, opcodeRows, List.length_ofFn]

/-- Past `2^64` rows, opcode table `j` of the witness read off a stack is empty. -/
private theorem opTable_witnessOf_nil (j : Fin 6) (h : ¬ s.rows j ≤ UInt64.size) :
    (opTable (witnessOf prog s q) j).table = [] := by
  have h0 : (opTableOf prog s q j).table = [] := by simp [opTableOf, tableOf, h]
  rw [opTable, witnessOf_table]
  fin_cases j <;> exact h0

/-- Cell `i` of row `x` of the stack's `KECCAK` table: the column's cell. -/
private theorem keccakCell (x : Fin (s.rows 5)) (i : ℕ) (hi : i < 137) :
    (Array.ofFn ((leanIsaInstance prog s).row q (opIdx 5) (Fin.castLE (s.rows_le 5) x)))[i]?.getD
      0 = ((leanIsaInstance prog s).column q ⟨opIdx 5, ⟨i, lt_of_lt_of_le hi width_keccak.ge⟩⟩).values.get
        (Fin.castLE (s.rows_le 5) x) := by
  have hw : (137 : ℕ) ≤ (leanIsaInstance prog s).width (opIdx 5) := width_keccak.ge
  rw [getElem?_pos _ _ (by rw [Array.size_ofFn]; omega), Array.getElem_ofFn, Option.getD_some]
  rfl

/-- A word given by its bits is the word of its lane. -/
private theorem ofBits_toNat (a : UInt64) : K.ofBits a.toNat = K.ofLane a := by
  simp [K.ofBits]

/-- The output words of a state, as `K` words. -/
private theorem outWordsOf_getElem (S : KeccakState) (w : Fin 36) : (outWordsOf S)[w] = outputWordK S w := by
  rw [outWordsOf, Fin.getElem_fin, Vector.getElem_ofFn, ofBits_toNat]
  rfl

/-- The input words of a row, as `K` words. -/
private theorem inWordsOf_getElem (S : KeccakState) (F partB partA : K) (v : Fin 27) :
    (inWordsOf S F partB partA)[v] = inputWordK S F partB partA v := by
  rw [inWordsOf, Fin.getElem_fin, Vector.getElem_ofFn, ofBits_toNat]
  rfl

/-- The `KECCAK` rows of the witness read off a stack, when they number at most `2^64`: the
stack's executed rows. -/
private theorem keccakRows_witnessOf_eq (hr : s.rows 5 ≤ UInt64.size) :
    keccakRows (witnessOf prog s q) = opcodeRows prog s q 5 :=
  opTable_witnessOf prog s q 5 hr

/-- A `KECCAK` row read off a stack, field by field: its registers, flag word and partial fills
are the cells of columns `0 … 4` (spare slots `50 … 54` of `QKECCAK`), its input lanes the region's
slots `0 … 24` at the row. -/
private theorem keccakRow_stack (x : Fin (s.rows 5)) :
    let r := keccakRowAt (witnessOf prog s q)
      (Array.ofFn ((leanIsaInstance prog s).row q (opIdx 5) (Fin.castLE (s.rows_le 5) x)))
    let C := (leanIsaInstance prog s).keccakColumn (keccakRegion prog s) q
    let y : Fin (2 ^ s.τ 5) := Fin.castLE (s.rows_le 5) x
    r.lanes = (keccakRegion prog s).state C 0 y ∧
      r.fword = (keccakRegion prog s).word C Verifier.flagSlot y ∧
      r.partB = (keccakRegion prog s).word C Verifier.partBSlot y ∧
      r.partA = (keccakRegion prog s).word C Verifier.partASlot y := by
  intro r C y
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Vector.ext fun l hl ↦ ?_
    simp only [KeccakRow.lanes, KeccakRegion.state, laneState, Vector.getElem_ofFn, Nat.zero_add]
    rw [keccakRowAt_lin, keccakCell prog s q x _ (by omega)]
    exact congrArg K.lane (column_inCol prog s q ⟨l, hl⟩ y)
  · rw [keccakRowAt_fword, keccakCell prog s q x 2 (by norm_num)]
    exact column_spare prog s q ⟨opIdx 5, ⟨2, by rw [width_keccak]; omega⟩⟩ ⟨rfl, by decide⟩ y
  · rw [keccakRowAt_partB, keccakCell prog s q x 3 (by norm_num)]
    exact column_spare prog s q ⟨opIdx 5, ⟨3, by rw [width_keccak]; omega⟩⟩ ⟨rfl, by decide⟩ y
  · rw [keccakRowAt_partA, keccakCell prog s q x 4 (by norm_num)]
    exact column_spare prog s q ⟨opIdx 5, ⟨4, by rw [width_keccak]; omega⟩⟩ ⟨rfl, by decide⟩ y

/-- **The `KECCAK` validity.** On a stack whose Keccak region satisfies the Keccak predicate, the
`KECCAK` table of the witness read off it is valid: a row's output words are the derived columns,
the second segment of the committed middle state, which the predicate makes Keccak-f[1600] of the
input lanes the region holds at the row (`column_outCol_of_aux`, `column_inCol`); its input words
are the derived words of those lanes, its flag word and partial fills (`column_inwCol`). -/
theorem keccakTableValid_witnessOf (h : (leanIsaInstance prog s).aux q) :
    KeccakTableValid (witnessOf prog s q) := by
  intro p hp
  by_cases hr : s.rows 5 ≤ UInt64.size
  swap
  · have : keccakRows (witnessOf prog s q) = [] := opTable_witnessOf_nil prog s q 5 hr
    rw [this] at hp
    exact absurd hp (Nat.not_lt_zero _)
  have hrows := keccakRows_witnessOf_eq prog s q hr
  have hlen : (opcodeRows prog s q 5).length = s.rows 5 := List.length_ofFn
  have hps : p < s.rows 5 := by rw [← hlen, ← hrows]; exact hp
  have hrowAt : ∀ (x : ℕ) (hx : x < (keccakRows (witnessOf prog s q)).length),
      (keccakRows (witnessOf prog s q))[x] =
        Array.ofFn ((leanIsaInstance prog s).row q (opIdx 5)
          (Fin.castLE (s.rows_le 5) ⟨x, by rw [hrows, hlen] at hx; exact hx⟩)) := by
    intro x hx
    simp only [hrows, opcodeRows, List.getElem_ofFn]
  obtain ⟨hL, hF, hB, hA⟩ := keccakRow_stack prog s q ⟨p, hps⟩
  rw [hrowAt p hp]
  refine ⟨fun w ↦ ?_, fun v ↦ ?_⟩
  · rw [keccakRowAt_out, keccakCell prog s q _ _ (by omega), hL]
    exact (column_outCol_of_aux prog s q h w _).trans (outWordsOf_getElem _ w)
  · rw [keccakRowAt_inw, keccakCell prog s q _ _ (by omega), hL, hF, hB, hA]
    exact (column_inwCol prog s q v _).trans (inWordsOf_getElem _ _ _ _ v)

/-! ## The witness agrees with its stack -/

/-- The witness read off a stack agrees with it, when its tables have at most `2^64` rows. -/
theorem agrees_witnessOf (hκ : s.logMem < 64) (hr : ∀ j, s.rows j ≤ UInt64.size) :
    Agrees s q (witnessOf prog s q) where
  length j := by rw [opTable_witnessOf prog s q j (hr j), opcodeRows, List.length_ofFn]
  cells j x i := by
    rw [cellOf, opTable_witnessOf prog s q j (hr j), opcodeRows]
    have hlt : (i : ℕ) < (shape prog s).width (opIdx j) := i.isLt
    simp only [List.getElem?_ofFn, Array.getElem?_ofFn, Option.bind_some, Fin.is_lt, dite_true,
      hlt, Option.getD_some]
    rfl
  memRows := (witnessOf_table prog s q 6).trans (memTableOf_table prog s q hκ)
  bytecodeRows := (witnessOf_table prog s q 7).trans (bytecodeTableOf_table prog s q)

/-! ## The image -/

/-- Two images are equal when their sizes are and their words agree. -/
theorem image_sigma_eq {κ κ' : ℕ} (h : κ = κ') (f : MemoryImage κ) (g : MemoryImage κ')
    (hfg : ∀ i : Fin (2 ^ κ), f i = g (Fin.cast (by rw [h]) i)) :
    (⟨κ, f⟩ : (κ : ℕ) × MemoryImage κ) = ⟨κ', g⟩ := by
  subst h
  congr
  funext i
  exact hfg i

/-- The word of the image at index `x`: the three limb columns' cells. -/
abbrev imageWord (x : Fin (2 ^ s.logMem)) : E :=
  E.ofLimbs (cell prog s q (memCol 0) x) (cell prog s q (memCol 1) x)
    (cell prog s q (memCol 2) x)

/-- Within the memory cap, the image the witness's data names is the memory columns, word by
word, at the announced memory size. -/
theorem imageOf_witnessOf (h : s.logMem ≤ maxLogMem) :
    imageOf (witnessOf prog s q).data = ⟨s.logMem, imageWord prog s q⟩ := by
  unfold imageOf
  rw [memRows_witnessOf prog s q (lt_of_le_of_lt h (by decide))]
  have hsz : (imageRows prog s q).size = 2 ^ s.logMem := Array.size_ofFn
  refine image_sigma_eq (by rw [hsz, Nat.log_pow (by norm_num), Nat.min_eq_left h]) _ _
    fun i ↦ ?_
  have hi : (i : ℕ) < 2 ^ s.logMem := hsz ▸ (i.isLt.trans_le (by
    rw [hsz, Nat.log_pow (by norm_num), Nat.min_eq_left h]))
  simp [imageRows, hi]
  exact ⟨rfl, rfl, rfl⟩

/-! ## The constraints and the caps -/

/-- When its opcode tables satisfy their Clean constraints, every table of the witness read off a
stack does: the memory and bytecode blocks have neither constraints nor lookups. -/
theorem constraints_witnessOf (hc : ∀ j : Fin 6, (opTable (witnessOf prog s q) j).Constraints) :
    (witnessOf prog s q).Constraints := by
  intro t ht
  obtain ⟨⟨j, hj⟩, rfl⟩ := mem_tables_iff.mp ht
  by_cases h6 : j < 6
  · exact hc ⟨j, h6⟩
  · have : j = 6 ∨ j = 7 := by omega
    rcases this with rfl | rfl <;>
    · intro row _
      rw [tableAt_component]
      exact constraintsHold_of_nil _ rfl rfl _

/-- The tables of the witness read off a stack have the announced row counts. -/
private theorem table_length_witnessOf (hκ : s.logMem < 64) (hr : ∀ j, s.rows j ≤ UInt64.size)
    (j : Fin 8) :
    (tableAt (witnessOf prog s q) j).table.length =
      ![s.rows 0, s.rows 1, s.rows 2, s.rows 3, s.rows 4, s.rows 5, 2 ^ s.logMem,
        2 ^ prog.logSize] j := by
  by_cases h6 : (j : ℕ) < 6
  · have := opTable_witnessOf prog s q ⟨j, h6⟩ (hr _)
    rw [opTable] at this
    rw [show j = ⟨(⟨j, h6⟩ : Fin 6), by omega⟩ from rfl, this, opcodeRows, List.length_ofFn]
    obtain ⟨j, hj⟩ := j
    interval_cases j <;> rfl
  · have : (j : ℕ) = 6 ∨ (j : ℕ) = 7 := by omega
    obtain ⟨j, hj⟩ := j
    rcases this with h | h <;> simp only at h <;> subst h
    · rw [witnessOf_table]
      exact (congrArg List.length (memTableOf_table prog s q hκ)).trans
        (memBlockRowsOf_length prog s q)
    · rw [witnessOf_table]
      exact (congrArg List.length (bytecodeTableOf_table prog s q)).trans
        (bytecodeBlockRowsOf_length prog s q)

/-- On admissible sizes, the witness read off a stack is within the caps. -/
theorem caps_witnessOf (hs : s.Admissible prog) : Caps (witnessOf prog s q) := by
  have hκ := hs.logMem_lt
  have hr := hs.rows_le_size
  obtain ⟨hmin, hmax, hrows, -⟩ := hs
  refine ⟨hmin, hmax, fun t ht ↦ ?_⟩
  obtain ⟨j, rfl⟩ := mem_tables_iff.mp ht
  rw [table_length_witnessOf prog s q hκ hr j]
  fin_cases j
  exacts [hrows 0, hrows 1, hrows 2, hrows 3, hrows 4, hrows 5,
    Nat.pow_le_pow_right (by norm_num) hmax,
    Nat.pow_le_pow_right (by norm_num) prog.logSize_le]

/-! ## The adaptor -/

/-- **The adaptor, soundness.** If the announced sizes are admissible and the stack `q`
satisfies the leanISA instance's relation on the input, then the witness read off `q` satisfies
leanISA's constraint system on it. -/
theorem satisfiedBy_witnessOf {input : PublicInput} (hs : s.Admissible prog)
    (h : M3Holds (leanIsaInstance prog s) input q) :
    SatisfiedBy prog input (witnessOf prog s q) := by
  obtain ⟨hbal, hcnt, haux⟩ := h
  have hmax : s.logMem ≤ maxLogMem := hs.2.1
  have hκ := hs.logMem_lt
  -- The witness on the statement's public input, which the balance then reads off the stack.
  let w : EnsembleWitness (leanIsaEnsemble prog s.logMem) :=
    { witnessOf prog s q with publicInput := PublicIO.ofInput input }
  have hA : Agrees s q w := ⟨(agrees_witnessOf prog s q hκ hs.rows_le_size).length,
    (agrees_witnessOf prog s q hκ hs.rows_le_size).cells,
    (agrees_witnessOf prog s q hκ hs.rows_le_size).memRows,
    (agrees_witnessOf prog s q hκ hs.rows_le_size).bytecodeRows⟩
  have hc := opcode_constraints_of_balanced hA rfl hbal
  have hpairs := (balanced_iff_pairs hA rfl hc).mp hbal
  have hcaps := caps_witnessOf prog s q hs
  have hw : SatisfiedBy prog input w :=
    ⟨rfl, constraints_witnessOf prog s q hc, hpairs 0, hpairs 1, hpairs 2,
      (countsNonzero_iff hA).mpr hcnt,
      ⟨hcaps.minLogMem_le_logMem, hcaps.logMem_le_maxLogMem, hcaps.heights⟩,
      keccakTableValid_witnessOf prog s q haux⟩
  have hread := input_reads_sound hw.toB (assumptions_of_keccakValid hw.keccak_valid)
  have himg : imageOf w.data = ⟨s.logMem, imageWord prog s q⟩ := imageOf_witnessOf prog s q hmax
  rw [himg] at hread
  have hcell (x : Fin 2) (hx : x.val < 2 ^ s.logMem) : imageWord prog s q ⟨x.val, hx⟩ =
      E.ofLimbs (inputLimbs w.publicInput x)[0] (inputLimbs w.publicInput x)[1]
        (inputLimbs w.publicInput x)[2] :=
    Option.some.inj ((MemoryImage.read_gpow hκ (imageWord prog s q) ⟨x.val, hx⟩).symm.trans
      (hread x))
  have h0 := hcell 0 (Nat.two_pow_pos _)
  have h1 := hcell 1 (Nat.one_lt_two_pow s.logMem_pos.ne')
  have hpi : publicInputOf prog s q = PublicIO.ofInput input := by
    have e (a b c a' b' c' : K) (h : E.ofLimbs a b c = E.ofLimbs a' b' c') : a = a' ∧ b = b' :=
      ⟨by simpa only [limb0_ofLimbs] using congrArg (·.limb 0) h,
        by simpa only [limb1_ofLimbs] using congrArg (·.limb 1) h⟩
    obtain ⟨c00, c01⟩ := e _ _ _ _ _ _ h0
    obtain ⟨c10, c11⟩ := e _ _ _ _ _ _ h1
    exact congrArg PublicIO.mk (by
      rw [show cell0 prog s q 0 = input.lanes 0 from c00,
        show cell0 prog s q 1 = input.lanes 1 from c01,
        show cell1 prog s q 0 = input.lanes 2 from c10,
        show cell1 prog s q 1 = input.lanes 3 from c11])
  have he : w = witnessOf prog s q := by
    show { witnessOf prog s q with publicInput := PublicIO.ofInput input } = witnessOf prog s q
    rw [← hpi]
    rfl
  exact he ▸ hw

end

end LeanVM.Protocol.LeanIsa
