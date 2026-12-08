/-
  LeanVM.Protocol.LeanIsa.Sound

  The adaptor's soundness direction: a stack satisfying the leanISA instance's relation carries a
  witness satisfying leanISA's constraint system.
-/

module

import LeanVM.Protocol.LeanIsa.Relation
public import LeanVM.Arithmetization.Soundness.Bus
public import LeanVM.Protocol.LeanIsa.Bus
import LeanVM.Protocol.LeanIsa.Read

/-!
# The adaptor, soundness

`satisfiedBy_witnessOf`: if the announced sizes are admissible and the stack `q` satisfies
`M3Holds` of the leanISA instance on the input, then the witness read off `q` (`witnessOf`)
satisfies `SatisfiedBy` on it. Every conjunct of `SatisfiedBy` comes from one clause of `M3Holds`,
from admissibility, or from how the witness is read:

* the Clean constraints, the three channel pairs' balances and the nonzero read counts from the
  constraints, the bus and the count clauses, through the witness agreeing with its stack
  (`agrees_witnessOf`, with the equivalences of `LeanIsa/Relation.lean`);
* the public input and the two public words from the three public lines, which fix the first two
  cells of the memory columns (`publicLines_cells`), and the image the data names, which is the
  memory columns at the announced size (`imageOf_witnessOf`);
* the caps from admissibility. The index column, the seed rows and the bytecode rows are no
  conjuncts of `SatisfiedBy` any more: the witness's preallocated blocks match their fixed columns
  by construction (`witnessOf`), and the statement derives the three from them;
* **the `KECCAK` validity** (`keccakRowsValid_witnessOf`). leanISA's `KeccakRowsValid` asks
  every `KECCAK` row's output words to be those of Keccak-f[1600] of its input lanes. The instance
  commits neither: an input lane is read off `QKECCAK` at its slot, and an output word is derived,
  the word of Keccak-f[1600] of the input state `QKECCAK` commits for the row (`column_outCol`).
  The permutation is proved, not assumed.

`satisfiedByB_witnessOf` gives every conjunct but the `KECCAK` validity; `satisfiedBy_witnessOf`
adds it.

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
private theorem keccakRowAt_eq {prog : LeanIsaProgram} {κ : ℕ} (w : EnsembleWitness (leanIsaEnsemble prog κ))
    (row : Array K) :
    keccakRowAt w row = fromElements (M := KeccakRow) (Vector.mapRange (size KeccakRow) fun i ↦ row[i]?.getD 0) := by
  simp only [keccakRowAt, valueFromOffset, Nat.zero_add]

/-- The input lanes of a typed `KECCAK` row are its cells from `25`: rewritten on an abstract vector, so that the
kernel never computes the row's cells. -/
private theorem keccakRow_fromElements_lin (v : Vector K (size KeccakRow)) (l : Fin 25) :
    (fromElements (M := KeccakRow) v).lin[l] = v[25 + l.val]'(by have := l.isLt; show 25 + l.val < 156; omega) := by
  simp only [fromElements, ProvableStruct.structFromElements_eq, components, ProvableStruct.componentsFromElements,
    KeccakRow.fromComponents_cons, Fin.getElem_fin, Vector.getElem_cast, Vector.getElem_take, Vector.getElem_drop]
  congr 1
  simp only [size]
  omega

/-- The output lanes of a typed `KECCAK` row are its cells from `50`, likewise. -/
private theorem keccakRow_fromElements_lout (v : Vector K (size KeccakRow)) (l : Fin 25) :
    (fromElements (M := KeccakRow) v).lout[l] = v[50 + l.val]'(by have := l.isLt; show 50 + l.val < 156; omega) := by
  simp only [fromElements, ProvableStruct.structFromElements_eq, components, ProvableStruct.componentsFromElements,
    KeccakRow.fromComponents_cons, Fin.getElem_fin, Vector.getElem_cast, Vector.getElem_take, Vector.getElem_drop]
  congr 1
  simp only [size]
  omega

/-- The output pieces of a typed `KECCAK` row are its cells from `75`, likewise. -/
private theorem keccakRow_fromElements_pieces (v : Vector K (size KeccakRow)) (p : Fin 54) :
    (fromElements (M := KeccakRow) v).pieces[p] = v[75 + p.val]'(by have := p.isLt; show 75 + p.val < 156; omega) := by
  simp only [fromElements, ProvableStruct.structFromElements_eq, components, ProvableStruct.componentsFromElements,
    KeccakRow.fromComponents_cons, Fin.getElem_fin, Vector.getElem_cast, Vector.getElem_take, Vector.getElem_drop]
  congr 1
  simp only [size]
  omega

/-- Input lane `l` of a raw `KECCAK` row is its cell `25 + l`. -/
theorem keccakRowAt_lin {prog : LeanIsaProgram} {κ : ℕ} (w : EnsembleWitness (leanIsaEnsemble prog κ))
    (row : Array K)
    (l : Fin 25) : (keccakRowAt w row).lin[l] = row[25 + l.val]?.getD 0 := by
  rw [keccakRowAt_eq, keccakRow_fromElements_lin, Vector.getElem_mapRange]

/-- Output lane `l` of a raw `KECCAK` row is its cell `50 + l`. -/
theorem keccakRowAt_lout {prog : LeanIsaProgram} {κ : ℕ} (w : EnsembleWitness (leanIsaEnsemble prog κ))
    (row : Array K)
    (l : Fin 25) : (keccakRowAt w row).lout[l] = row[50 + l.val]?.getD 0 := by
  rw [keccakRowAt_eq, keccakRow_fromElements_lout, Vector.getElem_mapRange]

/-- Output piece `p` of a raw `KECCAK` row is its cell `75 + p`. -/
theorem keccakRowAt_pieces {prog : LeanIsaProgram} {κ : ℕ}
    (w : EnsembleWitness (leanIsaEnsemble prog κ)) (row : Array K) (p : Fin 54) :
    (keccakRowAt w row).pieces[p] = row[75 + p.val]?.getD 0 := by
  rw [keccakRowAt_eq, keccakRow_fromElements_pieces, Vector.getElem_mapRange]

variable (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s))

/-- The opcode tables of the witness read off a stack are the stack's rows, when they number at
most `2^64`. -/
private theorem opTable_witnessOf (j : Fin 6) (h : s.rows j ≤ UInt64.size) :
    (opTable (witnessOf prog s q) j).table = opcodeRows prog s q j := by
  rw [opTable, witnessOf_table]
  fin_cases j <;> exact opTableOf_table prog s q h

/-- Past `2^64` rows, opcode table `j` of the witness read off a stack is empty. -/
private theorem opTable_witnessOf_nil (j : Fin 6) (h : ¬ s.rows j ≤ UInt64.size) :
    (opTable (witnessOf prog s q) j).table = [] := by
  have h0 : (opTableOf prog s q j).table = [] := by simp [opTableOf, tableOf, h]
  rw [opTable, witnessOf_table]
  fin_cases j <;> exact h0

/-- **The `KECCAK` validity.** On any stack, every `KECCAK` row of the witness read off it
permutes: its output words are the derived columns, the words of Keccak-f[1600] of the input lanes
the region holds at the row (`column_outCol`, `column_inCol`). -/
theorem keccakRowsValid_witnessOf : KeccakRowsValid (witnessOf prog s q) := by
  intro row hrow
  by_cases hr : s.rows 5 ≤ UInt64.size
  swap
  · rw [keccakRows, show tableAt (witnessOf prog s q) 5 = opTable (witnessOf prog s q) 5 from rfl,
      opTable_witnessOf_nil prog s q 5 hr] at hrow
    simp at hrow
  rw [keccakRows, show tableAt (witnessOf prog s q) 5 = opTable (witnessOf prog s q) 5 from rfl,
    opTable_witnessOf prog s q 5 hr, opcodeRows, List.mem_ofFn] at hrow
  obtain ⟨x, rfl⟩ := hrow
  have hw : (156 : ℕ) ≤ (leanIsaInstance prog s).width (opIdx 5) := width_keccak.ge
  have hin : (fun l' : Fin 25 ↦ (keccakRowAt (witnessOf prog s q) (Array.ofFn
      ((leanIsaInstance prog s).row q (opIdx 5) (Fin.castLE (s.rows_le 5) x)))).lin[l']) =
      fun l' ↦ ((leanIsaInstance prog s).column q (inCol l')).values.get
        (Fin.castLE (s.rows_le 5) x) := by
    funext l'
    rw [keccakRowAt_lin, getElem?_pos _ _ (by rw [Array.size_ofFn]; omega), Array.getElem_ofFn,
      Option.getD_some]
    rfl
  have hstate : laneState (fun l' : Fin 25 ↦ (keccakRowAt (witnessOf prog s q) (Array.ofFn
      ((leanIsaInstance prog s).row q (opIdx 5) (Fin.castLE (s.rows_le 5) x)))).lin[l']) =
      (keccakRegion prog s).state ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s) q)
        0 (Fin.castLE (s.rows_le 5) x) := by
    rw [hin]
    simp only [KeccakRegion.state, Nat.zero_add]
    exact congrArg laneState (funext fun l' ↦ column_inCol prog s q l' _)
  unfold KeccakRelation KeccakRow.outLanes KeccakRow.pieceWords KeccakRow.inLanes
  rw [hstate]
  refine ⟨funext fun l ↦ ?_, funext fun p ↦ ?_⟩
  · rw [keccakRowAt_lout, getElem?_pos _ _ (by rw [Array.size_ofFn]; omega), Array.getElem_ofFn,
      Option.getD_some]
    refine (column_outCol prog s q ⟨l, by omega⟩ (Fin.castLE (s.rows_le 5) x)).trans ?_
    exact outWord_lane _ l
  · rw [keccakRowAt_pieces, getElem?_pos _ _ (by rw [Array.size_ofFn]; omega), Array.getElem_ofFn,
      Option.getD_some]
    refine Eq.trans ?_ ((column_outCol prog s q ⟨25 + p, by omega⟩ (Fin.castLE (s.rows_le 5) x)).trans
      rfl)
    exact congrArg (fun i ↦ ((leanIsaInstance prog s).column q ⟨opIdx 5, i⟩).values.get
      (Fin.castLE (s.rows_le 5) x)) (Fin.ext (by simp; omega))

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

/-! ## The image and the public input -/

/-- Two images are equal when their sizes are and their words agree. -/
theorem image_sigma_eq {κ κ' : ℕ} (h : κ = κ') (f : MemoryImage κ) (g : MemoryImage κ')
    (hfg : ∀ i : Fin (2 ^ κ), f i = g (Fin.cast (by rw [h]) i)) :
    (⟨κ, f⟩ : (κ : ℕ) × MemoryImage κ) = ⟨κ', g⟩ := by
  subst h
  congr
  funext i
  exact hfg i

/-- The word of the image at index `x`: the two limb columns' cells. -/
abbrev imageWord (x : Fin (2 ^ s.logMem)) : E :=
  E.ofLimbs (cell prog s q (memCol 0) x) (cell prog s q (memCol 1) x)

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
  exact ⟨rfl, rfl⟩

/-- The two public lines fix the first two cells of the two limb columns. -/
theorem publicLines_cells {input : PublicInput}
    (hp : (leanIsaInstance prog s).PublicLinesHold input q) :
    cell0 prog s q 0 = input.lanes 0 ∧ cell1 prog s q 0 = input.lanes 2 ∧
      cell0 prog s q 1 = input.lanes 1 ∧ cell1 prog s q 1 = input.lanes 3 := by
  have h0 := hp _ (List.mem_cons_self (l := [_]))
  have h1 := hp _ (List.mem_cons_of_mem _ (List.mem_cons_self (l := [])))
  exact ⟨h0.1, h0.2, h1.1, h1.2⟩

/-! ## The constraints and the caps -/

/-- A component with neither constraints nor lookups holds on every row. -/
private theorem constraintsHold_of_nil (c : Component K) (h₁ : c.rowOperations.constraints = [])
    (h₂ : c.rowOperations.lookups = []) (env : Environment K) :
    c.operations.ConstraintsHold env := by
  rw [Air.Flat.Component.constraintsHold_iff, Operations.ConstraintsHold, h₁, h₂]
  simp

/-- On a stack whose constraint polynomials vanish, every table of the witness read off it
satisfies its Clean constraints. -/
theorem constraints_witnessOf (hκ : s.logMem < 64) (hr : ∀ j, s.rows j ≤ UInt64.size)
    (hcv : (leanIsaInstance prog s).ConstraintsVanish q) :
    (witnessOf prog s q).Constraints := by
  intro t ht
  obtain ⟨⟨j, hj⟩, rfl⟩ := mem_tables_iff.mp ht
  by_cases h6 : j < 6
  · exact (opcode_constraints_iff (agrees_witnessOf prog s q hκ hr) ⟨j, h6⟩).mpr
      fun x C hC ↦ hcv (opIdx ⟨j, h6⟩) C hC _
  · have : j = 6 ∨ j = 7 := by omega
    rcases this with rfl | rfl
    · intro row _
      rw [tableAt_component]
      exact constraintsHold_of_nil _ rfl rfl _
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

/-- **The adaptor, soundness, without the `KECCAK` validity.** If the announced sizes are admissible
and the stack `q` satisfies the leanISA instance's constraints, bus, counts and public lines on
the input, then the witness read off `q` satisfies leanISA's constraint system on it but for the
`KECCAK` validity (`SatisfiedByB`). -/
theorem satisfiedByB_witnessOf {input : PublicInput} (hs : s.Admissible prog)
    (hcv : (leanIsaInstance prog s).ConstraintsVanish q)
    (hbal : (leanIsaInstance prog s).Balanced q)
    (hcnt : (leanIsaInstance prog s).CountsNonzero q)
    (hpl : (leanIsaInstance prog s).PublicLinesHold input q) :
    SatisfiedByB prog input (witnessOf prog s q) := by
  have hmax : s.logMem ≤ maxLogMem := hs.2.1
  have hκ := hs.logMem_lt
  have hr := hs.rows_le_size
  have hA := agrees_witnessOf prog s q hκ hr
  have hpairs := (balanced_iff_pairs hA).mp hbal
  have himg := imageOf_witnessOf prog s q hmax
  obtain ⟨c00, c01, c10, c11⟩ := publicLines_cells prog s q hpl
  refine ⟨?_, constraints_witnessOf prog s q hκ hr hcv, hpairs 0, hpairs 1, hpairs 2,
    (countsNonzero_iff hA).mpr hcnt, caps_witnessOf prog s q hs, ?_, ?_⟩
  · show publicInputOf prog s q = PublicIO.ofInput input
    rw [publicInputOf, PublicIO.ofInput, c00, c01, c10, c11]
  · rw [himg]
    have := MemoryImage.read_gpow hκ (imageWord prog s q) ⟨0, Nat.two_pow_pos _⟩
    refine this.trans ?_
    show some (E.ofLimbs (cell0 prog s q 0) (cell0 prog s q 1)) = _
    rw [c00, c10]
    rfl
  · rw [himg]
    have := MemoryImage.read_gpow hκ (imageWord prog s q)
      ⟨1, Nat.one_lt_two_pow s.logMem_pos.ne'⟩
    refine this.trans ?_
    show some (E.ofLimbs (cell1 prog s q 0) (cell1 prog s q 1)) = _
    rw [c01, c11]
    rfl

/-- **The adaptor, soundness.** If the announced sizes are admissible and the stack `q`
satisfies the leanISA instance's relation on the input, then the witness read off `q` satisfies
leanISA's constraint system on it. -/
theorem satisfiedBy_witnessOf {input : PublicInput} (hs : s.Admissible prog)
    (h : M3Holds (leanIsaInstance prog s) input q) :
    SatisfiedBy prog input (witnessOf prog s q) :=
  (satisfiedByB_witnessOf prog s q hs h.1 h.2.1 h.2.2.1 h.2.2.2.1).toSatisfiedBy
    (keccakRowsValid_witnessOf prog s q)

end

end LeanVM.Protocol.LeanIsa
