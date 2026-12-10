/-
  LeanVM.Protocol.Extraction.Halting

  The extractor's step cap loses nothing: a valid execution a stack represents takes at most the
  opcode rows of its witness, at most the layout's `stepCap`, so on a stack satisfying the leanISA
  relation the capped search is the specification's halting run, and gives a valid execution;
  and the cap is at most the stack's size.
-/

module

import LeanVM.Protocol.Extraction.Run
import LeanVM.Protocol.EndToEnd.Sound.Extractor
public import LeanVM.Protocol.Extraction.Defs
public import LeanVM.Protocol.EndToEnd.Front.LayoutInstance
import LeanVM.Protocol.EndToEnd.Execution
public import LeanVM.Protocol.LeanIsa.Sound
public import LeanVM.Protocol.Extraction.Extractor
import LeanVM.Protocol.LeanIsa.Read
import LeanVM.Protocol.Extraction.Fast.AfterRoot
import LeanVM.Arithmetization.Completeness.Messages
import LeanVM.Arithmetization.Sends
import LeanVM.Arithmetization.Soundness.Bus
import Mathlib.Tactic.Basify

/-!
# The step cap

**The cap loses nothing.**

* **`steps_le_rows`**: a witness representing a halting trace has at least as many opcode rows as
  the trace has steps. Each step `(r_k, r_{k+1})` is some row's state pull and push
  (`AssignmentRepresents.regs_embed`), of an opcode table since the two blocks pull no state, a
  row's pull determines `r_k`, and the `r_k` are distinct (`run_injective`), so distinct steps have
  distinct rows.
* **`rows_le_stepCap`**: the opcode tables of the witness read off a stack have the announced
  rows, at most the layout's `stepCap`.
* **`keccakFree_extracted`**: the hinted values of the execution a stack represents are the
  stack's (`keccakFreeOf`): its `KECCAK` rows' `pc`, `fp` and hinted values.
* **`haltingRunC_eq_of_extracted`**: for a stack satisfying the leanISA relation at admissible
  sizes, the capped search on its memory image with its hinted values is `haltingRun`, and
  **`candidateExecution_of_extracted`**: it gives a valid execution.
-/

namespace LeanVM.Protocol.Halting

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Extraction

@[expose] public section

/-! ## 1. The rows argument -/

section Rows

variable {prog : LeanIsaProgram}

/-- The memory block pulls no state. -/
theorem statePull_mem {κ : ℕ} (w : Air.Flat.EnsembleWitness (leanIsaEnsemble prog κ))
    (row : Array K) : rowMessagesOn (tableAt w 6) row StatePull.toRaw = [] := by
  have hc : (tableAt w 6).component = memComponent κ := tableAt_component w 6
  rw [rowMessagesOn_eq_rowSends, hc, rowSends_memComponent, mem_sends_gen _ _ _ _ rfl]
  simp [StatePull, MemPush, MemPull, Channel.toRaw]

/-- The bytecode block pulls no state. -/
theorem statePull_bytecode {κ : ℕ} (w : Air.Flat.EnsembleWitness (leanIsaEnsemble prog κ))
    (row : Array K) : rowMessagesOn (tableAt w 7) row StatePull.toRaw = [] := by
  have hc : (tableAt w 7).component = bytecodeComponent prog := tableAt_component w 7
  rw [rowMessagesOn_eq_rowSends, hc, rowSends_bytecodeComponent, bytecode_sends_gen _ _ _ _ rfl]
  simp [StatePull, BytecodePush, BytecodePull, Channel.toRaw]

open Classical in
/-- **A witness representing a halting trace has at least as many opcode rows as the trace has
steps.** Step `k` is some row's state pull and push (`regs_embed`), of an opcode table since the
two blocks pull no state; the pull of a row determines the state `r_k`, and the states of a
halting run are distinct (`run_injective`), so distinct steps have distinct rows. -/
theorem steps_le_rows {κ : ℕ} {w : Air.Flat.EnsembleWitness (leanIsaEnsemble prog κ)}
    {t : Execution prog}
    (hrep : AssignmentRepresents w t)
    (hv : run prog t.memory t.keccakFreeAt t.stepCount Registers.initial =
      some (Registers.final prog)) :
    t.stepCount ≤ ((w.tables.take 6).map fun tb ↦ tb.table.length).sum := by
  let st : ℕ → Registers K := fun k ↦
    (run prog t.memory t.keccakFreeAt k Registers.initial).getD Registers.initial
  have hst : ∀ k ≤ t.stepCount,
      run prog t.memory t.keccakFreeAt k Registers.initial = some (st k) := fun k hk ↦ by
    rcases hk.lt_or_eq with hk | rfl
    · obtain ⟨r₁, h₁, -⟩ := run_intermediate hv hk
      simp only [st, h₁, Option.getD_some]
    · simp only [st, hv, Option.getD_some]
  have hregs : t.regs = (List.range (t.stepCount + 1)).map st :=
    (List.filterMap_congr fun k hk ↦ hst k (Nat.lt_succ_iff.mp (List.mem_range.mp hk))).trans
      (congrFun List.filterMap_eq_map' _)
  have hlen : t.regs.length = t.stepCount + 1 := by rw [hregs]; simp
  have e : ∀ j (hj : j < t.regs.length), t.regs[j] = st j := fun j hj ↦ by
    rw [List.getElem_of_eq hregs hj]
    simp
  let P := (w.tables.take 6).flatMap fun tb ↦ tb.table.map fun row ↦ (tb, row)
  have hP : P.length = ((w.tables.take 6).map fun tb ↦ tb.table.length).sum := by
    simp [P, List.length_flatMap]
  have hrow : ∀ k : Fin t.stepCount, ∃ p ∈ P,
      rowMessagesOn p.1 p.2 StatePull.toRaw = [#[(st k).pc, (st k).fp]] := fun k ↦ by
    have hk : (k : ℕ) + 1 < t.regs.length := by have := k.isLt; omega
    have h := hrep.regs_embed k hk
    rw [e k (by omega), e (k + 1) hk] at h
    obtain ⟨tb, htb, row, hrow, h₁, -⟩ := h
    have htb6 : tb ∈ w.tables.take 6 := by
      rw [Arithmetization.tables_eq w] at htb
      rcases List.mem_append.mp htb with h | h
      · exact h
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
        rcases h with rfl | rfl
        · rw [statePull_mem] at h₁; exact absurd h₁ (by simp)
        · rw [statePull_bytecode] at h₁; exact absurd h₁ (by simp)
    exact ⟨(tb, row), List.mem_flatMap.mpr ⟨tb, htb6, List.mem_map_of_mem hrow⟩, h₁⟩
  choose c hcP hcPull using hrow
  have hcinj : Function.Injective c := fun a b hab ↦ by
    have h := hcPull a
    rw [hab, hcPull b] at h
    simp only [List.cons.injEq, and_true] at h
    have h' := congrArg Array.toList h
    simp only [List.cons.injEq, and_true] at h'
    have hab' : st a = st b := regs_ext h'.1.symm h'.2.symm
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact run_injective hv hlt (by omega) (hst a (by omega)) (hab' ▸ hst b (by omega))
    · exact run_injective hv hlt (by omega) (hst b (by omega)) (hab' ▸ hst a (by omega))
  calc t.stepCount = (Finset.univ : Finset (Fin t.stepCount)).card := by simp
    _ ≤ P.toFinset.card :=
      Finset.card_le_card_of_injOn c (fun k _ ↦ List.mem_toFinset.mpr (hcP k)) hcinj.injOn
    _ ≤ P.length := List.toFinset_card_le P
    _ = _ := hP

/-- The first six tables of a witness are its opcode tables. -/
theorem take_six {κ : ℕ} (w : Air.Flat.EnsembleWitness (leanIsaEnsemble prog κ)) :
    w.tables.take 6 = List.ofFn (opTable w) := by
  have hlen : w.tables.length = 8 := w.same_length.symm
  refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ ↦ ?_
  simp only [List.getElem_take, List.getElem_ofFn, tableAt]

/-- The step cap of the layout of the sizes `s`. -/
theorem stepCap_verifierLayout (s : Sizes) :
    stepCap (verifierLayout prog s) = (∑ j, 2 ^ s.τ j) + 2 ^ s.logMem + 2 ^ prog.logSize := by
  show ((tableLogs s).map (2 ^ ·)).sum + 2 ^ s.logMem + 2 ^ prog.logSize = _
  rw [tableLogs, List.map_ofFn, List.sum_ofFn]
  rfl

/-- **The opcode rows of the witness read off a stack are at most the layout's step cap**, when
they fit Clean's `2^64` rows (`Sizes.Admissible.rows_le_size`). -/
theorem rows_le_stepCap (s : Sizes) (q : Column (leanIsaμ prog s))
    (hr : ∀ j, s.rows j ≤ UInt64.size) :
    (((witnessOf prog s q).tables.take 6).map fun tb ↦ tb.table.length).sum ≤
      stepCap (verifierLayout prog s) := by
  rw [take_six, List.map_ofFn, List.sum_ofFn, stepCap_verifierLayout]
  have h : ∀ j : Fin 6, (opTable (witnessOf prog s q) j).table.length ≤ 2 ^ s.τ j := fun j ↦
    (LeanIsa.opTable_witnessOf_length prog s q j (hr j)).trans_le (s.rows_le j)
  exact Nat.le_add_right_of_le (Nat.le_add_right_of_le
    (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ h j))

end Rows

/-! ## 2. The hinted values of a stack -/

section Keccak

variable {prog : LeanIsaProgram}

/-- The `KECCAK` table's announced rows in the verifier's layout are the sizes'. -/
theorem keccakRowCount_verifierLayout (s : Sizes) :
    keccakRowCount (verifierLayout prog s) = s.rows 5 := by
  rw [Fast.keccakRowCount_busBlocks (tableLogs s) (tableRows s) (by simp [tableLogs])
    (by simp [tableRows]) _ rfl]
  simp [tableRows, Verifier.opKeccak]

/-- Cell `x` of the `KECCAK` table's column `i < 14`, read off a stack, is the stack's cell `x`
past the column's placement (a spare slot of `QKECCAK`). -/
theorem keccakSpare_cell (s : Sizes) (q : Column (leanIsaμ prog s)) (i : ℕ) (hi : i < 14)
    (x : Fin (2 ^ s.τ 5)) :
    ((leanIsaInstance prog s).column q
        ⟨opIdx 5, ⟨i, lt_of_lt_of_le (by omega) width_keccak.ge⟩⟩).values.get x =
      (q.values : Vector K (2 ^ _)).getD
        (((verifierLayout prog s).placement (Verifier.globalColumnBases.getD Verifier.opKeccak 0 + i)).index + x)
        0 := by
  let c : Col := ⟨opIdx 5, ⟨i, lt_of_lt_of_le (by omega) width_keccak.ge⟩⟩
  have hc : IsSpare c := ⟨rfl, hi⟩
  have hr : refCol c = Verifier.globalColumnBases.getD Verifier.opKeccak 0 + i := by
    rw [(refCol_lanes c).2.2.2 hc.isVirtual, show Verifier.globalColumnBases.getD Verifier.opKeccak 0 = 66 by
      decide +kernel]
  rw [← hr, placement_slot prog s c ⟨hc.isVirtual, hc.not_isDerived⟩]
  refine ((column_spare prog s q c hc x).trans
    (word_keccakColumn prog s q (qSlot c) (qSlot c).isLt x)).trans ?_
  exact Front.getD_of_eq _ (by simp only; ring) _

/-- `keccakSpare_cell` at a row of the table. -/
theorem keccakSpare_row (s : Sizes) (q : Column (leanIsaμ prog s)) (i : ℕ) (hi : i < 14)
    (x : Fin (s.rows 5)) :
    ((leanIsaInstance prog s).column q
        ⟨opIdx 5, ⟨i, lt_of_lt_of_le (by omega) width_keccak.ge⟩⟩).values.get
          (Fin.castLE (s.rows_le 5) x) =
      (q.values : Vector K (2 ^ _)).getD (((verifierLayout prog s).placement
        (Verifier.globalColumnBases.getD Verifier.opKeccak 0 + i)).index + x) 0 :=
  keccakSpare_cell s q i hi (Fin.castLE (s.rows_le 5) x)

/-- `keccakLane_cell` at a row of the table. -/
theorem keccakLane_row (s : Sizes) (q : Column (leanIsaμ prog s)) (l : Fin 25)
    (x : Fin (s.rows 5)) :
    ((leanIsaInstance prog s).column q (inCol l)).values.get (Fin.castLE (s.rows_le 5) x) =
      (q.values : Vector K (2 ^ _)).getD (((verifierLayout prog s).placement
        (Verifier.globalColumnBases.getD Verifier.opKeccak 0 + Verifier.keccakIn + l)).index + x) 0 :=
  keccakLane_cell prog s q l (Fin.castLE (s.rows_le 5) x)

/-- Lane `l < 25` of a state of lanes. -/
theorem lane_laneState (L : Fin 25 → K) {l : ℕ} (hl : l < 25) :
    Keccak.lane (laneState L) l = (L ⟨l, hl⟩).lane := by
  simp [Keccak.lane, laneState, Array.getD_eq_getD_getElem?, hl]

/-- **The hinted values of an extracted execution are the stack's** (`keccakFreeOf`): the
trace's, read off the stack's `KECCAK` columns (`execution_of_extracted`), are the registers and
hinted values of the stack's `pc`, `fp`, flag word and input lanes at their placements. -/
theorem keccakFree_extracted {s : Sizes} {q : Column (leanIsaμ prog s)} {t : Execution prog}
    (hk : t.keccakFree = List.ofFn fun x : Fin (s.rows 5) ↦
        let col (i : ℕ) (hi : i < 14) : K := ((leanIsaInstance prog s).column q
          ⟨opIdx 5, ⟨i, lt_of_lt_of_le (by omega) width_keccak.ge⟩⟩).values.get
            (Fin.castLE (s.rows_le 5) x)
        ((⟨col 0 (by norm_num), col 1 (by norm_num)⟩ : Registers K),
          Extraction.hintedValueOf (col 2 (by norm_num)).lane (Keccak.lane (laneState fun l ↦
            ((leanIsaInstance prog s).column q (inCol l)).values.get
              (Fin.castLE (s.rows_le 5) x))))) :
    t.keccakFree = keccakFreeOf (verifierLayout prog s) (q.values : Vector K (2 ^ _)) := by
  rw [hk]
  unfold keccakFreeOf
  rw [keccakRowCount_verifierLayout]
  refine List.ext_getElem (by simp) fun x h₁ _ ↦ ?_
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, keccakStackRow]
  rw [keccakSpare_row s q 0 (by norm_num), keccakSpare_row s q 1 (by norm_num),
    keccakSpare_row s q 2 (by norm_num)]
  simp only [Nat.add_zero, show Verifier.keccakFlagColumn = 2 by decide +kernel]
  refine congrArg _ (hintedValueOf_congr _ fun l hl ↦ ?_)
  have hl' : l < 25 := by omega
  rw [lane_laneState _ hl', keccakLane_row s q ⟨l, hl'⟩]

end Keccak

/-! ## 3. On the extracted stack -/

section Extracted

variable {prog : LeanIsaProgram} {input : PublicInput}

/-- A witness representing a halting trace has the trace's halting run on the image it names,
with the trace's hinted values. -/
theorem haltingRun_of_represents {κ : ℕ} {w : Air.Flat.EnsembleWitness (leanIsaEnsemble prog κ)}
    {t : Execution prog} (hrep : AssignmentRepresents w t)
    (hv : run prog t.memory t.keccakFreeAt t.stepCount Registers.initial =
      some (Registers.final prog)) :
    ∃ t', haltingRun prog (imageOf w.data).2 t.keccakFree = some t' ∧
      t'.stepCount = t.stepCount := by
  obtain ⟨κ, image, steps, trows⟩ := t
  obtain ⟨hκ, himage, -⟩ := hrep
  generalize imageOf w.data = p at hκ himage ⊢
  obtain ⟨κ', image'⟩ := p
  dsimp only at hκ himage hv ⊢
  subst hκ
  obtain rfl : image' = image := funext fun i ↦ himage i i.isLt
  exact ⟨_, haltingRun_eq_some_iff.mpr ⟨steps, rfl, hv⟩, rfl⟩

/-- **On a stack satisfying the leanISA relation at admissible sizes, the capped search on its
memory image with its hinted values is `haltingRun`**: the valid execution the stack represents,
whose hinted values are the stack's, takes at most the witness's opcode rows, at most the layout's
cap, and every halting run of the image with these values takes as many steps. -/
theorem haltingRunC_eq_of_extracted {s : Sizes} {q : Column (leanIsaμ prog s)}
    (hs : s.Admissible prog) (h : M3Holds (leanIsaInstance prog s) input q) :
    haltingRunC prog (memoryImage (verifierLayout prog s) (q.values : Vector K (2 ^ _)))
        (stepCap (verifierLayout prog s))
        (keccakFreeOf (verifierLayout prog s) (q.values : Vector K (2 ^ _))) =
      haltingRun prog (memoryImage (verifierLayout prog s) (q.values : Vector K (2 ^ _)))
        (keccakFreeOf (verifierLayout prog s) (q.values : Vector K (2 ^ _))) := by
  obtain ⟨t, hrep, hv, hk⟩ := execution_of_extracted hs h
  have hsteps : t.stepCount ≤ stepCap (verifierLayout prog s) :=
    (steps_le_rows hrep hv.2.1).trans (rows_le_stepCap s q hs.rows_le_size)
  obtain ⟨t', ht', hst'⟩ := haltingRun_of_represents hrep hv.2.1
  rw [Sound.haltingRun_imageOf s hs.2.1 q, keccakFree_extracted hk] at ht'
  have hκ : (verifierLayout prog s).logMemory < 64 := by
    have : (verifierLayout prog s).logMemory = s.logMem := rfl
    have h2 := hs.2.1
    unfold maxLogMem at h2
    omega
  refine haltingRunC_eq_haltingRun hκ fun n hn ↦ ?_
  have := haltingRun_steps ht' hn
  omega

/-- **A stack satisfying the leanISA relation at admissible sizes has a valid execution**, the one
`candidateExecution` returns. -/
theorem candidateExecution_of_extracted {s : Sizes} {q : Column (leanIsaμ prog s)}
    (hs : s.Admissible prog) (h : M3Holds (leanIsaInstance prog s) input q) :
    ∃ t, candidateExecution prog input (verifierLayout prog s) (q.values : Vector K (2 ^ _)) =
        some t ∧ ValidExecution prog input t := by
  obtain ⟨t, hrep, hv, hk⟩ := execution_of_extracted hs h
  obtain ⟨t', ht', hv'⟩ := Sound.haltingRun_valid hrep hv
  rw [Sound.haltingRun_imageOf s hs.2.1 q] at ht'
  refine ⟨t', ?_, hv'⟩
  rw [candidateExecution_eq, haltingRunC_eq_of_extracted hs h, ← keccakFree_extracted hk,
    ht']
  exact Option.filter_eq_some_iff.mpr ⟨rfl, (boundaryOK_iff input t').mpr hv'.1⟩

end Extracted

end
end LeanVM.Protocol.Halting
