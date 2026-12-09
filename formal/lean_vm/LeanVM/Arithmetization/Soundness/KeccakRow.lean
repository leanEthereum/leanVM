/-
  LeanVM.Arithmetization.Soundness.KeccakRow

  A bound `KECCAK` row holds: at its position, after the state whose words its previous words are,
  the step at its counter forms its input lanes and writes and reads what `keccakRow?` checks.
-/

module

public import LeanVM.Arithmetization.Tables.Keccak
import LeanVM.Semantics.Lemmas
import LeanVM.Parameters.Field
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD

@[expose] public section

/-!
# A bound `KECCAK` row holds

`keccakRow?_of_row`: a row bound to the image under the flags `f` (`KeccakBindings`), whose words
are its lanes' (`KeccakRowValid`), whose previous words are the state `S`'s and whose index is
`g^p`, holds at position `p` after `S` (`keccakRow?`), with the hinted value its lanes carry
(`keccakHint`), and leaves Keccak-f[1600] of its lanes. The cells are `keccakInput_rowCells`'s; a
stream write's cells put the output's value at its byte (`streamWindow_streamLimbs`).
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

/-- A row's cells depend on the previous and input words below `29` and `39` only. -/
private theorem rowCells_congr (f : KeccakFlagBits) (L : KeccakState) {P P' W W' : ℕ → K} (fill0 imm : K)
    (hP : ∀ j < 29, P j = P' j) (hW : ∀ v < 39, W v = W' v) (c : Fin 9) :
    rowCells f L P W fill0 imm c = rowCells f L P' W' fill0 imm c := by
  have e : ∀ l : Option ℕ, (∀ x, l = some x → x < 17) →
      rowLimb f L P fill0 l = rowLimb f L P' fill0 l := by
    rintro (_ | x) hx
    · rfl
    · simp [rowLimb, hP x (by have := hx x rfl; omega)]
  have hl : ∀ x, (cellLanes f.odd c).1 = some x → x < 17 := by
    fin_cases c <;> cases f.odd <;> simp [cellLanes]
  have hh : ∀ x, (cellLanes f.odd c).2 = some x → x < 17 := by
    fin_cases c <;> cases f.odd <;> simp [cellLanes]
  unfold rowCells
  rw [e _ hl, e _ hh]
  fin_cases c <;> simp [cellExtra, hP _ (by decide : (0 : ℕ) < 29), hP _ (by decide : (1 : ℕ) < 29),
    hP 25 (by decide), hP 26 (by decide), hP 27 (by decide), hP 28 (by decide),
    hW _ (by decide : iwLo16In2 < 39), hW _ (by decide : iwUswIn3 < 39),
    hW _ (by decide : iwVswIn4 < 39), hW _ (by decide : iwLo16In7 < 39),
    hW _ (by decide : iwLo32In9 < 39), hW _ (by decide : iwMidIn7 < 39)]

/-- The input words of `fill1`'s low bytes. -/
theorem inputWordK_fills (L : KeccakState) (F fill1 : K) :
    inputWordK L F fill1 35 = K.ofLane (fill1.lane &&& 65535) ∧
      inputWordK L F fill1 36 = K.ofLane (fill1.lane &&& 4294967295) ∧
      inputWordK L F fill1 37 = K.ofLane (fill1.lane &&& 281474976710655) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [inputWordK_eq L F fill1 (by decide)]
    congr 1
    simp [inputWordWindows, iwFillLo, iwLo16In2, iwLo16In7, iwLo32In9, iwUswIn3, iwVswIn4, iwMidIn7,
      keccakFlagCount, flagSlot, fillSlot, wordOf]

/-- **A stream write's cells hold the output's value at its byte**: the limbs the table writes
(`streamLimbs`), of the output's words and the fill limbs, put the output's `18` bytes at bytes
`2c` to `2c + 17` of the two cells (`streamWindow`). -/
theorem streamWindow_streamLimbs (S L : KeccakState) (F fill0 fill1 : K) (c : Fin 8) :
    streamWindow c
      (E.ofLimbs (streamLimbs (outputWordK S) (inputWordK L F fill1) fill0 fill1 c)[0]
        (streamLimbs (outputWordK S) (inputWordK L F fill1) fill0 fill1 c)[1])
      (E.ofLimbs (streamLimbs (outputWordK S) (inputWordK L F fill1) fill0 fill1 c)[2]
        (streamLimbs (outputWordK S) (inputWordK L F fill1) fill0 fill1 c)[3]) =
      outputValue S := by
  obtain ⟨f0, f1, f2⟩ := inputWordK_fills L F fill1
  have o0 := outputWordK_lane S (w := 0) (by decide)
  have o1 := outputWordK_lane S (w := 1) (by decide)
  have o25 := outputWordK_piece S
  have o26 : outputWordK S 26 = K.ofLane (valueWindow (outputValue S) (-6)) := by
    rw [show (26 : ℕ) = windowWord (-6) by decide]; exact outputWordK_window S (by decide)
  have o27 : outputWordK S 27 = K.ofLane (valueWindow (outputValue S) (-4)) := by
    rw [show (27 : ℕ) = windowWord (-4) by decide]; exact outputWordK_window S (by decide)
  have o28 : outputWordK S 28 = K.ofLane (valueWindow (outputValue S) (-2)) := by
    rw [show (28 : ℕ) = windowWord (-2) by decide]; exact outputWordK_window S (by decide)
  have o29 : outputWordK S 29 = K.ofLane (valueWindow (outputValue S) (2)) := by
    rw [show (29 : ℕ) = windowWord (2) by decide]; exact outputWordK_window S (by decide)
  have o30 : outputWordK S 30 = K.ofLane (valueWindow (outputValue S) (4)) := by
    rw [show (30 : ℕ) = windowWord (4) by decide]; exact outputWordK_window S (by decide)
  have o31 : outputWordK S 31 = K.ofLane (valueWindow (outputValue S) (6)) := by
    rw [show (31 : ℕ) = windowWord (6) by decide]; exact outputWordK_window S (by decide)
  have o32 : outputWordK S 32 = K.ofLane (valueWindow (outputValue S) (10)) := by
    rw [show (32 : ℕ) = windowWord (10) by decide]; exact outputWordK_window S (by decide)
  have o33 : outputWordK S 33 = K.ofLane (valueWindow (outputValue S) (12)) := by
    rw [show (33 : ℕ) = windowWord (12) by decide]; exact outputWordK_window S (by decide)
  have o34 : outputWordK S 34 = K.ofLane (valueWindow (outputValue S) (14)) := by
    rw [show (34 : ℕ) = windowWord (14) by decide]; exact outputWordK_window S (by decide)
  have hval : outputValue S = (List.range 18).map fun i ↦ byteOf (Keccak.lane S (i / 8)) (i % 8) := by
    apply List.ext_getElem (by simp [outputValue, Protocol.KeccakHash.wordBytes])
    intro i h1 h2
    rw [← List.getD_eq_getElem _ 0 h1, outputValue_getD S (by simpa using h2)]
    simp
  rw [hval]
  simp only [streamWindow, E.toBytes, K.toBytes, wordBytes_eq_map, limb_ofLimbs]
  fin_cases c <;>
    simp [streamLimbs, f0, f1, f2, o0, o1, o25, o26, o27, o28, o29, o30,
      o31, o32, o33, o34, laneK, List.range_succ, byteOf_valueWindow, outputValue_getElem?_getD,
      UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]

/-- A stream write's flags: both cells written, whole, in the odd layout, no digest. -/
theorem KeccakFlagBits.sw_facts {f : KeccakFlagBits} (h : f.valid = true) (hs : f.sw.isSome = true) :
    f.w0 = true ∧ f.w1 = true ∧ f.odd = true ∧ f.trunc = false ∧ f.dig = false := by
  obtain ⟨odd, w0, w1, trunc, more, cont, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩ := f
  rcases sw with _ | c
  · simp at hs
  · cases w0 <;> cases w1 <;> cases odd <;> cases trunc <;> cases dig <;>
      simp_all [KeccakFlagBits.valid]

/-- The written limbs depend on the output words below `35` and the input words below `39` only. -/
theorem streamLimbs_congr {O O' W W' : ℕ → K} (fill0 fill1 : K) (hO : ∀ w < 35, O w = O' w)
    (hW : ∀ v < 39, W v = W' v) (c : Fin 8) :
    streamLimbs O W fill0 fill1 c = streamLimbs O' W' fill0 fill1 c := by
  fin_cases c <;> simp [streamLimbs, hO _ (by decide : (0 : ℕ) < 35), hO _ (by decide : (1 : ℕ) < 35),
    hO 25 (by decide), hO 26 (by decide), hO 27 (by decide), hO 28 (by decide), hO 29 (by decide),
    hO 30 (by decide), hO 31 (by decide), hO 32 (by decide), hO 33 (by decide), hO 34 (by decide),
    hW 35 (by decide), hW 36 (by decide), hW 37 (by decide)]

/-- **A bound `KECCAK` row holds** at its position `p` after the state `S` its previous words are
of, with the hinted value its lanes carry, and leaves Keccak-f[1600] of its lanes. -/
theorem keccakRow?_of_row {prog : LeanIsaProgram} {κ : ℕ} {mem : MemoryImage κ} {r : KeccakRow K}
    {f : KeccakFlags} {k : Fin (2 ^ prog.logSize)} {p : ℕ} {S : KeccakState}
    (hb : KeccakBindings mem r f) (hF : r.fword = keccakFlagWord f)
    (hpc : r.pc = addressOfIndex k)
    (hins : prog.instructions k = .keccak r.om r.orun r.ob8 r.otok r.oout r.imm f)
    (hv : KeccakRowValid r) (hprev : ∀ j (hj : j < 29), r.prev[j] = prevWordK S j)
    (hidx : r.idx = addressOfIndex p) :
    keccakRow? prog mem.read p S (keccakHint f.toKeccakFlagBits r.lanes) ⟨r.pc, r.fp⟩ =
      some (keccakF1600 r.lanes) := by
  have hfetch : prog.fetch r.pc = some (.keccak r.om r.orun r.ob8 r.otok r.oout r.imm f) := by
    rw [hpc, LeanIsaProgram.fetch_gpow, hins]
  have hPc : ∀ j < 29, r.prevCol j = prevWordK S j := fun j hj ↦ by
    simp [KeccakRow.prevCol, hj, hprev j hj]
  have hWc : ∀ v < 39, r.inwCol v = inputWordK r.lanes (keccakFlagWord f) r.fill1 v := fun v hv' ↦ by
    simp only [KeccakRow.inwCol, hv', ↓reduceDIte]
    rw [← hF]
    exact hv.2 ⟨v, hv'⟩
  have hOc : ∀ w < 35, r.outCol w = outputWordK (keccakF1600 r.lanes) w := fun w hw ↦ by
    simp only [KeccakRow.outCol, hw, ↓reduceDIte]
    exact hv.1 ⟨w, hw⟩
  have hcells : readMessage mem.read r.fp (keccakMessageOffset r.om r.orun r.ob8) f.skips =
      some (rowCellsM f.toKeccakFlagBits r.lanes (prevWordK S)
        (inputWordK r.lanes (keccakFlagWord f) r.fill1) r.fill0 r.imm) := by
    rw [readMessage_eq_some_iff]
    intro c
    by_cases hc : f.skips c = true
    · simp [hc, rowCellsM]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rw [hb.cells c (by simpa using hc), rowCellsM_apply, rowCells_congr _ _ _ _ hPc hWc]
      simp [hc]
  have hcap : ∀ l, 17 ≤ l → l < 25 →
      Keccak.lane r.lanes l = if f.cont then Keccak.lane S l else 0 := by
    intro l h1 h2
    have e := hb.capacity l h2 h1
    rw [hPc l (by omega), (prevWordK_table S).1 l h2] at e
    simp only [KeccakRow.lanes, lane_ofFn _ h2]
    show r.lin[l].lane = _
    rw [e]
    cases f.cont <;> rfl
  have hnodeL : f.nodeL = true → Keccak.lane r.lanes 7 &&& 0xFFFF = Keccak.lane S 2 &&& 0xFFFF := by
    intro hn
    have e := hb.nodeL hn
    rw [hWc _ (by decide), hPc 25 (by decide), (inputWordK_table _ _ _).2.1,
      (prevWordK_table S).2.1] at e
    exact congrArg K.lane e
  have hin := keccakInput_rowCells f r.lanes S r.fill0 r.fill1 r.imm hcap hnodeL
  have htok : f.linked = true → mem.read (r.fp * r.otok) = some (ofK (addressOfIndex p)) :=
    fun h ↦ by rw [hb.token h, hidx, ofK_eq_ofLimbs]
  have hmore : f.more = true →
      mem.read (r.fp * (g ^ 2 * r.oout)) = some (ofK (addressOfIndex (p + 1))) :=
    fun h ↦ by rw [hb.more h, hidx, ofK_eq_ofLimbs, addressOfIndex, addressOfIndex, pow_succ']
  have hw := hb.first
  have hw' := hb.second
  have hval := f.valid
  unfold keccakRow?
  simp only [hfetch, hcells, hin, Option.bind_eq_bind, Option.bind_some]
  rcases hsw : f.sw with _ | c
  · simp only [writeLimbs, hsw] at hw hw'
    have h1 : f.w0 = true → mem.read (r.fp * r.oout) = some (firstOutputCell (keccakF1600 r.lanes)) :=
      fun h ↦ by
        rw [hw h]; simp [firstOutputCell, hOc 0 (by decide), hOc 1 (by decide), outputWordK_lane, laneK]
    have h2 : f.w1 = true →
        mem.read (r.fp * (g * r.oout)) = some (secondOutputCell f.trunc (keccakF1600 r.lanes)) :=
      fun h ↦ by
        rw [hw' h]
        by_cases ht : f.trunc = true <;> simp [ht, secondOutputCell, hOc 2 (by decide),
          hOc 3 (by decide), hOc 25 (by decide), outputWordK_lane, outputWordK_piece, ofK_eq_ofLimbs,
          laneK]
    cases hl : f.linked <;> cases h0 : f.w0 <;> cases h1' : f.w1 <;> cases hm : f.more <;>
      simp_all
  · obtain ⟨hw0, hw1, hodd, -, hdig⟩ := KeccakFlagBits.sw_facts hval (by simp [hsw])
    simp only [writeLimbs, hsw] at hw hw'
    simp only [streamLimbs_congr _ _ hOc hWc] at hw hw'
    have hc0 : (rowCellsM f.toKeccakFlagBits r.lanes (prevWordK S)
        (inputWordK r.lanes (keccakFlagWord f) r.fill1) r.fill0 r.imm 0).limb 0 = 0 := by
      simp [rowCellsM, KeccakFlagBits.skips, hdig, rowCells, cellLanes, hodd, rowLimb, cellExtra,
        hsw, CharTwo.add_self_eq_zero]
    have hwin := streamWindow_streamLimbs (keccakF1600 r.lanes) r.lanes (keccakFlagWord f) r.fill0
      r.fill1 c
    cases hl : f.linked <;> cases hm : f.more <;>
      simp_all [guard]

end LeanVM.Arithmetization

end
