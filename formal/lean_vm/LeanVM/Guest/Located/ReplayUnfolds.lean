/-
  LeanVM.Guest.Located.ReplayUnfolds

  The located relation unfolds along the replayed frame map of a valid execution.
-/

module

public import LeanVM.Guest.Located.Replay
public import LeanVM.Guest.Located.Interface
public import LeanVM.Guest.EndLoc
public import LeanVM.Guest.Compiled.DecoderTables
public import LeanVM.Guest.DecoderTables.GuestTablesCheck

/-!
# The replayed frame map unfolds the located relation

* `selfTest_iff`: the decided self test is the back end's precondition `World.Pre` but for the
  jump table and what callers are asked for (`guestUc`), which reads only the argument words.
* `PlacesAgree`: on every value of a function's parameters and body, its place code, read by
  `placeWith`, is the guest world's valuation by places (`Located/Places.lean` proves it).
* **`unfoldsV_replay`**: on a valid execution, the located relation `RLg` unfolds along the
  replayed frame map: the frame the replay finds is one the run entered, its self test passing
  and its words the call's, so the callee's contract (`End.globSpec`) gives its body there, under
  the valuation by places.
-/

namespace LeanVM.Guest.Located

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core
open LeanVM.Guest.B1 LeanVM.Guest.DecoderTables LeanVM.Extraction LeanVM.Protocol.Halting

@[expose] public section

section Tests

variable {κ : ℕ} {L : MemoryImage κ} {fp : K}

/-- Function `j` is a registered loop helper of the guest's world exactly when it is a loop helper
and its loop entry says so. -/
theorem registered_iff_info {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) :
    (guestW L).registered j ↔ ((coreOf j).loop && (infoOf j).2.2.2.1.1) = true := by
  have h := registered_iff guestTraced_nodup (getElem_mem_guestTraced h1 h2)
  rw [show (tfOf j).core.id = j from coreOf_id h1 h2] at h
  show ((LeanVM.Compiler.loopTable Compiled.guestTraced)[j]?).any (·.registered) = true ↔ _
  rw [h]

/-- **The decided test is the back end's self pointer**, for a function `1 ≤ j < nFns`. -/
theorem selfTest_iff {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) :
    selfTest L.read j fp = true ↔ 2 ≤ j ∧ ((guestW L).registered j →
      LeanVM.Compiler.wd L fp (2 + (coreOf j).params.length) = ofK fp) := by
  have hr := registered_iff_info (L := L) h1 h2
  unfold selfTest
  rw [guestSelfCells_eq j h1 h2]
  by_cases hc : ((coreOf j).loop && (infoOf j).2.2.2.1.1) = true
  · simp only [hc, ↓reduceIte]
    have hne : (2 + (coreOf j).params.length == 0) = false := by
      rw [beq_eq_false_iff_ne]; omega
    simp only [hne, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨⟨a, _⟩, b⟩ => ⟨a, fun _ => b⟩, fun ⟨a, b⟩ => ⟨⟨a, h2⟩, b (hr.mpr hc)⟩⟩
  · constructor
    · intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1, fun hreg => absurd (hr.mp hreg) hc⟩
    · rintro ⟨a, -⟩
      simp [hc, a, h2]

end Tests

/-- **The places of the guest's values, decoded from the table**: on every value of function `j`'s
parameters and body, its place code (`Sites.cellOf`, by the value's index), read by `placeWith`, is
the guest world's valuation by places. -/
def PlacesAgree : Prop :=
  ∀ j, 1 ≤ j → j < nFns → ∀ {κ : ℕ} (L : MemoryImage κ) (fp : K),
    ∀ v ∈ (coreOf j).params ++ Stmt.valsList (coreOf j).body,
      placeWith L.read fp (Sites.cellOf j v.idx) = (guestW L).vf j fp v

/-- **The located relation unfolds along the replayed frame map**, on a valid execution: the frame
the replay finds for a call is one the run entered the callee at, its self test passing and its
words the call's, so the callee's contract gives its body there. -/
theorem unfoldsV_replay (hpa : PlacesAgree) {input : PublicInput} {t : Execution guestProgram}
    (hv : ValidExecution guestProgram input t) :
    UnfoldsV t.memory.read (RLg t.memory) (replayFrameV t.memory) := by
  obtain ⟨κ, L, T⟩ := t
  have h16 : minLogMem ≤ κ := hv.1.1
  have h32 : κ ≤ maxLogMem := hv.1.2.1
  have hκ : κ < 64 := by unfold maxLogMem at h32; omega
  have hS : ∀ r, stepIn (powIndex κ) (powIndex guestProgram.logSize) guestProgram L r = step guestProgram L r :=
    stepIn_powIndex hκ L
  have hT : run guestProgram L T ⟨addressOfIndex 0, 1⟩ = some (Registers.final guestProgram) :=
    safe_of_validExecution hv
  have hTi : run guestProgram L T Registers.initial = some (Registers.final guestProgram) := hv.2
  have hfuel : T ≤ replayFuel := (steps_lt_replayFuel hTi).le
  have hV : replayFrameV L = frameVWith (statesIn (powIndex κ) (powIndex guestProgram.logSize) guestProgram L
      replayFuel ⟨addressOfIndex 0, 1⟩) L.read := by
    rw [replayFrameV, readIn_powIndex hκ]
  set states := statesIn (powIndex κ) (powIndex guestProgram.logSize) guestProgram L replayFuel ⟨addressOfIndex 0, 1⟩
  show UnfoldsV L.read (RLg L) (replayFrameV L)
  rw [hV]
  intro f args rets h
  rw [RLg_eq] at h
  obtain ⟨-, fp, -, ⟨-, hpre, ⟨n, hn⟩, tf, htf, hid, hw1, hw2⟩, -, -⟩ :=
    (relL_iff coreProgram f args rets).mp h
  obtain ⟨j, hj1, hj2, htfj⟩ := mem_guestTraced htf
  subst htfj
  have hf : j = f := (coreOf_id hj1 hj2).symm.trans hid
  subst hf
  have hj2' : 2 ≤ j := by
    by_contra hlt
    exact hpre.1 (by omega)
  have hent : (guestW L).ent j = guestEntries.getD j 0 := by
    rw [guestEntries_fnOf]
    exact ent_eq Compiled.guest_compiles hj2
  have hprog : (guestW L).prog = guestProgram := Compiled.guestWorld_prog Compiled.guest_compiles
  rw [hent, hprog] at hn
  have hargs : guestArgCounts.getD j 0 = (coreOf j).params.length := guestArgCounts_coreOf hj1
  have hrets : guestRetCounts.getD j 0 = (infoOf j).2.2.1 := guestRetCounts_eq j hj1 hj2
  obtain ⟨tf', htf', hid', hreg, hU⟩ := hpre.2.2
  obtain rfl := tf_eq htf' hj1 hj2 hid'
  -- the run entered `j` at `fp`: a candidate
  have hmem : (⟨addressOfIndex (guestEntries.getD j 0), fp⟩ : Registers K) ∈ states :=
    mem_statesIn hS hn ((run_le_of_halts hT hn).trans hfuel)
  have htest : enteredTest L.read j args rets ⟨addressOfIndex (guestEntries.getD j 0), fp⟩ j = true := by
    have hs : selfTest L.read j fp = true := (selfTest_iff hj1 hj2).mpr ⟨hj2', hreg⟩
    simp only [enteredTest, Bool.and_eq_true, decide_eq_true_eq, and_true, true_and, hs]
    exact ⟨by rw [hargs]; exact hw1.symm, by rw [hargs, hrets]; exact hw2.symm⟩
  -- the replay finds a frame
  obtain ⟨fp', hfirst⟩ : ∃ fp', firstEntered states L.read j args rets = some fp' := by
    unfold firstEntered
    rcases hs : states.findSome? (fun r ↦ if (List.range nFns).any
        (enteredTest L.read j args rets r) then some r.fp else none) with _ | fp'
    · have := List.findSome?_eq_none_iff.mp hs _ hmem
      rw [ite_eq_left (List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj2, htest⟩)] at this
      cases this
    · exact ⟨fp', rfl⟩
  obtain ⟨r, hr, hsome⟩ := List.exists_of_findSome?_eq_some hfirst
  split at hsome
  · rename_i hany
    obtain rfl := Option.some.inj hsome
    obtain ⟨j', -, htest'⟩ := List.any_eq_true.mp hany
    simp only [enteredTest, Bool.and_eq_true, decide_eq_true_eq] at htest'
    obtain ⟨⟨⟨⟨hpc, hjj⟩, hself'⟩, hw1'⟩, hw2'⟩ := htest'
    subst j'
    rw [hargs] at hw1'
    rw [hargs, hrets] at hw2'
    have hself := ((selfTest_iff hj1 hj2).mp hself').2
    have hpre' : (guestW L).Pre j r.fp := by
      refine ⟨hpre.1, hpre.2.1, tfOf j, getElem_mem_guestTraced hj1 hj2, coreOf_id hj1 hj2, hself, ?_⟩
      have hw : LeanVM.Compiler.frameWords L r.fp 2 (coreOf j).params.length =
          LeanVM.Compiler.frameWords L fp 2 (coreOf j).params.length := hw1'.trans hw1
      show (guestW L).U j (LeanVM.Compiler.frameWords L r.fp 2 (coreOf j).params.length)
      rw [hw]
      exact hU
    obtain ⟨n', hrun⟩ := run_of_mem_statesIn hS hr
    have hreg' : r = ⟨addressOfIndex ((guestW L).ent j), r.fp⟩ := by
      rw [hent]; exact regs_ext hpc rfl
    rw [hreg'] at hrun
    have hsr : SafeReached guestProgram L (T - n') ⟨addressOfIndex ((guestW L).ent j), r.fp⟩ :=
      ⟨safe_of_halts hT hrun, ⟨n', hrun⟩⟩
    obtain ⟨-, -, -, -, ⟨tf'', htf'', hid'', hbody, -⟩, -⟩ := End.globSpec h16 h32 j r.fp (T - n') hpre' hsr
    obtain rfl := tf_eq htf'' hj1 hj2 hid''
    have hrow : frameVWith states L.read j args rets = fun v ↦ placeWith L.read r.fp (Sites.cellOf j v.idx) := by
      simp only [frameVWith, hfirst]
    have hagree := hpa j hj1 hj2 L r.fp
    unfold LeanVM.Compiler.World.BodyHolds at hbody
    rw [show (tfOf j).core.id = j from coreOf_id hj1 hj2] at hbody
    refine ⟨coreOf j, coreOf_find hj1 hj2, ?_, ?_⟩
    · rw [hrow, ← hw1', List.map_congr_left fun v hv => hagree v (List.mem_append_left _ hv)]
      exact hbody.1
    · rw [hrow, ← hw2', B1.Sig.holdsList_congr _ fun v hv => hagree v (List.mem_append_right _ hv)]
      exact hbody.2
  · cases hsome

end
end LeanVM.Guest.Located
