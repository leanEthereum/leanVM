/-
  LeanVM.Guest.Located.ReplayUnfolds

  The located relation unfolds along the replayed frame map of a valid execution.
-/

module

public import LeanVM.Guest.Located.Replay
public import LeanVM.Guest.B1.Main.Frames
public import LeanVM.Guest.EndLoc
import LeanVM.Protocol.Extraction.Run
import LeanVM.Guest.B1.Sig.Frame
import Clean.Circuit.Expression
import Std.Tactic.BVDecide.Normalize.BitVec

/-!
# The replayed frame map unfolds the located relation

`unfoldsV_replay`, apart from the replay (`Located/Replay.lean`): the callee's contract
(`End.globSpec`, the back end's correctness at the guest) gives its body at the frame the replay
finds, so the replay builds beside the back end's proofs.
-/

namespace LeanVM.Guest.Located

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.DecoderTables
open LeanVM.Guest.B1 LeanVM.Extraction LeanVM.Protocol.Halting

@[expose] public section

set_option linter.concreteInstances false

variable [Compiled.Cpl.GuestChecks]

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
  obtain ⟨-, fp, -, ⟨-, hpre, ⟨n, hn⟩, tf, htf, hname, hw1, hw2⟩, -, -⟩ :=
    (relL_iff coreProgram f args rets).mp h
  obtain ⟨j, hj1, hj2, rfl⟩ := mem_guestTraced htf
  obtain rfl : j = f := (coreOf_id hj1 hj2).symm.trans hname
  have hj2' : 2 ≤ j := by
    by_contra hlt
    obtain rfl : j = 1 := by omega
    exact hpre.1 rfl
  have hent : (guestW L).ent j = guestEntries.getD j 0 := by
    rw [guestEntries_fnOf hj2]
    exact ent_fnOf Compiled.Cpl.guest_compiles hj2
  have hprog : (guestW L).prog = guestProgram := Compiled.guestWorld_prog Compiled.Cpl.guest_compiles
  rw [hent, hprog] at hn
  have hargs : guestArgCounts.getD j 0 = (coreOf j).params.length := guestArgCounts_coreOf hj2
  have hrets : guestRetCounts.getD j 0 = (infoOf j).2.2.1 := guestRetCounts_eq j hj1 hj2
  obtain ⟨tf', htf', hnm, hself, hU⟩ := hpre.2.2
  obtain rfl := tf_eq htf' hj1 hj2 hnm
  -- the run entered `j` at `fp`: a candidate
  have hmem : (⟨addressOfIndex (guestEntries.getD j 0), fp⟩ : Registers K) ∈ states :=
    mem_statesIn hS hn ((run_le_of_halts hT hn).trans hfuel)
  have htest : enteredTest L.read j args rets
      ⟨addressOfIndex (guestEntries.getD j 0), fp⟩ j = true := by
    have hs : selfTest L.read j fp = true := (selfTest_iff hj1 hj2).mpr ⟨hj2', hself⟩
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
    obtain ⟨j', hj', htest'⟩ := List.any_eq_true.mp hany
    have hj'2 : j' < nFns := List.mem_range.mp hj'
    simp only [enteredTest, Bool.and_eq_true, decide_eq_true_eq] at htest'
    obtain ⟨⟨⟨⟨hpc, hname'⟩, hself'⟩, hw1'⟩, hw2'⟩ := htest'
    have hj'1 : 2 ≤ j' := by
      simp only [selfTest, Bool.and_eq_true, decide_eq_true_eq] at hself'
      exact hself'.1.1
    obtain rfl : j = j' := hname'.symm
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
    have hsr : SafeReached guestProgram L (T - n')
        ⟨addressOfIndex ((guestW L).ent j), r.fp⟩ :=
      ⟨safe_of_halts hT hrun, ⟨n', hrun⟩⟩
    obtain ⟨-, -, -, -, ⟨tf'', htf'', hnm', hbody, -⟩, -⟩ :=
      End.globSpec h16 h32 j r.fp (T - n') hpre' hsr
    obtain rfl := tf_eq htf'' hj1 hj2 hnm'
    have hrow : frameVWith states L.read j args rets =
        fun v ↦ placeWith L.read r.fp ((guestPlaces.getD j #[]).getD v.idx 0) := by
      simp only [frameVWith, hfirst]
    have hagree := hpa j hj1 hj2 L r.fp
    obtain ⟨hb1, hb2⟩ := hbody
    rw [show (tfOf j).core.id = j from coreOf_id hj1 hj2] at hb1 hb2
    refine ⟨coreOf j, by have h := coreOf_find hj1 hj2; rwa [coreOf_id hj1 hj2] at h, ?_, ?_⟩
    · rw [hrow]
      exact (List.map_congr_left fun v hv => hagree v (List.mem_append_left _ hv)).trans (hb1.trans hw1')
    · rw [hrow, ← hw2']
      exact (B1.Sig.holdsList_congr _ (fun v hv => hagree v (List.mem_append_right _ hv)) _ _).mpr hb2
  · cases hsome

end
end LeanVM.Guest.Located
