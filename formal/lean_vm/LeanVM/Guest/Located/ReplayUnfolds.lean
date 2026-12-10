/-
  LeanVM.Guest.Located.ReplayUnfolds

  The located relation unfolds along the replayed frame map of a valid execution.
-/

module

public import LeanVM.Guest.Located.Replay
import LeanVM.Guest.SoundFacts
public import LeanVM.Guest.B1.Main.Frames
public import LeanVM.Guest.EndLoc
import LeanVM.Protocol.Extraction.Run
import LeanVM.Guest.SoundBase
import Clean.Circuit.Expression
import Std.Tactic.BVDecide.Normalize.BitVec

/-!
# The replayed frame map unfolds the located relation

`unfoldsV_replay`, apart from the replay (`Located/Replay.lean`): it reads the jump table off the
kernel's checks of the windows (`End.jtHolds_of`), so the replay and what reads it build beside
the checks.
-/

namespace LeanVM.Guest.Located

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Check
open LeanVM.Guest.Exec LeanVM.Guest.B1 LeanVM.Extraction LeanVM.Protocol.Halting

@[expose] public section

/-- **The located relation unfolds along the replayed frame map**, on a valid execution: the frame
the replay finds for a call is one the run entered the callee at, its precondition holding and its
cells holding the call's words, so the callee's contract gives its body there. -/
theorem unfoldsV_replay (hb2 : End.B2SoundL) {input : PublicInput} {t : Execution guestProgram}
    (hv : ValidExecution guestProgram input t) :
    UnfoldsV t.memory.read (RLg t.memory t.keccakFreeAt) (replayFrameV t.memory t.keccakFreeAt) := by
  obtain ⟨κ, L, T, vs⟩ := t
  set free := (⟨κ, L, T, vs⟩ : Execution guestProgram).keccakFreeAt
  have h16 : minLogMem ≤ κ := hv.1.1
  have h32 : κ ≤ maxLogMem := hv.1.2.1
  have hκ : κ < 64 := by unfold maxLogMem at h32; omega
  have hS : ∀ r, stepIn (powIndex κ) (powIndex guestProgram.logSize) guestProgram L free r =
      step guestProgram L free r :=
    stepIn_powIndex hκ L free
  have hT : run guestProgram L free T ⟨addressOfIndex 0, 1⟩ = some (Registers.final guestProgram) :=
    safe_of_validExecution hv
  have hTi : run guestProgram L free T Registers.initial = some (Registers.final guestProgram) := hv.2.1
  have hjt : JTHolds glob L := End.jtHolds_of (End.safe_jumpTables hT).1
  have hfuel : T ≤ replayFuel := (steps_lt_replayFuel hTi).le
  have hV : replayFrameV L free = frameVWith (statesIn (powIndex κ) (powIndex guestProgram.logSize) guestProgram L
      free replayFuel ⟨addressOfIndex 0, 1⟩) L.read := by
    rw [replayFrameV, readIn_powIndex hκ]
  set states := statesIn (powIndex κ) (powIndex guestProgram.logSize) guestProgram L free replayFuel
    ⟨addressOfIndex 0, 1⟩
  show UnfoldsV L.read (RLg L free) (replayFrameV L free)
  rw [hV]
  intro f args rets h
  obtain ⟨fn, fp, hfind, ⟨-, j, hname, hpre, ⟨n, hn⟩, hw1, hw2⟩, -, -⟩ :=
    (relL_iff coreProgram f args rets).mp h
  -- the run entered `j` at `fp`: a candidate
  have hmem : (⟨addressOfIndex (glob.sig j).entry, fp⟩ : Registers K) ∈ states :=
    mem_statesIn hS hn ((run_le_of_halts hT hn).trans hfuel)
  have hj : j < nFns := by
    have := hpre.1
    simp only [glob, good, Bool.and_eq_true, Nat.blt_eq] at this
    exact this.2
  have htest : enteredTest L.read f args rets ⟨addressOfIndex (glob.sig j).entry, fp⟩ j = true := by
    simp only [enteredTest, Bool.and_eq_true]
    exact ⟨⟨⟨⟨by simp, decide_eq_true hname⟩, (preTest_iff hjt hpre.2.2.2.2.2).mpr hpre⟩,
      decide_eq_true hw1⟩, decide_eq_true hw2⟩
  -- the replay finds a frame
  obtain ⟨fp', hfirst⟩ : ∃ fp', firstEntered states L.read f args rets = some fp' := by
    unfold firstEntered
    rcases hs : states.findSome? (fun r ↦ if (List.range nFns).any (enteredTest L.read f args rets r)
        then some r.fp else none) with _ | fp'
    · have := List.findSome?_eq_none_iff.mp hs _ hmem
      rw [ite_eq_left (List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, htest⟩)] at this
      cases this
    · exact ⟨fp', rfl⟩
  obtain ⟨r, hr, hsome⟩ := List.exists_of_findSome?_eq_some hfirst
  split at hsome
  · rename_i hany
    obtain rfl := Option.some.inj hsome
    obtain ⟨j', -, htest'⟩ := List.any_eq_true.mp hany
    simp only [enteredTest, Bool.and_eq_true] at htest'
    obtain ⟨⟨⟨⟨hpc, hname'⟩, hpre'⟩, hw1'⟩, hw2'⟩ := htest'
    have hpc : r.pc = addressOfIndex (glob.sig j').entry := of_decide_eq_true hpc
    have hname' : (glob.sig j').id = f := of_decide_eq_true hname'
    have hw1' : frameWords L r.fp 2 (glob.sig j').nargs = args := of_decide_eq_true hw1'
    have hw2' : frameWords L r.fp (2 + (glob.sig j').nargs) (glob.sig j').nret = rets :=
      of_decide_eq_true hw2'
    obtain rfl : j' = j := hname'.trans hname.symm
    have hpre'' := (preTest_iff hjt (semHolds_of_args (End.sigSem_args hj) (hw1.trans hw1'.symm)
      hpre.2.2.2.2.2)).mp hpre'
    obtain ⟨n', hn'⟩ := run_of_mem_statesIn hS hr
    have hreg : r = ⟨addressOfIndex (glob.sig j').entry, r.fp⟩ := regs_ext hpc rfl
    rw [hreg] at hn'
    obtain ⟨-, -, -, -, ⟨⟨fn', hfind', hp', hb'⟩, -, -⟩, -⟩ :=
      End.globSpec hb2 h16 h32 j' r.fp (T - n') hpre'' ⟨safe_of_halts hT hn', ⟨n', hn'⟩⟩
    rw [hname'] at hfind' hp' hb'
    rw [hw1'] at hp'
    rw [hw2'] at hb'
    refine ⟨fn', hfind', ?_, ?_⟩
    · simp only [frameVWith, hfirst]
      exact hp'
    · simp only [frameVWith, hfirst]
      exact hb'
  · cases hsome

end
end LeanVM.Guest.Located
