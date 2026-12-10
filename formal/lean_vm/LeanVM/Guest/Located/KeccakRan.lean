/-
  LeanVM.Guest.Located.KeccakRan

  On a valid execution, a located call's `KECCAK` atom on its path ran at `pcAt`, in the frame the
  replay entered the callee at.
-/

module

public import LeanVM.Guest.EndFinal
public import LeanVM.Guest.Located.AtomPath
import LeanVM.Guest.Emit.Reach
import LeanVM.Guest.Emit.All
import LeanVM.Guest.Located.ReplayUnfolds
import LeanVM.Guest.SoundFacts
import LeanVM.Guest.SoundBase
import LeanVM.Protocol.Extraction.Run

/-!
# The located call's `KECCAK`s ran

* `keccak_ran_at`: a function entered at frame `fp` on the run from `(g^0, 1)` (`Check.Pre` there and
  the run safe from its entry), a `KECCAK` atom on its path at `p` (`PathOk`, `TakenAt` under the
  frame's valuation): the instruction at `pcAt j p` is the offset `KECCAK` on the atom's cells
  (`locOf`), and the run reaches it at `fp` with a step left. From B2's contracts (`End.globSpec`)
  and the emitter's run (`EmitFacts.reach_of_emit`).
* `replay_entered`: a located call on a valid execution was entered at `End.replayFp`, its frame's
  valuation `replayFrameV`.
* `located_keccak_ran`: the two, for a located call.
* `bodyHolds_replay`: the callee's body holds at `replayFrameV` (`unfoldsV_replay`).
-/

namespace LeanVM.Guest.Located

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Check
open LeanVM.Guest.Exec LeanVM.Guest.B1 LeanVM.Extraction LeanVM.Protocol.Halting

@[expose] public section

/-- **A `KECCAK` atom on the path of a function entered at `fp` ran at `pcAt`**: the instruction there is
the offset `KECCAK` with the atom's immediate and flags on its values' cells, the run from `(g^0, 1)`
reaches it at `fp` and halts after at least one more step. -/
theorem keccak_ran_at {κ : ℕ} {L : MemoryImage κ} {free : Registers K → Vector UInt8 18}
    (h16 : minLogMem ≤ κ) (h32 : κ ≤ maxLogMem) {j : ℕ} {fp : K} (hpre : Pre glob L j fp) {k : ℕ}
    (hs : SafeReached guestProgram L free k ⟨addressOfIndex (glob.sig j).entry, fp⟩) {p : AtomPath}
    (hpk : PathOk j p) (hp : TakenAt (valG L fp (certOf j)) j p) {ins outs : List V} {imm : ℕ}
    {flags : KeccakFlags} (hat : atomAt j p = some (.keccak ins outs imm flags)) :
    ∃ (k' m0 m1 m2 m3 m4 m5 run b8 cap out : ℕ),
      guestProgram.fetch (addressOfIndex (pcAt j p)) =
        some (OffsetInstruction.keccak m0 m1 m2 m3 m4 m5 run b8 cap out imm flags).toLeanIsaInstruction ∧
      SafeReached guestProgram L free (k' + 1) ⟨addressOfIndex (pcAt j p), fp⟩ ∧
      (∀ c : Fin 13, keccakInOff m0 m1 m2 m3 m4 m5 run b8 cap c = locOf j (ins.getD c default)) ∧
      (∀ n < outs.length, out + n = locOf j (outs.getD n default)) := by
  obtain ⟨hgood, hjt, henv, hbnd, hmem, hsem⟩ := hpre
  have hj : 2 ≤ j ∧ j < nFns := by simpa [glob, good] using hgood
  obtain ⟨X, A, hE⟩ := Emit.emitAt_all j (by omega) hj.2
  have hfp1 : (certOf j).facts.fpOne = (j == 1) := hE.2.2.2.2.1
  have hj1 : (j == 1) = false := by rw [beq_eq_false_iff_ne]; omega
  have hb2 := End.b2SoundL End.endPending_proved
  have hcuts : End.CutsKnown j :=
    End.cutsKnown_of End.vsDimsKnown_proved End.vsKnown_proved End.endPending_proved.walk hj.1 hj.2
  obtain ⟨k', m0, m1, m2, m3, m4, m5, run, b8, cap, out, hins, hsafe, hin, hout⟩ :=
    EmitFacts.reach_of_emit hj.2 hE (Prog := coreProgram) (cert := certOf) (A' := EnteredAt glob L free)
      (h32.trans (by decide)) (fun h ↦ by rw [hfp1, hj1] at h; cases h)
      (fun i ↦ (End.globSpec hb2 h16 h32 i).lt k) hjt henv hbnd hmem hsem
      (fun i hi h0 hl ↦
        hcuts L h16 h32 fp hmem hsem i hi h0 (holdsList_mono (relL_le_rel _) _ id (fun _ h ↦ h) hl))
      hs hpk hp hat
  refine ⟨k', m0, m1, m2, m3, m4, m5, run, b8, cap, out, ?_, hsafe, hin, hout⟩
  exact (guest_fetches (End.fnOf_mem hj.2) _ _ hins).1

/-- **A located call was entered at `End.replayFp`**, on a valid execution: the callee `f` is a function
the program checks, its precondition holds there, the run from `(g^0, 1)` reaches its entry there and
halts, and `replayFrameV` is that frame's valuation. -/
theorem replay_entered {input : PublicInput} {t : Execution guestProgram} (hv : ValidExecution guestProgram input t)
    {f : FnId} {args rets : List E} (hC : RLg t.memory t.keccakFreeAt f args rets) :
    2 ≤ f ∧ f < nFns ∧
      Pre glob t.memory f (End.replayFp t.memory t.keccakFreeAt f args rets) ∧
      (∃ k, SafeReached guestProgram t.memory t.keccakFreeAt k
        ⟨addressOfIndex (glob.sig f).entry, End.replayFp t.memory t.keccakFreeAt f args rets⟩) ∧
      replayFrameV t.memory t.keccakFreeAt f args rets =
        valG t.memory (End.replayFp t.memory t.keccakFreeAt f args rets) (certOf f) := by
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
  set states := statesIn (powIndex κ) (powIndex guestProgram.logSize) guestProgram L free replayFuel
    ⟨addressOfIndex 0, 1⟩
  have hV : replayFrameV L free = frameVWith states L.read := by
    rw [replayFrameV, readIn_powIndex hκ]
  have hfp : End.replayFp L free f args rets = (firstEntered states L.read f args rets).getD 0 := by
    rw [End.replayFp, readIn_powIndex hκ]
  obtain ⟨fn, fp, hfind, ⟨-, j, hname, hpre, ⟨n, hn⟩, hw1, hw2⟩, -, -⟩ :=
    (relL_iff coreProgram f args rets).mp hC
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
    obtain ⟨⟨⟨⟨hpc, hname'⟩, hpre'⟩, hw1'⟩, -⟩ := htest'
    have hpc : r.pc = addressOfIndex (glob.sig j').entry := of_decide_eq_true hpc
    have hname' : (glob.sig j').id = f := of_decide_eq_true hname'
    have hw1' : frameWords L r.fp 2 (glob.sig j').nargs = args := of_decide_eq_true hw1'
    obtain rfl : j' = j := hname'.trans hname.symm
    have hpre'' := (preTest_iff hjt (semHolds_of_args (End.sigSem_args hj) (hw1.trans hw1'.symm)
      hpre.2.2.2.2.2)).mp hpre'
    obtain ⟨n', hn'⟩ := run_of_mem_statesIn hS hr
    have hreg : r = ⟨addressOfIndex (glob.sig j').entry, r.fp⟩ := regs_ext hpc rfl
    rw [hreg] at hn'
    have hjf : j' = f := hname'
    subst hjf
    have hfp' : End.replayFp L free j' args rets = r.fp := by rw [hfp, hfirst]; rfl
    have hgood := hpre''.1
    simp only [glob, good, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hgood
    refine ⟨hgood.1, hgood.2, by rw [hfp']; exact hpre'',
      ⟨T - n', by rw [hfp']; exact ⟨safe_of_halts hT hn', ⟨n', hn'⟩⟩⟩, ?_⟩
    rw [hV, hfp']
    funext v
    simp only [frameVWith, hfirst]
    rfl
  · cases hsome

/-- **The body of a located call holds at `replayFrameV`**, on a valid execution: its parameters are the
arguments, its calls located, its return the call's words. -/
theorem bodyHolds_replay {input : PublicInput} {t : Execution guestProgram} (hv : ValidExecution guestProgram input t)
    {f : FnId} {args rets : List E} (hC : RLg t.memory t.keccakFreeAt f args rets) :
    ∃ fn, coreProgram.find? f = some fn ∧
      fn.params.map (replayFrameV t.memory t.keccakFreeAt f args rets) = args ∧
      Stmt.HoldsList (RLg t.memory t.keccakFreeAt) t.memory.read
        (replayFrameV t.memory t.keccakFreeAt f args rets) fn.body False (fun rs ↦ rs = rets) :=
  unfoldsV_replay (End.b2SoundL End.endPending_proved) hv f args rets hC

/-- **`replayFrameV` reads the cells of the frame the replay entered the callee at.** -/
theorem replayFrameV_eq {input : PublicInput} {t : Execution guestProgram} (hv : ValidExecution guestProgram input t)
    {f : FnId} {args rets : List E} (hC : RLg t.memory t.keccakFreeAt f args rets) (v : V) :
    replayFrameV t.memory t.keccakFreeAt f args rets v =
      wordWith t.memory.read (End.replayFp t.memory t.keccakFreeAt f args rets) (locOf f v) := by
  rw [(replay_entered hv hC).2.2.2.2]
  rfl

/-- **A located call's `KECCAK` atom on its path ran at `pcAt`**, in the frame the replay entered the
callee at: the instruction there is the offset `KECCAK` with the atom's immediate and flags on its
values' cells (`locOf`), reached on the run from `(g^0, 1)`, which halts after at least one more step. -/
theorem located_keccak_ran {input : PublicInput} {t : Execution guestProgram} (hv : ValidExecution guestProgram input t)
    {f : FnId} {args rets : List E} (hC : RLg t.memory t.keccakFreeAt f args rets) {p : AtomPath}
    (hpk : PathOk f p) (hp : TakenAt (replayFrameV t.memory t.keccakFreeAt f args rets) f p) {ins outs : List V}
    {imm : ℕ} {flags : KeccakFlags} (hat : atomAt f p = some (.keccak ins outs imm flags)) :
    ∃ (k m0 m1 m2 m3 m4 m5 run b8 cap out : ℕ),
      guestProgram.fetch (addressOfIndex (pcAt f p)) =
        some (OffsetInstruction.keccak m0 m1 m2 m3 m4 m5 run b8 cap out imm flags).toLeanIsaInstruction ∧
      SafeReached guestProgram t.memory t.keccakFreeAt (k + 1)
        ⟨addressOfIndex (pcAt f p), End.replayFp t.memory t.keccakFreeAt f args rets⟩ ∧
      (∀ c : Fin 13, keccakInOff m0 m1 m2 m3 m4 m5 run b8 cap c = locOf f (ins.getD c default)) ∧
      (∀ n < outs.length, out + n = locOf f (outs.getD n default)) := by
  obtain ⟨-, -, hpre, ⟨k, hs⟩, hV⟩ := replay_entered hv hC
  rw [hV] at hp
  exact keccak_ran_at hv.1.1 hv.1.2.1 hpre hs hpk hp hat

end
end LeanVM.Guest.Located
