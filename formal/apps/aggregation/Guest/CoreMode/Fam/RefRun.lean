/-
  Guest.CoreMode.Fam.RefRun

  Every node within the budget has a reference run (`refRunExists`): the honest memory of `main`'s
  honest tree, extended by its hints' heap words, a valid execution within `2^30` committed cells and
  `maxSteps` steps, its tree exact and popping the honest pushes.
-/

module

public import Guest.EndExecGaps
public import Guest.CoreMode.Fam.RefDefs
import Guest.CompletenessBounds.ClosedPE
import Guest.CompletenessBounds.MainExact
import Guest.CompletenessBounds.Fits
import Guest.Count.Deployed
import Guest.Functions.Main.HintsX
import Guest.Bridge.RetempPops
import Guest.BytecodeLevel.CompleteDeployed
import Guest.BytecodeLevel.KFacts
import Guest.BytecodeLevel.KRetemp
import Guest.Memory.GuestFresh
import Guest.BytecodeLevel.Table
import Isa.Semantics.Lemmas

/-!
# The reference run of a node

`refRunExists`: `RefRunExists` (`EndExecGaps.lean`) on one tree of `main` (`Budget.mainCompletePE_deployed`,
its exactness `Budget.mainExactHyp`): the honest memory of a re-choice of the temporaries of a tree valid
on a memory `rd0`, extended by the words its hints write to the heap (`honestX`) and by the values only
hints read (`extraWrites`), runs from `main`'s entry to the end (`bytecode_completeL`). Its committed size is
within the budget's (`bytecode_countL`, `sizeOf_mono`), and its steps are its instructions
(`steps_le_counts`), within the deployed budget's, so within `maxSteps` (`Budget.steps_le`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Node LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
  LeanVM.Node Common.Parameters
open LeanVM.Protocol.KeccakHash LeanVM.Protocol Common.KeccakHash
open LeanVM.Guest.End (hdrOf bytecode work publicInputOf)
open LeanVM.Guest.Functions (LowDef)
open LeanVM.Guest.Functions.VerifySub (vsBoundAt vkBound)
open LeanVM.Prover.Exec (maxSteps)

@[expose] public section

/-- **A run's steps are its instructions**, counted by opcode. -/
theorem steps_le_counts {κ : ℕ} {prog : LeanIsaProgram} {M : MemoryImage κ} :
    ∀ (n : ℕ) (r r' : Registers K), run prog M n r = some r' →
      n ≤ opcodeCountInRun prog M .xor n r + opcodeCountInRun prog M .mulNative n r +
        opcodeCountInRun prog M .setConstant n r + opcodeCountInRun prog M .deref n r +
        opcodeCountInRun prog M .jump n r + opcodeCountInRun prog M .keccak n r
  | 0, _, _, _ => Nat.zero_le _
  | n + 1, r, r', h => by
    rw [run] at h
    split_ifs at h
    cases hs : Semantics.step prog M r with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some r1 =>
      rw [hs] at h
      have ih := steps_le_counts n r1 r' h
      cases hf : prog.fetch r.pc with
      | none => rw [Semantics.step, hf] at hs; exact absurd hs (by simp)
      | some ins =>
        simp only [opcodeCountInRun, hf, hs]
        cases ins <;> simp only [LeanIsaInstruction.opcode] <;> simp <;> omega

/-- **A run of the guest within the deployed budget's instructions has at most `maxSteps` steps**, for a
node within the guest's limits. -/
theorem steps_le_maxSteps {s : NodeStatement} {w : NodeWitness} (hlim : GuestLimits s w) {κ : ℕ}
    {M : MemoryImage κ} {n : ℕ}
    (hrun : run guestProgram M n Registers.initial = some (Registers.final guestProgram))
    (hc : ∀ op, opcodeCountInRun guestProgram M op n Registers.initial ≤
      ((Budget.deployedBudget (vsBoundAt Count.vsWordsOs vkBound)).instrs op).eval (work s w)) :
    n ≤ maxSteps := by
  simp only [Count.deployedBudget_instrs] at hc
  have hn := steps_le_counts n _ _ hrun
  have hs := Budget.steps_le hlim.toDeployedLimitsB hlim.signatureClaimsHeld
  have := hc .xor; have := hc .mulNative; have := hc .setConstant
  have := hc .deref; have := hc .jump; have := hc .keccak
  omega

section

open LeanVM.Guest.End LeanVM.Guest.BytecodeLevel

/-- **Every node within the budget has a reference run.** -/
theorem refRunExists : RefRunExists := by
  intro iv s w hrel hlim hok hbs
  obtain ⟨N, L, hcons, hin, hN, hNb, hrelL⟩ :=
    Budget.mainCompletePE_deployed Budget.mainExactHyp iv s w hrel hlim hok hbs
  set hdr := hdrOf (statementDigest iv s) with hhdr
  have h64 : logMem N < 64 := by have := logMem_le_maxLogMem hN; unfold maxLogMem at this; omega
  set M := Functions.Main.imageOf (logMem N) L hdr with hM
  have hlow : LowDef (logMem N) M.read := fun i hi => by
    rw [MemoryImage.read_gpow h64 M ⟨i, hi⟩]; rfl
  have hL := Functions.Main.memL_imageOf h64 hcons (fun q hq => ⟨(hin q hq).1,
    le_trans (hin q hq).2 (le_two_pow_logMem N)⟩) hdr
  obtain ⟨hh0, hh1⟩ := Functions.Main.imageOf_hdr h64 (le_trans (by decide) (twentyThree_le_logMem N)) L hdr
  have e0 : (1 : K) = Common.Parameters.addressOfIndex 0 := by simp [Common.Parameters.addressOfIndex]
  have e1 : Common.Parameters.g = Common.Parameters.addressOfIndex 1 := by simp [Common.Parameters.addressOfIndex]
  obtain ⟨t, hn, hv, hb, hp, ht, hl, hcntT, hss, hex⟩ := hrelL M.read hlow hL (by rw [e0]; exact hh0)
    (by rw [e1]; exact hh1)
  have hhint := Functions.Main.main_hintsIn (logMem_le_maxLogMem hN) hn hv hb hp hl
  subst ht
  have hkf := kFactsAll hdr t hn
  have hd : DischargeHyps coreProgram BytecodeLevel.fs BytecodeLevel.cert BytecodeLevel.H BytecodeLevel.C hdr t (fun i => i < 2) M [] [] :=
    { fresh := coreProgram_fresh
      valid := hv
      bufsOk := hb
      placed := hp
      loads := hl
      region := fun i hi => Or.inl hi
      hdr_read := ⟨hh0, hh1⟩
      size := hN
      addr := Functions.Main.dischargeAddr h64 hv hp fun I hI f σ bufs kids hIt p r rs ha k hk' => by
        have hcl := (hkf.run I hI f σ bufs kids hIt p r rs ha k hk').1
        have hoff := (hkf.cells.off I hI _ hcl).2
        have hw := honest_within (P := coreProgram) hI (by have := hkf.cells.two_le I hI; omega)
        have := le_two_pow_logMem (t.total BytecodeLevel.fs)
        omega
      cells := hkf.cells
      cells' := hkf.cells'
      cert_lt := hkf.cert_lt
      cert_inj := hkf.cert_inj
      run := hkf.run
      tmp := hkf.tmp
      keep := hkf.keep }
  obtain ⟨ν, hν, hX, hsub, hrd⟩ := honestX_retempE hd (extraFresh_guest hdr t) hhint
  have hname : (t.retemp coreProgram BytecodeLevel.fs ν (0, t.block BytecodeLevel.fs coreProgram.loop)).name = fn_idx% «main» := by
    rw [name_retemp]; exact hn
  have hw : (t.retemp coreProgram BytecodeLevel.fs ν (0, t.block BytecodeLevel.fs coreProgram.loop)).total BytecodeLevel.fs ≤
      (Budget.deployedBudget (vsBoundAt Count.vsWordsOs vkBound)).words.eval (work s w) := by
    rw [total_retemp]; exact hNb
  have hc : ∀ op, cnt (t.retemp coreProgram BytecodeLevel.fs ν (0, t.block BytecodeLevel.fs coreProgram.loop)) op ≤
      ((Budget.deployedBudget (vsBoundAt Count.vsWordsOs vkBound)).instrs op).eval (work s w) := fun op => by
    rw [cntRetemp coreProgram_fresh]; exact hcntT op
  have hb' := hX.publicBoundary (prog := guestProgram)
  have hreach := (reach_jumpTables (jumpTables_cover hν.toHonest hX.covers hname)).trans
    (bytecode_completeL bytecodeHyps _ _ _ hname hν _ hX.covers)
  obtain ⟨n, hvx⟩ := validExecution_of_reach hb' hreach
  -- The run's instructions of each opcode, within the deployed budget's.
  have hcnt := fun op => (bytecode_countL bytecodeHyps _ _ _ hname hν _ hX.covers n hvx.2 op).trans (hc op)
  refine ⟨⟨iv, s, w, M.read, t.retemp coreProgram BytecodeLevel.fs ν (0, t.block BytecodeLevel.fs coreProgram.loop),
    readerWrites M.read (hintWords coreProgram BytecodeLevel.fs BytecodeLevel.H hdr t) ++ extraWrites coreProgram BytecodeLevel.fs BytecodeLevel.H hdr t refExtra,
    n⟩, rfl, rfl, rfl,
    { rel := hrel
      lim := hlim
      kids := hok
      tree := ⟨t, ν, hv, hb, hp, hl, hhint, hex, rfl⟩
      name := hname
      honest := ⟨_, hν, hX⟩
      valid := hvx
      size := ?_
      hintWords := fun a ha => ?_
      extra := extra_read hd (extraFresh_guest hdr t) hX extraUses_guest
      pops := by rw [Bridge.pops_retemp coreProgram_fresh]; exact hss }, steps_le_maxSteps hlim hvx.2 hcnt⟩
  · show Execution.committedSize ⟨_, _, n⟩ ≤ 2 ^ 30
    rw [committedSize_eq_sizeOf]
    exact (sizeOf_mono hw hcnt).trans hbs
  · obtain ⟨v, hrv⟩ := hrd a (hsub ha)
    refine ⟨v, hrv, ?_⟩
    have := hX.read_X (List.mem_append_left _ (List.mem_map_of_mem (f := fun a => (a, (M.read a).getD 0)) (hsub ha)))
    rw [hrv, Option.getD_some] at this
    exact this

end

end

end LeanVM.Guest.EndExec
