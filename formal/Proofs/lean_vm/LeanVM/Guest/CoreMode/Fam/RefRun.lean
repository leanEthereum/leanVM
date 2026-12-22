/-
  LeanVM.Guest.CoreMode.Fam.RefRun

  Every node within the budget has a reference run (`refRunExists`): the honest memory of `main`'s
  honest tree, extended by its hints' heap words, a valid execution within `2^30` committed cells and
  `maxSteps` steps, its tree exact and popping the honest pushes.
-/

module

public import LeanVM.Guest.EndExecGaps
public import LeanVM.Guest.CoreMode.Fam.RefDefs
import LeanVM.Guest.Budget.ClosedPE
import LeanVM.Guest.Budget.MainExact
import LeanVM.Guest.Budget.Fits
import LeanVM.Guest.Count.Deployed
import LeanVM.Guest.B1.Main.HintsX
import LeanVM.Guest.Bridge.RetempPops
import LeanVM.Guest.B2C.B2Final
import LeanVM.Guest.B2C.KFacts
import LeanVM.Guest.B2C.KRetemp
import LeanVM.Guest.Memory.GuestFresh
import LeanVM.Guest.Memory.CanonKeep
import LeanVM.Guest.Bridge.CanonKeep
import LeanVM.Guest.B2C.Table
import LeanVM.Semantics.Lemmas

/-!
# The reference run of a node

`refRunExists`: `RefRunExists` (`EndExecGaps.lean`) on one tree of `main` (`Budget.mainCompletePE_deployed`,
its exactness `Budget.mainExactHyp`): the honest memory of a re-choice of the temporaries of a tree valid
on a memory `rd0`, extended by the words its hints write to the heap (`honestX`) and by the values only
hints read (`extraWrites`), runs from `main`'s entry to the end (`b2_completeL`). Its committed size is
within the budget's (`b2_countL`, `sizeOf_mono`), and its steps are its instructions
(`steps_le_counts`), within the deployed budget's, so within `maxSteps` (`Budget.steps_le`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Node
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.End (hdrOf bytecode work publicInputOf)
open LeanVM.Guest.B1 (LowDef)
open LeanVM.Guest.B1.VerifySub (vsBoundAt vkBound)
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
  have hs := Budget.steps_le hlim.toDeployedLimitsB hlim.signatureClaimsHeld hlim.pcsStatementsHeld
  have := hc .xor; have := hc .mulNative; have := hc .setConstant
  have := hc .deref; have := hc .jump; have := hc .keccak
  omega

section

open LeanVM.Guest.End LeanVM.Guest.B2C

/-- **Every node within the budget has a reference run**, given `verify_lean_pcs_statement`
complete on a raw statement (`PcsStatementComplete`). -/
theorem refRunExists (hpcsC : PcsStatementComplete) : RefRunExists := by
  intro iv s w hrel hlim hok hbs
  obtain ⟨N, L, hcons, hin, hN, hNb, hrelL⟩ :=
    Budget.mainCompletePE_deployed (Budget.mainExactHyp hpcsC) iv s w hrel hlim hok hbs
  set hdr := hdrOf (statementDigest iv s) with hhdr
  have h64 : logMem N < 64 := by have := logMem_le_maxLogMem hN; unfold maxLogMem at this; omega
  set M := B1.Main.imageOf (logMem N) L hdr with hM
  have hlow : LowDef (logMem N) M.read := fun i hi => by
    rw [MemoryImage.read_gpow h64 M ⟨i, hi⟩]; rfl
  have hL := B1.Main.memL_imageOf h64 hcons (fun q hq => ⟨(hin q hq).1,
    le_trans (hin q hq).2 (le_two_pow_logMem N)⟩) hdr
  obtain ⟨hh0, hh1⟩ := B1.Main.imageOf_hdr h64 (le_trans (by decide) (twentyThree_le_logMem N)) L hdr
  have e0 : (1 : K) = Parameters.addressOfIndex 0 := by simp [Parameters.addressOfIndex]
  have e1 : Parameters.g = Parameters.addressOfIndex 1 := by simp [Parameters.addressOfIndex]
  obtain ⟨t0, hn0, hv0, hb0, hp0, ht0, hl0, hcntT0, hss0, hex0⟩ := hrelL M.read hlow hL (by rw [e0]; exact hh0)
    (by rw [e1]; exact hh1)
  -- the tree with its dead values canonical (`Memory.deadList`) keeps every property
  have hD := deadOk_guest
  set t := t0.canon deadList with htc
  have hn : t.name = fn_idx% «main» := (name_canon t0).trans hn0
  have hv : t.Valid coreProgram M.read [] [] := canon_valid hD t0 hv0
  have hb : t.BufsOk coreProgram := bufsOk_canon hD t0 hv0 hb0
  have hbl : t.block B2C.fs coreProgram.loop = t0.block B2C.fs coreProgram.loop := block_canon t0
  have hp : t.Placed coreProgram B2C.fs B2C.cert (0, t.block B2C.fs coreProgram.loop) := by
    rw [hbl]; exact placed_canon hD t0 _ hv0 hp0
  have hl : t.LoadsIn coreProgram B2C.fs B2C.cert (fun i => i < 2) (0, t.block B2C.fs coreProgram.loop) := by
    rw [hbl]; exact loadsIn_canon hD t0 _ _ hv0 hl0
  have hex : t.Every (ExactAt coreProgram M.read) := Bridge.every_exact_canon hD t0 hex0
  have hcntT : ∀ op, cnt t op ≤ ((Budget.deployedBudget (vsBoundAt Count.vsWordsOs vkBound)).instrs op).eval
      (work s w) := fun op => by rw [Bridge.cnt_canon hD]; exact hcntT0 op
  have hss : SameStreams (t.pops coreProgram M.read) (Hints.honestPushes bytecode iv s w) := by
    rw [Bridge.pops_canon hD]; exact hss0
  have ht : N = t.total B2C.fs := ht0.symm.trans (total_canon t0).symm
  have hhint := B1.Main.main_hintsIn (logMem_le_maxLogMem hN) hn hv hb hp hl
  subst ht
  have hkf := kFactsAll hdr t hn
  have hd : DischargeHyps coreProgram B2C.fs B2C.cert B2C.H B2C.C hdr t (fun i => i < 2) M [] [] :=
    { fresh := coreProgram_fresh
      valid := hv
      bufsOk := hb
      placed := hp
      loads := hl
      region := fun i hi => Or.inl hi
      hdr_read := ⟨hh0, hh1⟩
      size := hN
      addr := B1.Main.dischargeAddr h64 hv hp fun I hI f σ bufs kids hIt p r rs ha k hk' => by
        have hcl := (hkf.run I hI f σ bufs kids hIt p r rs ha k hk').1
        have hoff := (hkf.cells.off I hI _ hcl).2
        have hw := honest_within (P := coreProgram) hI (by have := hkf.cells.two_le I hI; omega)
        have := le_two_pow_logMem (t.total B2C.fs)
        omega
      cells := hkf.cells
      cells' := hkf.cells'
      cert_lt := hkf.cert_lt
      cert_inj := hkf.cert_inj
      run := hkf.run
      tmp := hkf.tmp
      keep := hkf.keep }
  obtain ⟨ν, hν, hX, hsub, hrd⟩ := honestX_retempE hd (extraFresh_guest hdr t) hhint
  have hname : (t.retemp coreProgram B2C.fs ν (0, t.block B2C.fs coreProgram.loop)).name = fn_idx% «main» := by
    rw [name_retemp]; exact hn
  have hw : (t.retemp coreProgram B2C.fs ν (0, t.block B2C.fs coreProgram.loop)).total B2C.fs ≤
      (Budget.deployedBudget (vsBoundAt Count.vsWordsOs vkBound)).words.eval (work s w) := by
    rw [total_retemp]; exact hNb
  have hc : ∀ op, cnt (t.retemp coreProgram B2C.fs ν (0, t.block B2C.fs coreProgram.loop)) op ≤
      ((Budget.deployedBudget (vsBoundAt Count.vsWordsOs vkBound)).instrs op).eval (work s w) := fun op => by
    rw [cntRetemp coreProgram_fresh]; exact hcntT op
  have hb' := hX.publicBoundary (prog := guestProgram)
  have hreach := (reach_jumpTables (jumpTables_cover hν.toHonest hX.covers hname)).trans
    (b2_completeL b2Hyps _ _ _ hname hν _ hX.covers)
  obtain ⟨n, hvx⟩ := validExecution_of_reach hb' hreach
  -- The run's instructions of each opcode, within the deployed budget's.
  have hcnt := fun op => (b2_countL b2Hyps _ _ _ hname hν _ hX.covers n hvx.2 op).trans (hc op)
  refine ⟨⟨iv, s, w, M.read, t.retemp coreProgram B2C.fs ν (0, t.block B2C.fs coreProgram.loop),
    readerWrites M.read (hintWords coreProgram B2C.fs B2C.H hdr t) ++ extraWrites coreProgram B2C.fs B2C.H hdr t refExtra,
    n⟩, rfl, rfl, rfl,
    { rel := hrel
      lim := hlim
      kids := hok
      tree := ⟨t, ν, hv, hb, hp, hl, hhint, hex, rfl⟩
      dead := every_deadSlot_retemp hD t _ (every_deadSlot_canon t0)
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
