/-
  Guest.EndExec

  The executor runs the guest to completion on the guest's advice: the final chain, from the
  fields of `ExecGaps` (each proved in `EndExecFinal.lean`).
-/

module

public import Guest.EndExecGaps
import Guest.CompletenessBounds.Fits
public import Guest.Statement.LeanVmGuestCompleteness
import Guest.CoreMode.Route
import all Guest.Data.Functions
import all Guest.Statement.Data.AdviceHints
public import Guest.CompletenessBounds.DeployedBudget
public import Zkvm.EndToEnd.Complete.Rom
import Guest.ExecDecodable
import Guest.Mode.InvRule
import Guest.Functions.Main.VerifySubGoals
import Guest.Start
import Zkvm.EndToEnd.LeanVMRpm
import Zkvm.Prover.Complete
import Isa.Execute.Sound

/-!
# The executor on the guest

The chain: a node within the budget has a reference run (`ExecGaps.refRun`, assumed until proved); the
executor run on the guest's advice (`honestAdvice`) follows it (`execute_complete_guest`, the
invariant `guestInv` and its rule `inv_rule_of_specs`, each function's frame interface `FnSpec`, the
core route's), so it returns a valid execution committing no
more cells than the reference, at most `2^30` (`execute_guest_complete`).

What the chain rests on (`EndExecGaps.lean`) is `ExecGaps Ks Km E0 X Pro`, for the core route's
certificates `Ks` (`main`'s `Km`, their program `E0`), the other tracks' invariant `X` (the witness
streams' cursor, the bump pointer, the frame-to-instance map) and the prologue's states `Pro`, each a
function of the node's reference run. Each field names the track that discharges it, and
`EndExecFinal.lean`'s `execGaps` proves every one. Proved there:
the memory's log-size at most `28` from the committed size (`logMemorySize_le_28`) and `ProgOk` from the
certificates (`progOk_of`);
here: the reference run (but `MainExactHyp`), every slot decoding (`guest_decodable`), `main`'s
frame and the executor's tables.

`AdviceComplete advice` is the executor's completeness on the guest for any advice generator, which
`EndExecFinal.lean` proves of `honestAdvice` and `ProverGuest.lean` carries to `Statement/`'s
`GuestExecutionComplete`, and `aggregate_complete_exec` the guest's completeness in the
random-permutation model with the executor's execution. The
honest-children forms are in `EndExecHonest.lean`.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Node Snark
open LeanVM.Protocol LeanVM.Protocol.KeccakHash Common
open LeanVM.Guest.End (hdrOf bytecode work publicInputOf)
open LeanVM.Guest.Functions.VerifySub (vsBoundAt vkBound)
open LeanVM.Guest.Mode
open LeanVM.Prover.Exec
open scoped ENNReal

@[expose] public section

/-! ## The chain -/

section

variable {Ks : List Mode.Cert} {Km : Mode.Cert} {E0 : Mode.Env} {X Pro : Ref → St → Prop}

/-- **The executor follows a node's reference run**: on the guest's advice it returns a valid
execution within leanVM's limits, committing no more cells than the reference. -/
theorem execute_ref (G : ExecGaps Ks Km E0 X Pro) {r : Ref} (hr : r.Ok) (hn : r.n ≤ maxSteps) :
    ∃ t, execute guestProgram r.input r.adv = .ok t ∧ ValidExecution guestProgram r.input t ∧
      WithinLimits t ∧ t.committedSize ≤ 2 ^ 30 := by
  have hκ : r.κ ≤ 28 := logMemorySize_le_28 (e := r.exec) hr.size
  have hmain : r.adv.mainFrame < maxCells := by
    show Data.adviceMainFrame < maxCells
    decide
  obtain ⟨tab, T, hT, hspec, hmc, hms⟩ := G.certs.spec
  obtain ⟨t, he, hv, -, -, -, -, hsz⟩ := execute_complete_guest (prog := guestProgram) (Ks := Ks) (Km := Km)
    (E0 := E0)
    (Ct := CoreMode.ctOfS r.img tab E0 T) (Q := guestQ tab E0 T r.img) (X := X r) (Pro := Pro r) hκ hn hr.valid guest_decodable hmain
    (fun C hC ↦ progOk_of G.certs hC)
    (fun C hC K hK ↦ frameSpec_guest (hspec K hK) hC rfl ((progOk_of G.certs hC).ok K hK) r.img (OnRun X r)
      hκ (fun s h ↦ ⟨r.n, h.2.2⟩) (fun Cf hCf he ↦ G.core r hr K hK Cf (hT Cf hCf) he)
      (fun Cf hCf he ↦ G.placed r hr K hK Cf (hT Cf hCf) he)
      (fun s op s1 s' hY hop e1 hm e ↦ G.usedOp r hr C hC s op s1 s' hY hop e1 hm e))
    (ctOfS_none (hspec Km G.certs.main) hmc hms r.img)
    (fun C hC ↦
      { hint := fun s hX hs hon pre h post hp s1 e hm hin ↦ by
          have hh : h ∈ (C.hints[s.pc]?).getD [] := by rw [hp]; simp
          cases ha : isAllocHint h
          · cases hw : isWitnessHint h
            · exact G.hintComputed r hr C hC s h ⟨hX, hs, hon⟩ hh ha hw s1 hm hin
            · exact G.hintWitness r hr C hC s ⟨hX, hs, hon⟩ pre h post hp s1 e hm hw hin
          · exact G.hintAlloc r hr C hC s ⟨hX, hs, hon⟩ pre h post hp s1 e hm ha hin
        res := prem_res (G.res r hr)
        term := fun K hK s hX hs hon hpc hw ↦
          term_of_ref_entry G.term hr hK (G.certs.termFr K hK) ⟨hX, hs, hon⟩ hpc hw
        ref := fun s op hX hs hon hop ↦ G.ref r hr C hC s op ⟨hX, hs, hon⟩ hop
        xo := fun s op s1 s' hX hs hon hop e1 hm hmo e ↦
          G.keepOp r hr C hC s op s1 s' ⟨hX, hs, hon⟩ hop e1 hm hmo e })
    (fun C hC s op hX hP hs hon hop ↦ G.pro r hr C hC s op ⟨hX, hs, hon⟩ hP hop)
    (fun C m hC hm ↦ G.init r hr C m hC hm) (G.used r hr)
  have hc : t.committedSize ≤ 2 ^ 30 := hsz.trans hr.size
  exact ⟨t, he, hv, ⟨(execute_sound_size he).2.1, (logMemorySize_le_28 (e := t) hc).trans (by decide)⟩,
    hc⟩

/-- **The executor is complete on the guest**: for every node meeting `NodeRelation`, within the
limits, its children acceptable and within the budget, the executor run on the guest's advice
returns a valid execution of the guest on the statement's digest, within leanVM's limits and of
committed size at most `2^30`. -/
theorem execute_guest_complete (G : ExecGaps Ks Km E0 X Pro) :
    ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
      (Budget.deployedBudget (vsBoundAt Count.vsWordsOs vkBound)).size (work s w) ≤ 2 ^ 30 →
      ∃ t, execute guestProgram (publicInputOf (statementDigest iv s)) (honestAdvice iv s w) = .ok t ∧
        ValidExecution guestProgram (publicInputOf (statementDigest iv s)) t ∧ WithinLimits t ∧
        t.committedSize ≤ 2 ^ 30 := by
  intro iv s w hrel hlim hok hbs
  obtain ⟨r, rfl, rfl, rfl, hr, hn⟩ := G.refRun iv s w hrel hlim hok hbs
  exact execute_ref G hr hn

/-- **A node within the deployed limits is within the budget**, its children acceptable. -/
theorem budget_of_limits {iv : Digest256} {s : NodeStatement} {w : NodeWitness}
    (hlim : DeployedLimitsB s w) (held : SignatureClaimsHeld s w) (hok : ChildrenOk bytecode iv w) :
    (Budget.deployedBudget (vsBoundAt Count.vsWordsOs vkBound)).size (work s w) ≤ 2 ^ 30 :=
  (Budget.deployedBudget_size_mono (work s w) fun (p : ℕ × ℕ) hp ↦ by
    obtain ⟨ch, hch, rfl⟩ :=
      List.mem_map.mp (show p ∈ w.children.map (childShape bytecode) from hp)
    obtain ⟨h1, h2, h3, h4⟩ := Functions.Main.childShape_bounds End.bytecode_length hok hch
    exact (Budget.vsBoundAt_eq_deployedBvAt h1 h2 h3 h4).le).trans (Budget.size_le hlim held)

/-- **The guest's completeness in the random-permutation model, with the executor's execution**:
the execution the executor returns on the guest's advice, proved by the honest prover at an inverse
rate `2^ρ`, `1 ≤ ρ ≤ 4`, with at most `2^64` nonces, is rejected with probability at most
`completenessError fuel + rpmError (completenessPermCalls fuel)` (`RpmVcv.completenessRpm`). -/
theorem aggregate_complete_exec (G : ExecGaps Ks Km E0 X Pro) {iv : Digest256} {s : NodeStatement}
    {w : NodeWitness} (hrel : NodeRelation bytecode iv s w) (hlim : GuestLimits s w)
    (hok : ChildrenOk bytecode iv w)
    (hbudget : (Budget.deployedBudget (vsBoundAt Count.vsWordsOs vkBound)).size (work s w) ≤ 2 ^ 30) :
    ∃ t, execute guestProgram (publicInputOf (statementDigest iv s)) (honestAdvice iv s w) = .ok t ∧
      ValidExecution guestProgram (publicInputOf (statementDigest iv s)) t ∧
      ∀ ρ fuel, 1 ≤ ρ ∧ ρ ≤ 4 → fuel ≤ 2 ^ 64 →
        Pr{let v ← verifierCompletenessExperimentWithHash
            (fun prog input t ρ fuel ↦
              some <$> LeanVM.Protocol.EndToEnd.Complete.honestComp prog input t ρ fuel)
            guestProgram (publicInputOf (statementDigest iv s)) t ρ fuel}[v = false] ≤
          completenessError fuel + rpmError (completenessPermCalls fuel) := by
  obtain ⟨t, he, hv, hl, hsz⟩ := execute_guest_complete G iv s w hrel hlim hok hbudget
  exact ⟨t, he, hv, fun _ _ hρ hfuel ↦ Prover.honestComp_complete hv hl hsz hρ hfuel⟩

end

/-! ## The executor's run on an advice generator -/

/-- The guest program's run on a node: the executor on the statement's digest, with the advice the
generator makes from the statement and the witness. -/
def guestRun (advice : Digest256 → NodeStatement → NodeWitness → Advice) (statement : NodeStatement)
    (witness : NodeWitness) : Except (ℕ × Fault) (Execution guestProgram) :=
  execute guestProgram (PublicInput.ofDigest (statementDigest (deployedIv guestProgram) statement))
    (advice (deployedIv guestProgram) statement witness)

/-- **The executor runs the guest program to completion on the advice**, within `2^30` committed
cells, on every node `GuestExecutionComplete` covers. -/
def AdviceComplete (advice : Digest256 → NodeStatement → NodeWitness → Advice) : Prop :=
  ∀ statement witness,
    NodeRelation (bytecodeWords guestProgram) (deployedIv guestProgram) statement witness →
    DeployedLimits statement witness →
    ∃ execution, guestRun advice statement witness = .ok execution ∧
      ValidExecution guestProgram
        (PublicInput.ofDigest (statementDigest (deployedIv guestProgram) statement)) execution ∧
      WithinLimits execution ∧ execution.committedSize ≤ 2 ^ 30

end

end LeanVM.Guest.EndExec
