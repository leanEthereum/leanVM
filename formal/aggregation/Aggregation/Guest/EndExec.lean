/-
  Aggregation.Guest.EndExec

  The executor runs the guest to completion on the guest's advice: the final chain, from the
  fields of `ExecGaps` (each proved in `EndExecFinal.lean`).
-/

module

public import Aggregation.Guest.EndExecGaps
public import Aggregation.Guest.CoreMode.Fam.Ref
public import Aggregation.Guest.EndRpm
public import Aggregation.Guest.Budget.Fits
public import Aggregation.Statement.LeanVmGuestCompleteness
public import Aggregation.Guest.CoreMode.Route
import all Aggregation.Guest.Data.Functions
import all Aggregation.Statement.Data.AdviceHints

/-!
# The executor on the guest

The chain: a node within the budget has a reference run (`ref_exists`, `CoreMode/Fam/Ref.lean`); the
executor run on the guest's advice (`honestAdvice`) follows it (`execute_complete_guest`, the
invariant `guestInv` and its rule `inv_rule_of_specs`, each function's frame interface `FnSpec`, the
core route's), so it returns a valid execution committing no
more cells than the reference, at most `2^30` (`execute_guest_complete`).

What the chain rests on (`EndExecGaps.lean`) is `ExecGaps Ks Km E0 X Pro`, for the core route's
certificates `Ks` (`main`'s `Km`, their program `E0`), the other tracks' invariant `X` (the witness
streams' cursor, the bump pointer, the frame-to-instance map) and the prologue's states `Pro`, each a
function of the node's reference run. Each field names the track that discharges it, and
`EndExecFinal.lean`'s `execGaps` proves every one. Proved there:
the memory's log-size at most `28` and the steps at most `maxSteps` from the committed size
(`logMemorySize_le_28`, `stepCount_le_maxSteps`) and `ProgOk` from the certificates (`progOk_of`);
here: the reference run (but `MainExactHyp`), every slot decoding (`guest_decodable`), `main`'s
frame and the executor's tables.

`AdviceComplete advice` is the executor's completeness on the guest for any advice generator, which
`EndExecFinal.lean` proves of `honestAdvice` and `ProverGuest.lean` carries to `Statement/`'s
`GuestExecutionComplete`, and `aggregate_complete_exec` the guest's completeness in the
random-permutation model with the executor's execution (`End.aggregate_complete_of`'s form). The
honest-children forms are in `EndExecHonest.lean`.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Node
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.End (hdrOf bytecode work publicInputOf)
open LeanVM.Guest.B1.VerifySub (vsBoundAt vkBound)
open LeanVM.Guest.Mode
open LeanVM.Prover.Exec
open scoped ENNReal

@[expose] public section

/-! ## The chain -/

section

variable {Ks : List Mode.Cert} {Km : Mode.Cert} {E0 : Mode.Env} {X Pro : Ref → St → Prop}

/-- **The executor follows a node's reference run**: on the guest's advice it returns a valid
execution within leanVM's limits, committing no more cells than the reference. -/
theorem execute_ref (G : ExecGaps Ks Km E0 X Pro) {r : Ref} (hr : r.Ok) :
    ∃ t, execute guestProgram r.input r.adv = .ok t ∧ ValidExecution guestProgram r.input t ∧
      WithinLimits t ∧ t.committedSize ≤ 2 ^ 30 := by
  have hκ : r.κ ≤ 28 := logMemorySize_le_28 (e := r.exec) hr.size
  have hn : r.n ≤ maxSteps := stepCount_le_maxSteps (e := r.exec) hr.valid hr.size
  have hmain : r.adv.mainFrame < maxCells := by
    show Data.adviceMainFrame < maxCells
    decide
  obtain ⟨tab, T, hT, hspec, hmc⟩ := G.certs.spec
  obtain ⟨t, he, hv, -, -, -, -, hsz⟩ := execute_complete_guest (prog := guestProgram) (Ks := Ks) (Km := Km)
    (E0 := E0)
    (Ct := CoreMode.ctOf r.img tab) (Q := guestQ tab T r.img) (X := X r) (Pro := Pro r) hκ hn hr.valid guest_decodable hmain
    (fun C hC ↦ progOk_of G.certs hC)
    (fun C hC K hK ↦ frameSpec_guest (hspec K hK) hC rfl ((progOk_of G.certs hC).ok K hK) r.img (OnRun X r)
      hκ (fun s h ↦ ⟨r.n, h.2.2⟩) (fun Cf hCf he ↦ G.core r hr K hK Cf (hT Cf hCf) he)
      (fun s op s1 s' hY hop e1 hm e ↦ G.used r hr { s' with steps := s'.steps + 1 }
        (G.keepOp r hr C hC s op s1 s' hY hop e1 hm e))) (CoreMode.ctOf_none (CoreMode.hcFind_none hmc))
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
        xo := fun s op s1 s' hX hs hon hop e1 hm e ↦ G.keepOp r hr C hC s op s1 s' ⟨hX, hs, hon⟩ hop e1 hm e })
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
    ∀ seed s w, NodeRelation bytecode seed s w → GuestLimits s w → ChildrenOk bytecode seed w →
      (Budget.deployedBudget (vsBoundAt Count.vsWordsOs vkBound)).size (work s w) ≤ 2 ^ 30 →
      ∃ t, execute guestProgram (publicInputOf (statementDigest seed s)) (honestAdvice seed s w) = .ok t ∧
        ValidExecution guestProgram (publicInputOf (statementDigest seed s)) t ∧ WithinLimits t ∧
        t.committedSize ≤ 2 ^ 30 := by
  intro seed s w hrel hlim hok hbs
  obtain ⟨r, rfl, rfl, rfl, hr⟩ := ref_exists G.mainExact seed s w hrel hlim hok hbs
  exact execute_ref G hr

/-- **A node within the deployed limits is within the budget**, its children acceptable. -/
theorem budget_of_limits {seed : Digest} {s : NodeStatement} {w : NodeWitness}
    (hlim : DeployedLimitsB s w) (held : SignatureClaimsHeld s w) (hok : ChildrenOk bytecode seed w) :
    (Budget.deployedBudget (vsBoundAt Count.vsWordsOs vkBound)).size (work s w) ≤ 2 ^ 30 :=
  (Budget.deployedBudget_size_mono (work s w) fun (p : ℕ × ℕ) hp ↦ by
    obtain ⟨ch, hch, rfl⟩ :=
      List.mem_map.mp (show p ∈ w.children.map (childShape bytecode) from hp)
    obtain ⟨h1, h2, h3, h4⟩ := B1.Main.childShape_bounds End.bytecode_length hok hch
    exact (Budget.vsBoundAt_eq_deployedBvAt h1 h2 h3 h4).le).trans (Budget.size_le hlim held)

/-- **The guest's completeness in the random-permutation model, with the executor's execution**:
the execution the executor returns on the guest's advice, proved by the honest prover at an inverse
rate `2^ρ`, `1 ≤ ρ ≤ 4`, with at most `2^64` nonces, is rejected with probability at most
`completenessError fuel + rpmError (completenessPermCalls fuel)` (`End.aggregate_complete_of`'s
form). -/
theorem aggregate_complete_exec (G : ExecGaps Ks Km E0 X Pro) {seed : Digest} {s : NodeStatement}
    {w : NodeWitness} (hrel : NodeRelation bytecode seed s w) (hlim : GuestLimits s w)
    (hok : ChildrenOk bytecode seed w)
    (hbudget : (Budget.deployedBudget (vsBoundAt Count.vsWordsOs vkBound)).size (work s w) ≤ 2 ^ 30) :
    ∃ t, execute guestProgram (publicInputOf (statementDigest seed s)) (honestAdvice seed s w) = .ok t ∧
      ValidExecution guestProgram (publicInputOf (statementDigest seed s)) t ∧
      ∀ ρ fuel, 1 ≤ ρ ∧ ρ ≤ 4 → fuel ≤ 2 ^ 64 →
        Pr{let v ← verifierCompletenessExperimentWithHash
            (fun prog input t ρ fuel ↦
              some <$> LeanVM.Protocol.EndToEnd.Complete.honestComp prog input t ρ fuel)
            guestProgram (publicInputOf (statementDigest seed s)) t ρ fuel}[v = false] ≤
          completenessError fuel + rpmError (completenessPermCalls fuel) := by
  obtain ⟨t, he, hv, hl, hsz⟩ := execute_guest_complete G seed s w hrel hlim hok hbudget
  exact ⟨t, he, hv, fun _ _ hρ hfuel ↦ Rpm.completenessRpm hv hl hsz hρ hfuel⟩

end

/-! ## The executor's run on an advice generator -/

/-- The guest program's run on a node: the executor on the statement's digest, with the advice the
generator makes from the statement and the witness. -/
def guestRun (advice : Digest → NodeStatement → NodeWitness → Advice) (statement : NodeStatement)
    (witness : NodeWitness) : Except (ℕ × Fault) (Execution guestProgram) :=
  execute guestProgram (PublicInput.ofDigest (statementDigest (deployedSeed guestProgram) statement))
    (advice (deployedSeed guestProgram) statement witness)

/-- **The executor runs the guest program to completion on the advice**, within `2^30` committed
cells, on every node `GuestExecutionComplete` covers, or a child's proof exhibits a Keccak-256
collision. -/
def AdviceComplete (advice : Digest → NodeStatement → NodeWitness → Advice) : Prop :=
  ∀ statement witness,
    NodeRelation (bytecodeWords guestProgram) (deployedSeed guestProgram) statement witness →
    DeployedLimits statement witness →
    (∃ execution, guestRun advice statement witness = .ok execution ∧
      ValidExecution guestProgram
        (PublicInput.ofDigest (statementDigest (deployedSeed guestProgram) statement)) execution ∧
      WithinLimits execution ∧ execution.committedSize ≤ 2 ^ 30) ∨
    ∃ child ∈ witness.children, Completeness.OpeningsCollide child.proof

end

end LeanVM.Guest.EndExec
