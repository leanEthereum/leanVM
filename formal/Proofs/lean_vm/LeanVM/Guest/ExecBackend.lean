/-
  LeanVM.Guest.ExecBackend

  The executor runs the guest to completion on the statement's advice, from the executor's
  completeness on the back end's programs (`Complete.program_exec_complete`), at a world of the
  guest through the back end and the core runs of its nodes.
-/

module

public import LeanVM.Compiler.Complete.ExecDone
public import LeanVM.Guest.Budget.Fits
public import LeanVM.Guest.Budget.ClosedN
public import LeanVM.Guest.B1.Main.VerifySubGoals
public import LeanVM.Guest.Child.Collision
public import LeanVM.Guest.HonestChildren
public import Statement.LeanVmGuestCompleteness

/-!
# The executor on the guest, through the back end

`Complete.program_exec_complete` runs every program the checked back end accepts, on the advice
it assembles, wherever a core run of `main` meets its hypotheses (`RunHyps`, `ExecHyps`). At the
guest:

* `BackendOk W a`: the back end compiles the guest's traced program to the assembled program
  `a`, its world `W` accepted by the checked back end; `a`'s program is the statement's
  `guestProgram` and its advice the statement's (`Data.adviceMainFrame`, `Data.adviceHints`);
* `RunOk W keyed`: every node with `NodeRelation`, within `GuestLimits`, its children accepted
  and within the deployed budget has a core run of `main` meeting the executor's hypotheses on
  the statement's streams (`guestStreams`), within the budget's words and, for every choice of
  the temporaries, its counts within the budget's instructions.

From them `execute_guest_of`: the executor's run of `guestProgram` on the statement's advice is a
valid execution within `2^30` committed cells (`committedSize_le`), and
`guestExecution_complete_of`: `Statement/`'s `GuestExecutionComplete`, the children accepted or
one exhibiting a collision (`Child.acceptableChildren_or_collide`), the deployed limits within the
budget (`budget_of_limits`). The same gives the guest's completeness within the deployed budget
(`guestComplete_of`) and, with no collision alternative, on children
carrying honest proofs (`guestExecution_complete_on_honest_children_of`) or the honest prover's
proofs the deployed verifier accepts (`guestExecution_complete_on_verified_honest_children_of`).
`guestProve_complete`: where `guestExecution` returns an execution, the guest's prover's proof is
the honest prover's proof of it.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Node
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Compiler LeanVM.Compiler.Complete
open LeanVM.Guest.End (hdrOf bytecode work publicInputOf)
open LeanVM.Guest.B1.VerifySub (vsBoundAt vkBound)
open LeanVM.Guest.Completeness
open scoped ENNReal

@[expose] public section

/-- **The deployed budget.** -/
noncomputable abbrev deployedB : End.Budget := Budget.deployedBudget (vsBoundAt Count.vsWordsOs vkBound)

/-- **A node within the deployed limits is within the budget**, its children acceptable. -/
theorem budget_of_limits {seed : Digest} {s : NodeStatement} {w : NodeWitness}
    (hlim : DeployedLimitsB s w) (held : SignatureClaimsHeld s w) (hok : ChildrenOk bytecode seed w) :
    deployedB.size (work s w) ≤ 2 ^ 30 :=
  (Budget.deployedBudget_size_mono (work s w) fun (p : ℕ × ℕ) hp ↦ by
    obtain ⟨ch, hch, rfl⟩ :=
      List.mem_map.mp (show p ∈ w.children.map (childShape bytecode) from hp)
    obtain ⟨h1, h2, h3, h4⟩ := B1.Main.childShape_bounds End.bytecode_length hok hch
    exact (Budget.vsBoundAt_eq_deployedBvAt h1 h2 h3 h4).le).trans (Budget.size_le hlim held)

/-- **An execution's committed size within `sizeOf`**: its memory's log-size within `words`',
its counts within `instrs`. -/
theorem committedSize_le {t : Execution guestProgram} {words : ℕ} {instrs : Opcode → ℕ}
    (hm : t.logMemorySize ≤ logMem words) (hi : ∀ op, t.opcodeCount op ≤ instrs op) :
    t.committedSize ≤ End.sizeOf words instrs := by
  have hh : ∀ op, 2 ^ Nat.clog 2 (t.opcodeCount op) ≤ 2 ^ Nat.clog 2 (instrs op) := fun op ↦
    Nat.pow_le_pow_right (by norm_num) (Nat.clog_mono_right 2 (hi op))
  have hk : 2 ^ max (Nat.clog 2 (t.opcodeCount .keccak)) 9 ≤ 2 ^ max (Nat.clog 2 (instrs .keccak)) 9 :=
    Nat.pow_le_pow_right (by norm_num) (max_le_max (Nat.clog_mono_right 2 (hi .keccak)) le_rfl)
  have hm' : 2 ^ t.logMemorySize ≤ 2 ^ logMem words := Nat.pow_le_pow_right (by norm_num) hm
  simp only [Execution.committedSize, End.sizeOf]
  have := hh .xor; have := hh .mulNative; have := hh .setConstant; have := hh .deref
  have := hh .jump
  omega

/-! ## What the executor theorem needs at the guest -/

/-- **The guest through the back end**: the back end compiles a traced program to `a`, `W`'s
program its own with the constant parameters, the checked back end accepting it; `a` is of
`2^logSize` slots, its program the statement's `guestProgram`, its advice the statement's. -/
def BackendOk {κ₀ : ℕ} (W : World κ₀) (a : Assembled) : Prop :=
  (∃ p, compileTraced p = .ok a ∧ W.p = withConstTable p) ∧
    compileChecked W.p = .ok (W.fns, W.slots) ∧ a.size = 2 ^ W.logSize ∧
    a.program W.logSize W.hl = guestProgram ∧ a.mainFrame = Data.adviceMainFrame ∧
    a.hints.toList.map (fun q => (q.1, q.2.map execHint)) = Data.adviceHints

/-- **The core runs of the guest's nodes**: on every node with `NodeRelation`, within
`GuestLimits`, its children accepted and within the deployed budget, a run of `main` meeting the
executor's hypotheses on the statement's streams, within the budget's words, its counts within the
budget's instructions at every choice of the temporaries. -/
def RunOk {κ₀ : ℕ} (W : World κ₀) (keyed : String → Bool) : Prop :=
  ∀ seed s w, NodeRelation bytecode seed s w → GuestLimits s w → ChildrenOk bytecode seed w →
    deployedB.size (work s w) ≤ 2 ^ 30 →
    ∃ (T : Tree) (M : MemoryImage (logMem (T.total W.fsB))),
      RunHyps W (hdrOf (statementDigest seed s)) T M ∧
      ExecHyps W keyed (hdrOf (statementDigest seed s)) T M (guestStreams bytecode seed s w) ∧
      T.total W.fsB ≤ deployedB.words.eval (work s w) ∧
      ∀ ν op, W.progCost keyed (reT W T ν) op + prologueOps W op ≤ (deployedB.instrs op).eval (work s w)

/-! ## The executor on the guest -/

variable {κ₀ : ℕ} {W : World κ₀} {a : Assembled} {keyed : String → Bool}

/-- **The executor runs the guest on the statement's advice**: on every node with
`NodeRelation`, within `GuestLimits`, its children accepted and within the deployed budget, a
valid execution within `2^30` committed cells. -/
theorem execute_guest_of (hB : BackendOk W a) (hR : RunOk W keyed) :
    ∀ seed s w, NodeRelation bytecode seed s w → GuestLimits s w → ChildrenOk bytecode seed w →
      deployedB.size (work s w) ≤ 2 ^ 30 →
      ∃ t, Prover.Exec.execute guestProgram (publicInputOf (statementDigest seed s))
          (guestAdvice bytecode seed s w) = .ok t ∧
        ValidExecution guestProgram (publicInputOf (statementDigest seed s)) t ∧
        t.committedSize ≤ 2 ^ 30 := by
  intro seed s w hrel hlim hok hbs
  obtain ⟨⟨p, hp, hWp⟩, hW, hs, hprog, hmf, hh⟩ := hB
  obtain ⟨T, M, hRH, hEH, hw, hc⟩ := hR seed s w hrel hlim hok hbs
  have hadv : advOf a (guestStreams bytecode seed s w) = guestAdvice bytecode seed s w := by
    simp only [advOf, guestAdvice, hmf, hh]
  have key := program_exec_complete p a hp W hWp hW hs keyed _ T M hRH _ hEH
    (publicInputOf (statementDigest seed s)) rfl rfl
  rw [hadv, hprog] at key
  obtain ⟨ν, t, he, hv, hcnt, hlog⟩ := key
  refine ⟨t, he, hv, (committedSize_le (hlog.trans (End.logMem_mono hw))
    fun op ↦ (hcnt op).trans (hc ν op)).trans hbs⟩

/-- **`Statement/`'s `GuestExecutionComplete`** at a world of the guest through the back end whose
nodes have core runs: a node `NodeRelation` admits under the deployed seed, within the deployed
limits, has acceptable children, so it is within the budget and the executor runs the guest on
it, or a child's proof exhibits a Keccak-256 collision. -/
theorem guestExecution_complete_of (hB : BackendOk W a) (hR : RunOk W keyed) :
    Completeness.GuestExecutionComplete := fun s w hrel hlim ↦
  (Child.acceptableChildren_or_collide End.bytecode_length hrel).imp_left fun hok ↦
    execute_guest_of hB hR _ s w hrel (GuestLimits.of_limits (hlim.toB hrel) hrel.1) hok
      (budget_of_limits (hlim.toB hrel) hrel.1 hok)

/-- **The guest is complete within the deployed budget** (`GuestCompleteWithin deployedB`) at a
world of the guest through the back end whose nodes have core runs. -/
theorem guestComplete_of (hB : BackendOk W a) (hR : RunOk W keyed) : End.GuestCompleteWithin deployedB :=
  fun seed s w hrel hlim hok hbs ↦
    let ⟨t, _, hv, hsz⟩ := execute_guest_of hB hR seed s w hrel hlim hok hbs
    ⟨t, hv, hsz⟩

/-- **The executor runs the guest program to completion on the statement's advice on honest
children**, with no collision alternative: a node within the deployed limits whose children carry
honest proofs (`HonestChild`) has acceptable children (`acceptableChildren_of_honest`). -/
theorem guestExecution_complete_on_honest_children_of (hB : BackendOk W a) (hR : RunOk W keyed)
    (s : NodeStatement) (w : NodeWitness)
    (hrel : NodeRelation (bytecodeWords guestProgram) (deployedSeed guestProgram) s w)
    (hlim : DeployedLimits s w) (hon : ∀ child ∈ w.children, HonestChild child) :
    ∃ execution, guestExecution guestProgram s w = .ok execution ∧
      ValidExecution guestProgram
        (PublicInput.ofDigest (statementDigest (deployedSeed guestProgram) s)) execution ∧
      execution.committedSize ≤ 2 ^ 30 :=
  have hok := acceptableChildren_of_honest hrel hon
  execute_guest_of hB hR _ s w hrel (GuestLimits.of_limits (hlim.toB hrel) hrel.1) hok
    (budget_of_limits (hlim.toB hrel) hrel.1 hok)

/-- **The executor runs the guest program to completion on the statement's advice on children
carrying the honest prover's proofs that the deployed verifier accepts**, with no collision
alternative: each child's fresh claim is true (`freshClaim_holds_of_leanVmVerifier`), so it is a
`HonestChild`. -/
theorem guestExecution_complete_on_verified_honest_children_of (hB : BackendOk W a)
    (hR : RunOk W keyed) (s : NodeStatement) (w : NodeWitness)
    (hrel : NodeRelation (bytecodeWords guestProgram) (deployedSeed guestProgram) s w)
    (hlim : DeployedLimits s w)
    (hon : ∀ child ∈ w.children,
      let input := PublicInput.ofDigest (statementDigest (deployedSeed guestProgram) child.statement)
      (∃ (execution : Execution guestProgram) (ρ : ℕ),
        LeanVM.Prover.prove (m := Id) keccakF1600 guestProgram input execution ρ (2 ^ 35) =
          some child.proof) ∧
      leanVmVerifier (m := Id) keccakF1600 guestProgram input child.proof = true) :
    ∃ execution, guestExecution guestProgram s w = .ok execution ∧
      ValidExecution guestProgram
        (PublicInput.ofDigest (statementDigest (deployedSeed guestProgram) s)) execution ∧
      execution.committedSize ≤ 2 ^ 30 :=
  guestExecution_complete_on_honest_children_of hB hR s w hrel hlim fun child hc ↦
    ⟨Completeness.freshClaim_holds_of_leanVmVerifier hrel hc (hon child hc).2, (hon child hc).1⟩

open OracleComp OracleSpec in
/-- **The guest's prover makes the honest prover's proof of its execution**: where `guestExecution`
returns `t`, `guestProve`'s proof is rejected or not made exactly as the honest prover's proof of
`t` (`Completeness`), for any program `guest`. -/
theorem guestProve_complete {guest : LeanIsaProgram} {s : NodeStatement} {w : NodeWitness}
    {t : Execution guest} (he : guestExecution guest s w = .ok t)
    (hv : ValidExecution guest (PublicInput.ofDigest (statementDigest (deployedSeed guest) s)) t)
    (hsz : t.committedSize ≤ 2 ^ 30) {ρ : ℕ} (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hC : LeanVM.Completeness) :
    let input := PublicInput.ofDigest (statementDigest (deployedSeed guest) s)
    Pr{let accepted ← Common.runWithRandomPermutation (do
        match ← guestProve Common.queryPermutation guest s w ρ (2 ^ 35) with
        | none => pure false
        | some proof => leanVmVerifier Common.queryPermutation guest input proof)}[
        accepted = false] ≤ (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  have hp : guestProve Common.queryPermutation guest s w ρ (2 ^ 35) =
      LeanVM.Prover.prove Common.queryPermutation guest
        (PublicInput.ofDigest (statementDigest (deployedSeed guest) s)) t ρ (2 ^ 35) := by
    simp only [guestProve, he]
  intro input
  rw [hp]
  exact hC _ _ t ρ hv hsz hρ

end
end LeanVM.Guest.EndExec
