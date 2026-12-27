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
public import Security.GuestCompleteness
import LeanVM.Guest.Child.Agree
import LeanVM.Guest.Start
import LeanVM.Facts.CommittedSize

/-!
# The executor on the guest, through the back end

`Complete.program_exec_complete` runs every checked program with its hints (`World.Checked`, `World.Hoists`), on the
advice it assembles, wherever a core run of `main` meets its hypotheses (`RunHyps`, `ExecHyps`). At the guest:

* `BackendOk W a`: the world `W` of the guest is checked, `a` is its code with hints, `a`'s program is the statement's
  `guestProgram` and its advice the statement's (`Data.adviceMainFrame`, `Data.adviceHints`);
* `RunOk W keyed`: every node with `NodeRelation`, within `GuestLimits`, its children accepted
  and within the deployed budget has a core run of `main` meeting the executor's hypotheses on
  the statement's streams (`guestStreams`), within the budget's words and, for every choice of
  the temporaries, its counts within the budget's instructions.

From them `execute_guest_of`: the executor's run of `guestProgram` on the statement's advice is a
valid execution within `2^30` committed cells (`committedSize_le`), and
`guestExecution_complete_of`: `Security/`'s `GuestExecutionComplete`, a node `NodeRelation` admits
under the deployed IV having children the guest accepts (`Child.acceptableChildren`), the deployed
limits within the budget (`budget_of_limits`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Node
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Compiler LeanVM.Compiler.Complete
open LeanVM.Guest.End (hdrOf bytecode work publicInputOf)
open LeanVM.Guest.B1.VerifySub (vsBoundAt vkBound)
open LeanVM.Guest.Completeness

@[expose] public section

/-- **The deployed budget.** -/
noncomputable abbrev deployedB : End.Budget := Budget.deployedBudget (vsBoundAt Count.vsWordsOs vkBound)

/-- **A node within the deployed limits is within the budget**, its children acceptable. -/
theorem budget_of_limits {iv : Digest256} {s : NodeStatement} {w : NodeWitness}
    (hlim : DeployedLimitsB s w) (held : SignatureClaimsHeld s w) (heldLeanPcs : LeanPcsStatementsHeld s w)
    (hok : ChildrenOk bytecode iv w) :
    deployedB.size (work s w) ≤ 2 ^ 30 :=
  (Budget.deployedBudget_size_mono (work s w) fun (p : ℕ × ℕ) hp ↦ by
    obtain ⟨ch, hch, rfl⟩ :=
      List.mem_map.mp (show p ∈ w.children.map (childShape bytecode) from hp)
    obtain ⟨h1, h2, h3, h4⟩ := B1.Main.childShape_bounds End.bytecode_length hok hch
    exact (Budget.vsBoundAt_eq_deployedBvAt h1 h2 h3 h4).le).trans (Budget.size_le hlim held heldLeanPcs)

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
  rw [Execution.committedSize_eq_clog]
  simp only [End.sizeOf]
  have := hh .xor; have := hh .mulNative; have := hh .setConstant; have := hh .deref
  have := hh .jump
  omega

/-! ## What the executor theorem needs at the guest -/

/-- **The guest through the back end**: the world `W` is checked, `a` is its code with hints, `a`'s program is the
statement's `guestProgram` and its advice the statement's. -/
structure BackendOk {κ₀ : ℕ} (W : World κ₀) (a : Assembled) : Prop where
  checked : W.Checked
  hoists : W.Hoists a
  program : a.program W.logSize W.hl = guestProgram
  mainFrame : a.mainFrame = Data.adviceMainFrame
  hints : a.hints.toList.map (fun q => (q.1, q.2.map execHint)) = Data.adviceHints

/-- **The core runs of the guest's nodes**: on every node with `NodeRelation`, within
`GuestLimits`, its children accepted and within the deployed budget, a run of `main` meeting the
executor's hypotheses on the statement's streams, within the budget's words, its counts within the
budget's instructions at every choice of the temporaries. -/
def RunOk {κ₀ : ℕ} (W : World κ₀) (keyed : FnId → Bool) : Prop :=
  ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
    deployedB.size (work s w) ≤ 2 ^ 30 →
    ∃ (T : Tree) (M : MemoryImage (logMem (T.total W.fsB))),
      RunHyps W (hdrOf (statementDigest iv s)) T M ∧
      ExecHyps W keyed (hdrOf (statementDigest iv s)) T M (guestStreams bytecode iv s w) ∧
      T.total W.fsB ≤ deployedB.words.eval (work s w) ∧
      ∀ ν op, W.progCost keyed (reT W T ν) op + prologueOps W op ≤ (deployedB.instrs op).eval (work s w)

/-! ## The executor on the guest -/

variable {κ₀ : ℕ} {W : World κ₀} {a : Assembled} {keyed : FnId → Bool}

/-- **The executor runs the guest on the statement's advice**: on every node with
`NodeRelation`, within `GuestLimits`, its children accepted and within the deployed budget, a
valid execution within `2^30` committed cells. -/
theorem execute_guest_of (hB : BackendOk W a) (hR : RunOk W keyed) :
    ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
      deployedB.size (work s w) ≤ 2 ^ 30 →
      ∃ t, Prover.Exec.execute guestProgram (publicInputOf (statementDigest iv s))
          (guestAdvice bytecode iv s w) = .ok t ∧
        ValidExecution guestProgram (publicInputOf (statementDigest iv s)) t ∧
        t.committedSize ≤ 2 ^ 30 := by
  intro iv s w hrel hlim hok hbs
  obtain ⟨hW, hp, hprog, hmf, hh⟩ := hB
  obtain ⟨T, M, hRH, hEH, hw, hc⟩ := hR iv s w hrel hlim hok hbs
  have hadv : advOf a (guestStreams bytecode iv s w) = guestAdvice bytecode iv s w := by
    simp only [advOf, guestAdvice, hmf, hh]
  have key := program_exec_complete a W hp hW keyed _ T M hRH _ hEH
    (publicInputOf (statementDigest iv s)) rfl rfl
  rw [hadv, hprog] at key
  obtain ⟨ν, t, he, hv, hcnt, hlog⟩ := key
  refine ⟨t, he, hv, (committedSize_le (hlog.trans (End.logMem_mono hw))
    fun op ↦ (hcnt op).trans (hc ν op)).trans hbs⟩

/-- **`Security/`'s `GuestExecutionComplete`** at a world of the guest through the back end whose
nodes have core runs: a node `NodeRelation` admits under the deployed IV has children the guest
accepts (`Child.acceptableChildren`), so, within the deployed limits, it is within the budget and the
executor runs the guest on it. -/
theorem guestExecution_complete_of (hB : BackendOk W a) (hR : RunOk W keyed) :
    GuestExecutionComplete := fun s w hrel hlim ↦
  have hok := Child.acceptableChildren End.bytecode_length hrel
  have ⟨t, he, hv, hsz⟩ := execute_guest_of hB hR _ s w hrel
    (GuestLimits.of_limits (hlim.toB hrel) hrel.signatureClaimsHeld hrel.leanPcsStatementsHeld)
    hok (budget_of_limits (hlim.toB hrel) hrel.signatureClaimsHeld hrel.leanPcsStatementsHeld hok)
  ⟨t, he, hv, hsz⟩

end
end LeanVM.Guest.EndExec
