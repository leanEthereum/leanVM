/-
  LeanVM.Guest.Budget.Fits

  The deployed limits' caps keep the deployed budget's size within `2^30` and the coverage table
  below `2^23`.
-/

module

public import LeanVM.Guest.Budget.ClosedN
public import LeanVM.Guest.Count.Deployed
import LeanVM.Guest.B1.Main.Plan
public import LeanVM.Guest.GuestConst
public import Statement.Prover.Execute
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Bytecode
import Clean.Circuit.Basic

/-!
# The nodes within the deployed limits

The deployed budget (`deployedBudget deployedBvAt`: `Count.deployedWords`, `Count.deployedInstrs`)
is linear in the counts of `work`, each child charged at most at the largest opening arm, `μ = 30`
(`deployedBvAt_le`, `childShape_le_childMax`). `DeployedLimits` caps the children, their claims, the
raw signatures and the blob matrix's rows; the coverage table is `coverageSlots`
(`B1.Main.planSlots_eq`), and the declared claims are at most it (`declared_le`, the
sub-multisets of `SignatureClaimsHeld`). At the caps, the words are at most `2^25` (so the memory is `2^25` words) and each opcode's instructions at most
`2^instrLog op` (`words_le`, `instrs_le`), so the size is at most `2^30` (`size_le`), the instructions within the executor's step limit
(`steps_le`), and the coverage
table below `2^23` (`GuestLimits.of_limits`), what the executor's completeness on the guest needs (`EndExec.execute_guest_complete`).
-/

namespace LeanVM.Guest.Budget

open LeanVM.Guest.Completeness
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Node LeanVM.Protocol
open LeanVM.Guest.End (work bytecode)

@[expose] public section

/-- A list's entries within `M` bound its entries by index. -/
theorem getD_le_of_forall {l : List ℕ} {M : ℕ} (h : ∀ x ∈ l, x ≤ M) (i : ℕ) : l.getD i 0 ≤ M := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => exact Nat.zero_le _
  | some x => exact h x (List.mem_of_getElem? hi)

/-- The children's charges, each within `M`. -/
theorem shapes_sum_le {ps : List (ℕ × ℕ)} (f : ℕ → ℕ → ℕ) {M : ℕ} (hf : ∀ μ r, f μ r ≤ M) :
    (ps.map fun p ↦ f p.1 p.2).sum ≤ ps.length * M := by
  have h := List.sum_le_length_nsmul (ps.map fun p ↦ f p.1 p.2) M (by
    intro x hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    exact hf p.1 p.2)
  rwa [List.length_map, smul_eq_mul] at h

/-- `verify_sub`'s instructions of each opcode at the largest opening arm. -/
noncomputable def childMax : Opcode → ℕ
  | .xor => cmXor | .mulNative => cmMul | .setConstant => cmSet | .deref => cmDeref
  | .jump => cmJump | .keccak => cmKeccak

theorem childShape_le_childMax (op : Opcode) (μ r : ℕ) :
    (Count.deployedInstrs op).childShape μ r ≤ childMax op := by
  cases op <;> exact getD_le_of_forall (by decide) (μ - 20)

/-- The log of the bound on each opcode's instructions at the deployed limits' caps. -/
def instrLog : Opcode → ℕ
  | .xor => 23 | .mulNative => 23 | .setConstant => 23 | .deref => 24 | .jump => 21 | .keccak => 22

section

variable {s : NodeStatement} {w : NodeWitness}

/-- The fields of `work` the bounds read. -/
theorem work_fields (held : SignatureClaimsHeld s w) (hno : B1.Main.NoOther w) :
    (work s w).declared = s.claims.xmss.length + s.claims.sphincs.length ∧
      (work s w).coverage = coverageSlots w ∧
      (work s w).rawXmss = w.xmssSignatures.length ∧
      (work s w).rawSphincs = w.sphincsSignatures.length ∧
      (work s w).rawDa = (w.daMatrix.map fun _ ↦ 1).getD 0 ∧
      (work s w).rawDaRows = (w.daMatrix.map fun p ↦ p.2.rows.length).getD 0 ∧
      (work s w).rawDaPad = (w.daMatrix.map fun _ ↦ LeanDa.maxRows).getD 0 ∧
      (work s w).children = w.children.length ∧
      (work s w).childClaims = (w.children.map fun child ↦
        child.statement.claims.xmss.length + child.statement.claims.sphincs.length).sum ∧
      (work s w).childShapes.length = w.children.length :=
  ⟨rfl, B1.Main.planSlots_eq held hno, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [work]⟩

/-- The blob matrix checked directly: at most one, of at most `DA_MAX_ROWS` rows (`LeanDa.maxRows`),
padded to `DA_MAX_ROWS`. -/
theorem da_le (hlim : DeployedLimitsB s w) :
    (w.daMatrix.map fun _ ↦ 1).getD 0 ≤ 1 ∧
      (w.daMatrix.map fun p ↦ p.2.rows.length).getD 0 ≤ guest_const% DA_MAX_ROWS ∧
      (w.daMatrix.map fun _ ↦ LeanDa.maxRows).getD 0 ≤ guest_const% DA_MAX_ROWS := by
  rcases h : w.daMatrix with _ | p
  · simp
  · have hr : p.2.rows.length ≤ guest_const% DA_MAX_ROWS := hlim.atMostMaxRows p (Option.mem_def.mpr h)
    exact ⟨le_rfl, hr, by simp [LeanDa.maxRows, LeanDa.logMaxRows]⟩

/-- The coverage table at the caps. -/
theorem coverageSlots_le (hlim : DeployedLimitsB s w) : coverageSlots w ≤ 2048 + 512 + 2 ^ 17 := by
  have := hlim.atMost2048Xmss; have := hlim.atMost512Sphincs; have := hlim.atMost2Pow17ChildClaims
  unfold coverageSlots
  omega

/-- The declared claims, at most the claims held (`SignatureClaimsHeld`'s sub-multisets). -/
theorem declared_le (held : SignatureClaimsHeld s w) (hno : B1.Main.NoOther w) :
    s.claims.xmss.length + s.claims.sphincs.length ≤ coverageSlots w := by
  have h1 := List.Subperm.length_le held.2.2.2.2.1
  have h2 := List.Subperm.length_le held.2.2.2.2.2
  rw [hno.1] at h1
  rw [hno.2] at h2
  simp only [List.length_append, List.length_map, List.length_flatten, List.map_map,
    Function.comp_def, List.length_nil] at h1 h2
  simp only [coverageSlots, List.sum_map_add]
  omega

/-- **The deployed budget's words at the caps**, a child charged at the largest arm. -/
theorem words_le (hlim : DeployedLimitsB s w) (held : SignatureClaimsHeld s w) :
    (Count.deployedWords deployedBvAt).eval (work s w) ≤ 2 ^ 25 := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := work_fields held hlim.noOtherCells
  obtain ⟨d1, d2, d3⟩ := da_le hlim
  have := declared_le held hlim.noOtherCells; have := coverageSlots_le hlim
  have := hlim.children_le_sixteen; have := hlim.atMost2Pow17ChildClaims
  have := hlim.atMost2048Xmss; have := hlim.atMost512Sphincs
  have hb := shapes_sum_le (ps := (work s w).childShapes) deployedBvAt deployedBvAt_le
  simp only [End.Linear.eval, Count.deployedWords, deployedBvMax] at hb ⊢
  omega

/-- **The deployed budget's instructions of each opcode at the caps**, a child charged at the
largest arm. -/
theorem instrs_le (hlim : DeployedLimitsB s w) (held : SignatureClaimsHeld s w) (op : Opcode) :
    (Count.deployedInstrs op).eval (work s w) ≤ 2 ^ instrLog op := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := work_fields held hlim.noOtherCells
  obtain ⟨d1, d2, d3⟩ := da_le hlim
  have := declared_le held hlim.noOtherCells; have := coverageSlots_le hlim
  have := hlim.children_le_sixteen; have := hlim.atMost2Pow17ChildClaims
  have := hlim.atMost2048Xmss; have := hlim.atMost512Sphincs
  have hb := shapes_sum_le (ps := (work s w).childShapes) (Count.deployedInstrs op).childShape
    (childShape_le_childMax op)
  cases op <;>
    simp only [End.Linear.eval, Count.deployedInstrs, childMax, cmXor, cmMul, cmSet, cmDeref, cmJump, cmKeccak,
      instrLog] at hb ⊢ <;>
    omega

/-- **The deployed budget's size at the caps is at most `2^30`.** -/
theorem size_le (hlim : DeployedLimitsB s w) (held : SignatureClaimsHeld s w) :
    (deployedBudget deployedBvAt).size (work s w) ≤ 2 ^ 30 := by
  unfold End.Budget.size
  rw [Count.deployedBudget_words]
  simp only [Count.deployedBudget_instrs]
  refine (End.sizeOf_mono (words_le hlim held) (instrs_le hlim held)).trans ?_
  simp only [End.sizeOf, Memory.logMem, instrLog, guest_logSize, Nat.clog_pow 2 _ (by norm_num)]
  norm_num

/-- **The deployed budget's instructions at the caps are at most the executor's step limit**
(`Prover.Exec.maxSteps`), each opcode's within `2^instrLog op`. -/
theorem steps_le (hlim : DeployedLimitsB s w) (held : SignatureClaimsHeld s w) :
    (Count.deployedInstrs .xor).eval (work s w) + (Count.deployedInstrs .mulNative).eval (work s w) +
      (Count.deployedInstrs .setConstant).eval (work s w) + (Count.deployedInstrs .deref).eval (work s w) +
      (Count.deployedInstrs .jump).eval (work s w) + (Count.deployedInstrs .keccak).eval (work s w) ≤
      Prover.Exec.maxSteps := by
  have h1 := instrs_le hlim held .xor; have h2 := instrs_le hlim held .mulNative
  have h3 := instrs_le hlim held .setConstant; have h4 := instrs_le hlim held .deref
  have h5 := instrs_le hlim held .jump; have h6 := instrs_le hlim held .keccak
  simp only [instrLog] at h1 h2 h3 h4 h5 h6
  have hm : 2 ^ 23 + 2 ^ 23 + 2 ^ 23 + 2 ^ 24 + 2 ^ 21 + 2 ^ 22 ≤ Prover.Exec.maxSteps := by decide
  omega

/-- **A node within the deployed limits has its coverage table below `2^23`.** -/
theorem _root_.LeanVM.Guest.GuestLimits.of_limits (hlim : DeployedLimitsB s w)
    (held : SignatureClaimsHeld s w) : GuestLimits s w :=
  ⟨hlim, held, by have := coverageSlots_le hlim; omega⟩

end

end
end LeanVM.Guest.Budget
