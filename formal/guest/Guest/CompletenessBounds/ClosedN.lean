/-
  Guest.CompletenessBounds.ClosedN

  The deployed budget with every number explicit: `verify_sub`'s words per child at its announced stack log, at the
  guest's 11 opening arms (`deployedBvAt`: the kernel's `Count.vsFixed` and the generated table `Count.osCs`,
  `Count.vsBoundAt_eq`), and completeness within a larger budget (`guestComplete_mono`).
-/

module

public import Guest.CompletenessBounds.DeployedBudget
public import Guest.Count.VsBound
public import Guest.AcceptableChild
public import Guest.KernelLit
public import Guest.Count.Deployed

namespace LeanVM.Guest.Budget

open LeanVM.Guest.Completeness

open LeanVM.Node LeanVM.Parameters
open LeanVM.Guest.End (GuestCompleteWithin bytecode bytecode_length)

@[expose] public section

/-- **Completeness within a larger budget**, larger on the nodes the hypotheses admit. -/
theorem guestComplete_mono {b b' : NodeStatement → NodeWitness → ℕ} (h : End.GuestComplete b)
    (hle : ∀ seed s w, NodeRelation bytecode seed s w → GuestLimits s w →
      ChildrenOk bytecode seed w → b s w ≤ b' s w) :
    End.GuestComplete b' :=
  fun seed s w hr hl hok hb => h seed s w hr hl hok ((hle seed s w hr hl hok).trans hb)

/-- A budget grows with `verify_sub`'s words at the work's children's shapes. Stated for any frame sizes and
bounds: at the deployed ones the kernel would evaluate their closed sums while checking the arithmetic. -/
theorem mainBudget_size_mono {fs SB SK : FnId → ℕ} {ω : Opcode → FnId → ℕ} {H : ∀ op, MainCounts (ω op) fs}
    {c5 s5 : Opcode → ℕ} {v5 : Opcode → ℕ → ℕ → ℕ} {jt : Opcode → ℕ} {Bvf Bvf' : ℕ → ℕ → ℕ} (u : End.Work)
    (h : ∀ p ∈ u.childShapes, Bvf p.1 p.2 ≤ Bvf' p.1 p.2) :
    (mainBudget fs SB SK Bvf ω H c5 s5 v5 jt).size u ≤ (mainBudget fs SB SK Bvf' ω H c5 s5 v5 jt).size u := by
  apply End.sizeOf_mono
  · simp only [mainBudget, End.Linear.eval, Functions.Main.mainWords]
    have := List.sum_le_sum (l := u.childShapes) (f := fun p => Bvf p.1 p.2)
      (g := fun p => Bvf' p.1 p.2) h
    omega
  · exact fun _ => le_rfl

/-- The deployed budget grows with `verify_sub`'s words at the work's children's shapes. -/
theorem deployedBudget_size_mono {Bvf Bvf' : ℕ → ℕ → ℕ} (u : End.Work)
    (h : ∀ p ∈ u.childShapes, Bvf p.1 p.2 ≤ Bvf' p.1 p.2) :
    (deployedBudget Bvf).size u ≤ (deployedBudget Bvf').size u :=
  mainBudget_size_mono u h

/-- **`verify_sub`'s words for a child of announced stack log `μ`** at the deployed instance:
entry `μ - 20` for the guest's opening arms (`20 ≤ μ ≤ 30`, whatever the rate `1 ≤ r ≤ 4`); `0`
elsewhere, where no child of a node within `Limits`, its caps agreeing, is
(`Functions.Main.childShape_bounds`). -/
noncomputable def deployedBvAt (μ r : ℕ) : ℕ :=
  if 20 ≤ μ ∧ μ ≤ 30 ∧ 1 ≤ r ∧ r ≤ 4 then Count.vsFixed + Count.osCs.getD (μ - 20) 0 else 0

/-- `verify_sub`'s bound at an opening arm is the table's. -/
theorem vsBoundAt_eq_deployedBvAt {μ r : ℕ} (h1 : 20 ≤ μ) (h2 : μ ≤ 30) (h3 : 1 ≤ r) (h4 : r ≤ 4) :
    Functions.VerifySub.vsBoundAt Count.vsWordsOs Functions.VerifySub.vkBound μ r = deployedBvAt μ r := by
  rw [Count.vsBoundAt_eq, Count.osC_getD (by omega)]
  unfold deployedBvAt
  rw [ite_eq_left ⟨h1, h2, h3, h4⟩]

/-- The largest child's words. -/
kernel_lit deployedBvMax : ℕ := Count.vsFixed + Functions.lmax Count.osCs

theorem deployedBvAt_le (μ r : ℕ) : deployedBvAt μ r ≤ deployedBvMax := by
  rw [← deployedBvMax_eq]
  unfold deployedBvAt
  split_ifs
  · refine Nat.add_le_add_left ?_ _
    rw [List.getD_eq_getElem?_getD]
    cases hi : Count.osCs[μ - 20]? with
    | none => exact Nat.zero_le _
    | some x => exact Functions.le_lmax (List.mem_of_getElem? hi)
  · exact Nat.zero_le _

/-- `verify_sub`'s instructions of opcode `op` at its opening arms. -/
def childList (op : LeanVM.Parameters.Opcode) : List ℕ := (List.range 11).map fun m ↦ (Count.deployedInstrs op).childShape (m + 20) 1

/-- The largest of `verify_sub`'s instructions of each opcode over its opening arms (`Fits.childMax`). -/
kernel_lit cmXor : ℕ := Functions.lmax (childList .xor)
kernel_lit cmMul : ℕ := Functions.lmax (childList .mulNative)
kernel_lit cmSet : ℕ := Functions.lmax (childList .setConstant)
kernel_lit cmDeref : ℕ := Functions.lmax (childList .deref)
kernel_lit cmJump : ℕ := Functions.lmax (childList .jump)
kernel_lit cmKeccak : ℕ := Functions.lmax (childList .keccak)

end
end LeanVM.Guest.Budget
