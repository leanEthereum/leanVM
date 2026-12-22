module

public import ProverAsm.Model.OrchA.Layout

/-!
# The commitment's contracts

The orchestration's contracts on `pcs::commit`'s callees (`Stages.whirCommit`, `oodSample`): the
committed matrix is the specification's word of the witness's stack (`stackWordFast`), and the
out-of-domain sample `oodFast`.

The Rust's stack `q` is the specification's stack cut at the placed columns' lanes
(`witness::alloc_stack`: `StackShape::committed_len` words, `2^mu` in the specification), the
rest of which is zero (`StackPrefix`). Lane A's models of the two callees are still to come
(`whir::commit`: the NTT drivers' encode and the Merkle builder; `pcs::ood::ood_sample`), so their
statements are hypotheses here (`CommitSpec`, `OodSpec`), each at a stack the size the
specification gives it (`stack_size`), as is the witness build's (`StackPrefix` of `w.q`).
-/

namespace ProverAsm.Model.OrchA

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Extraction ProverAsm.Model.Orch

@[expose] public section

variable {T : Types}

/-- **The Rust's stack `q` is the specification's `stack` cut**: its words are the first of
`stack`'s, and `stack` is zero past them. -/
def StackPrefix (q stack : Array K) : Prop :=
  q.size ≤ stack.size ∧ q = stack.extract 0 q.size ∧ ∀ i, q.size ≤ i → stack.getD i 0 = 0

/-- **`whir::commit`'s word** (`Callees.whirCommit`): on a cut of a stack of `2^μ` words, the
specification's word of the stack (the NTT drivers' and the Merkle commit's models prove it). -/
def CommitSpec (C : Callees T) : Prop :=
  ∀ μ ρ (q stack : Array K), StackPrefix q stack → stack.size = 2 ^ μ →
    C.whirCommit q μ ρ = stackWordFast μ ρ stack

/-- **`pcs::ood::ood_sample`** (`Callees.oodSample`): on a cut of a stack of `2^μ` words,
`oodFast`'s sample of the stack, as a claim on the whole stack (the OOD model proves it). -/
def OodSpec (C : Callees T) : Prop :=
  ∀ μ (q stack : Array K), StackPrefix q stack → stack.size = 2 ^ μ →
    C.oodSample q μ = (oodFast μ stack).map fun ood ↦ ⟨0, ood.1, ood.2⟩

private theorem size_fold {n : Nat} (f : (i : Nat) → i < n → Array K → Array K)
    (hf : ∀ i h s, (f i h s).size = s.size) (s : Array K) : (Nat.fold n f s).size = s.size := by
  induction n generalizing s with
  | zero => rw [Nat.fold_zero]
  | succ n ih => rw [Nat.fold_succ, hf]; exact ih _ (fun i h s ↦ hf i _ s) s

private theorem size_foldl {α : Type} (f : Array K → α → Array K)
    (hf : ∀ s x, (f s x).size = s.size) (l : List α) (s : Array K) :
    (l.foldl f s).size = s.size := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, ih, hf]

/-- **The specification's stack has `2^stackLog` words.** -/
theorem stackArray_size (layout : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K)) :
    (stackArray layout cols).size = 2 ^ layout.stackLog := by
  unfold stackArray
  rw [size_foldl _ (fun s x ↦ ?_), Array.size_replicate]
  rcases x with ⟨_ | p, col⟩
  · rfl
  · exact size_fold _ (fun i h s ↦ by simp) s

/-- **A witness's stack has `2^stackLog` words.** -/
theorem witness_stack_size {prog : LeanIsaProgram} {input : PublicInput}
    {t : LeanVM.Semantics.Execution prog} {W : LeanVM.Prover.Witness}
    (h : witness? prog input t = some W) : W.stack.size = 2 ^ W.layout.stackLog := by
  unfold witness? at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · obtain ⟨layout, -, rfl⟩ := Option.map_eq_some_iff.1 h
        exact stackArray_size _ _
      · cases h
    · cases h
  · cases h

/-- **The commitment** (`Stages.whirCommit`), from `whir::commit`'s statement and the witness
build's stack. -/
theorem whirCommit_of (C : Callees T) (hcommit : CommitSpec C) {prog : LeanIsaProgram}
    {input : PublicInput} {t : LeanVM.Semantics.Execution prog} {W : LeanVM.Prover.Witness}
    (hW : witness? prog input t = some W) {w : Orch.Witness T} (hq : StackPrefix w.q W.stack)
    (ρ : Nat) :
    C.whirCommit w.q W.layout.stackLog ρ = stackWordFast W.layout.stackLog ρ W.stack :=
  hcommit _ ρ _ _ hq (witness_stack_size hW)

/-- **The out-of-domain sample** (`Stages.oodSample`), from `ood_sample`'s statement and the
witness build's stack. -/
theorem oodSample_of (C : Callees T) (hood : OodSpec C) {prog : LeanIsaProgram}
    {input : PublicInput} {t : LeanVM.Semantics.Execution prog} {W : LeanVM.Prover.Witness}
    (hW : witness? prog input t = some W) {w : Orch.Witness T} (hq : StackPrefix w.q W.stack) :
    C.oodSample w.q W.layout.stackLog =
      (oodFast W.layout.stackLog W.stack).map fun ood ↦ ⟨0, ood.1, ood.2⟩ :=
  hood _ _ _ hq (witness_stack_size hW)

end

end ProverAsm.Model.OrchA
