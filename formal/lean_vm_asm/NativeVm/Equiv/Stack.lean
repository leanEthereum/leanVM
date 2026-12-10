module

public import NativeVm.Equiv.LayoutSpec
public import NativeVm.Equiv.Transcript
public import NativeVm.Model.Stack
public import Statement.Verifier.Whir

/-!
# Phase 2: the stack's commitment and its out-of-domain sample

`Sim.commitStack`: the same ladder (`Whir.ladder`, the statement's), the same root shape
(`levelShape` is the statement's word for word), one commitment read. `Sim.readOod`: a grind, the
challenges, a scalar; the claim is the statement's (`StackClaimW.Rel`), its weight `eq z`
evaluating as `eqEval z` (`toE_eqEval`).
-/

@[expose] public section

namespace NativeVm.Equiv

open NativeVm.Model LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile

/-- Level `0` of a ladder folds `initialFold` variables. -/
theorem ladder_head_fold {logN logInvRate : ℕ} {level : Whir.Level} {rest : List Whir.Level}
    (h : Whir.ladder logN logInvRate = some (level :: rest)) : level.fold = Whir.initialFold := by
  unfold Whir.ladder at h
  split at h
  · dsimp only at h
    split at h
    · obtain h := Option.some.inj h
      revert h
      unfold Whir.ladderShape
      generalize (Whir.queryTable.getD (logInvRate - 1) []).getD (logN - Whir.minLogStack) [] = qs
      rcases qs with _ | ⟨q, qs⟩
      · simp
      · simp only [List.zipWith_cons_cons, List.cons.injEq]
        rintro ⟨rfl, -⟩
        rfl
    · cases h
  · cases h

/-- **`commitStack`**: the stack's root, read at level `0`'s shape, its rows `lanes` words. -/
theorem Sim.commitStack (logN lanes logInvRate : ℕ) (hlanes : lanes ≤ 2 ^ Whir.initialFold) :
    Sim (Model.commitStack logN lanes logInvRate) (Verifier.commitStack logN logInvRate lanes)
      (fun _ _ ↦ True) := by
  unfold Model.commitStack Verifier.commitStack
  refine Sim.bind (Sim.liftOpt (R := fun a b ↦ a = b ∧ some a = Whir.ladder logN logInvRate) ?_)
    fun c c' h ↦ ?_
  · rcases hl : Whir.ladder logN logInvRate with _ | c
    · exact .none
    · exact .some ⟨rfl, rfl⟩
  obtain ⟨rfl, hc⟩ := h
  rcases c with _ | ⟨level, rest⟩
  · exact Sim.reject
  · have hf := ladder_head_fold hc.symm
    exact Sim.readCommitment _ _ _ (by rw [hf]; exact hlanes)

/-- **`readOod`**: the stack's out-of-domain claim, its weight `eqEval z`. -/
theorem Sim.readOod (stackLog : ℕ) :
    Sim (Model.readOod stackLog) (Verifier.readOod stackLog) StackClaimW.Rel := by
  unfold Model.readOod Verifier.readOod
  refine Sim.bind (Sim.grind _) fun _ _ _ ↦ ?_
  refine Sim.bind (Sim.sampleChallenges _) fun z z' ⟨hz, _⟩ ↦ ?_
  refine Sim.bind Sim.readScalar fun v v' hv ↦ Sim.pure ⟨fun x ↦ ?_, hv⟩
  rw [← hz]
  exact toE_eqEval z x

end NativeVm.Equiv
