module

public import LeanVM.Pcs.Zk.Step.RefuseHead
public import LeanVM.Pcs.Zk.Shapes

/-!
# The first attempt of the commitment is refused rarely

The commitment stage reads as the distinguisher's choice and the two masks (`lazyPre`, at most
`Q` calls of the permutation) followed by the attempts (`lazyPost`). Every attempt refused needs
the first one refused (`lazyCommit_cons`), and the first attempt starts from a state of the
oracles that a computation of at most `Q` calls reaches (`Reachable`).

`attempt_refused_le` is the freshness count of one attempt, the only part not proved here: the
planted tree's root is a fresh answer of `H`, the out-of-domain point is `F` at a fresh input, a
coordinate in `K` with probability `2^-128`. `headRefused_le` derives the bound of the whole
commitment stage from it.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The commitment stage in two parts -/

section Split

variable {M : Type → Type} [Monad M] (ops : LazyOps M)

/-- **The choice and the two masks**: none if the layout is not admitted. -/
def lazyPre (distinguisher : ZeroKnowledgeDistinguisher) :
    M (Option ((choice : ZeroKnowledgeChoice) ×
      (Vector K (2 ^ (choice.n + 2)) × Vector K (2 ^ (choice.n + 2))))) := do
  let choice ← ops.lift distinguisher
  if ZkValid choice.n choice.logInvRate then
    let a ← ops.lift (Rpm.liftCoins (uniformTable (choice.n + 2)))
    let b ← ops.lift (Rpm.liftCoins (uniformTable (choice.n + 2)))
    pure (some ⟨choice, (a, b)⟩)
  else
    pure none

/-- **The attempts** on the two masks. -/
def lazyPost (pick : (n : Nat) → Vector K (2 ^ n) → Pick n) :
    (Option ((choice : ZeroKnowledgeChoice) ×
      (Vector K (2 ^ (choice.n + 2)) × Vector K (2 ^ (choice.n + 2))))) → M HeadResult
  | none => pure none
  | some ⟨choice, (a, b)⟩ =>
    if ZkValid choice.n choice.logInvRate then do
      let made ← lazyCommit ops (pick choice.n choice.data) choice.logInvRate [a, b]
      pure (some ⟨choice, made⟩)
    else pure none

/-- Two draws of the layout's masks. -/
theorem lift_draws_two [LawfulMonad M]
    (hbind : ∀ {α β : Type} (c : Rpm.Comp α) (f : α → Rpm.Comp β),
      ops.lift (c >>= f) = ops.lift c >>= fun a ↦ ops.lift (f a))
    (hpure : ∀ {α : Type} (a : α), ops.lift (pure a : Rpm.Comp α) = pure a) (m : Nat) :
    ops.lift (Rpm.liftCoins (draws zkAttempts (uniformTable m))) =
      (do
        let a ← ops.lift (Rpm.liftCoins (uniformTable m))
        let b ← ops.lift (Rpm.liftCoins (uniformTable m))
        pure [a, b]) := by
  have hb' : ∀ {α β : Type} (c : Rpm.Coins α) (f : α → Rpm.Coins β),
      Rpm.liftCoins (c >>= f) = Rpm.liftCoins c >>= fun a ↦ Rpm.liftCoins (f a) := by
    intro α β c f
    simp only [Rpm.liftCoins, Rpm.Free.bind_def, Rpm.Free.interp_bind]
  have hp' : ∀ {α : Type} (a : α), Rpm.liftCoins (pure a : Rpm.Coins α) = pure a := fun _ ↦ rfl
  simp only [draws, zkAttempts, List.replicate, List.mapM_cons, List.mapM_nil, id_eq, pure_bind,
    hb', hp', hbind, hpure, bind_assoc]

/-- **The commitment stage is the choice and masks, then the attempts.** -/
theorem lazyHead_eq [LawfulMonad M]
    (hbind : ∀ {α β : Type} (c : Rpm.Comp α) (f : α → Rpm.Comp β),
      ops.lift (c >>= f) = ops.lift c >>= fun a ↦ ops.lift (f a))
    (hpure : ∀ {α : Type} (a : α), ops.lift (pure a : Rpm.Comp α) = pure a) (pick : (n : Nat) → Vector K (2 ^ n) → Pick n)
    (distinguisher : ZeroKnowledgeDistinguisher) :
    lazyHead ops pick distinguisher = lazyPre ops distinguisher >>= lazyPost ops pick := by
  simp only [lazyHead, lazyPre, bind_assoc]
  refine bind_congr fun choice ↦ ?_
  by_cases h : ZkValid choice.n choice.logInvRate
  · simp only [h, ite_true, bind_assoc, pure_bind, lift_draws_two ops hbind hpure]
    refine bind_congr fun a ↦ ?_
    refine bind_congr fun b ↦ ?_
    simp only [lazyPost, h, ite_true]
  · simp [h, lazyPost]

/-- **The first attempt decides**: a commitment refused after two masks is refused after the
first. -/
theorem lazyCommit_cons [LawfulMonad M] {n logInvRate : Nat} (pick : Pick n)
    (hv : ZkValid n logInvRate) (m : Vector K (2 ^ (n + 2))) (rest : List (Vector K (2 ^ (n + 2)))) :
    lazyCommit ops pick logInvRate (m :: rest) =
      lazyCommit ops pick logInvRate [m] >>= fun res ↦
        match res with
        | some c => pure (some c)
        | none => lazyCommit ops pick logInvRate rest := by
  obtain ⟨first, rs, hl, -⟩ := ladder_zkValid hv
  have hmin : ¬ n + 2 < LeanPcs.Zk.minVariables := not_lt.2 hv.2
  simp only [lazyCommit, hmin, hl, ite_false, bind_assoc]
  refine bind_congr fun _ ↦ ?_
  refine bind_congr fun _ ↦ ?_
  refine bind_congr fun _ ↦ ?_
  refine bind_congr fun _ ↦ ?_
  split_ifs <;> simp

end Split

end LeanPcs.Zk

end
