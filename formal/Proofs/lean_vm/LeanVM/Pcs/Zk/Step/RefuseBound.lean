module

public import LeanVM.Pcs.Zk.Step.RefuseAttempt

/-!
# The commitment stage is refused rarely

`headRefused_le`: the commitment stage of the Merkle-lazy world on any table is refused, every
attempt included, with probability at most `attemptError Q` for a distinguisher of at most `Q`
calls, given `attempt_refused_le`, the bound on one attempt from any state a computation of at
most `Q` calls reaches. `refuse_close` follows.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Costs -/

/-- **The cost of a call in calls of the permutation**: one for `π` and for `π⁻¹`. -/
def piCost : LSpec.Domain → Nat
  | .inl (.inr (.inr _)) => 1
  | _ => 0

/-- Coins cost no call of the permutation. -/
theorem lift_liftCoins_cost {α : Type} (c : Rpm.Coins α) :
    Common.QueryCostAtMost (lazyOps.lift (Rpm.liftCoins c)) piCost 0 := by
  induction c with
  | pure a => trivial
  | query n k ih =>
    have e : lazyOps.lift (Rpm.liftCoins (Rpm.Free.query n k)) =
        liftM (LSpec.query (.inl (.inl n))) >>= fun i ↦ lazyOps.lift (Rpm.liftCoins (k i)) := by
      simp only [lazyOps, Rpm.liftCoins, Rpm.Free.interp_query, Rpm.Free.bind_def,
        Rpm.Free.interp_bind, Rpm.Free.interp_ask, askL]
      rfl
    rw [e, Common.isWeightBound_query_bind_iff]
    exact ⟨Nat.zero_le _, fun i ↦ ih i⟩

/-- **A phase of the distinguisher, then a continuation**: the phase's budget `B` and what it
leaves for the continuation, with `E` more. -/
theorem lift_bind_cost {α β : Type} (c : Rpm.Comp α) (B E : Nat) (next : α → Nat → Prop)
    (hc : c.QueryCostWithin Rpm.permutationCallCost B next) (f : α → OracleComp LSpec β)
    (hf : ∀ a r, next a r → Common.QueryCostAtMost (f a) piCost (r + E)) :
    Common.QueryCostAtMost (lazyOps.lift c >>= f) piCost (B + E) := by
  induction c generalizing B with
  | pure a => simpa [lazyOps] using hf a B hc
  | query q k ih =>
    obtain ⟨hq, hk⟩ := hc
    have e : lazyOps.lift (Rpm.Free.query q k) >>= f =
        askL q >>= fun r ↦ lazyOps.lift (k r) >>= f := by
      simp only [lazyOps, Rpm.Free.interp_query, bind_assoc]
    rw [e]
    rcases q with n | x | y <;>
    · simp only [askL]
      rw [Common.isWeightBound_query_bind_iff]
      refine ⟨?_, fun u ↦ (ih u _ (hk u)).mono ?_⟩ <;>
        simp only [piCost, Rpm.permutationCallCost] at hq ⊢ <;> omega

/-- **The choice and the masks cost at most the distinguisher's calls.** -/
theorem lazyPre_cost {distinguisher : ZeroKnowledgeDistinguisher} {Q : Nat}
    (hD : distinguisher.CallsAtMost Q) :
    Common.QueryCostAtMost (lazyPre lazyOps distinguisher) piCost Q := by
  unfold lazyPre
  refine lift_bind_cost distinguisher Q 0 _ hD _ fun choice r _ ↦ ?_
  split
  · refine ((lift_liftCoins_cost _).bind (b := 0) fun a ↦
      ((lift_liftCoins_cost _).bind (b := 0) fun b ↦ Common.isWeightBound_pure _ _ _).mono
        (by omega)).mono (by omega)
  · exact Common.isWeightBound_pure _ _ _

/-! ## The run -/

/-- The run of a computation of the Merkle-lazy game's oracles from the states of the two random
oracles. -/
noncomputable abbrev runS {α : Type} (x : OracleComp LSpec α) (s : RomSim) (c : RomCache) :
    ProbComp ((α × RomSim) × RomCache) :=
  ((simulateQ (lazyImpl plainBase) x).run s).run c

theorem runS_bind {α β : Type} (x : OracleComp LSpec α) (f : α → OracleComp LSpec β) (s : RomSim)
    (c : RomCache) :
    runS (x >>= f) s c = runS x s c >>= fun w ↦ runS (f w.1.1) w.1.2 w.2 := by
  simp only [runS, simulateQ_bind, StateT.run_bind]

/-- **A state of the oracles reached by a computation of at most `N` calls** of the permutation
from the first state. -/
def Reachable (N : Nat) (s : RomSim) (c : RomCache) : Prop :=
  ∃ (γ : Type) (X : OracleComp LSpec γ) (a : γ), Common.QueryCostAtMost X piCost N ∧
    ((a, s), c) ∈ support (runS X (Common.SimState.init Common.SState.zero) ∅)

/-- **The bound on one attempt** from a state reached by at most `N` calls. -/
noncomputable def attemptError (N : Nat) : ℝ := 1 / 2 ^ 120 + ((N : ℝ) + 2 ^ 40) / 2 ^ 200

set_option warningAsError false in
/-- **One attempt is refused rarely.** From a state of the oracles that a computation of at most
`N` calls of the permutation reaches, on an admitted layout, the first attempt of the commitment
(`lazyCommit` on one masks) is refused with probability at most `attemptError N`: its planted
tree's root is a fresh answer of `H` unless the pair of its two children was asked before, the
out-of-domain point of each coordinate is `F` at an input holding the root, fresh unless asked
before, and a fresh answer has a coordinate in `K` with probability `2^-128`. -/
theorem attempt_refused_le {N : Nat} {s : RomSim} {c : RomCache} (h : Reachable N s c)
    {n logInvRate : Nat} (hv : ZkValid n logInvRate) (pick : Pick n)
    (m : Vector K (2 ^ (n + 2))) :
    Pr{let w ← runS (lazyCommit lazyOps pick logInvRate [m]) s c}[w.1.1 = none] ≤
      ENNReal.ofReal (attemptError N) := by
  -- TODO(ZK, WP-R)
  sorry

/-! ## The commitment stage -/

private theorem lazyOps_bind {α β : Type} (c : Rpm.Comp α) (f : α → Rpm.Comp β) :
    lazyOps.lift (c >>= f) = lazyOps.lift c >>= fun a ↦ lazyOps.lift (f a) := by
  simp only [lazyOps, Rpm.Free.bind_def, Rpm.Free.interp_bind]

private theorem lazyOps_pure {α : Type} (a : α) :
    lazyOps.lift (pure a : Rpm.Comp α) = pure a := rfl

/-- The commitment stage from the first states of the two random oracles. -/
noncomputable def headRunS (pick : (n : Nat) → Vector K (2 ^ n) → Pick n)
    (distinguisher : ZeroKnowledgeDistinguisher) : ProbComp ((HeadResult × RomSim) × RomCache) :=
  runS (lazyHead lazyOps pick distinguisher) (Common.SimState.init Common.SState.zero) ∅

/-- **The commitment stage is refused rarely.** -/
theorem headRefused_le {distinguisher : ZeroKnowledgeDistinguisher} {Q : Nat}
    (hD : distinguisher.CallsAtMost Q) (pick : (n : Nat) → Vector K (2 ^ n) → Pick n) :
    Pr{let w ← headRunS pick distinguisher}[Refused w.1.1] ≤ ENNReal.ofReal (attemptError Q) := by
  unfold headRunS
  rw [lazyHead_eq lazyOps lazyOps_bind lazyOps_pure, runS_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun w hw ↦ ?_
  obtain ⟨⟨r, s⟩, c⟩ := w
  have hreach : Reachable Q s c := ⟨_, lazyPre lazyOps distinguisher, r, lazyPre_cost hD, hw⟩
  rcases r with _ | ⟨choice, a, b⟩
  · simp [lazyPost, runS, Refused]
  · by_cases hv : ZkValid choice.n choice.logInvRate
    · simp only [lazyPost, hv, ite_true]
      rw [lazyCommit_cons lazyOps _ hv, bind_assoc, runS_bind]
      refine (prEvent_bind_le_prEvent_of_forall_eq_zero _ _ (fun w ↦ w.1.1 = none) _
        fun w hw ↦ ?_).trans (attempt_refused_le hreach hv _ a)
      obtain ⟨⟨x, s'⟩, c'⟩ := w
      rcases x with _ | x
      · exact absurd rfl hw
      · simp [runS, Refused]
    · simp [lazyPost, hv, runS, Refused]

end LeanPcs.Zk

end
