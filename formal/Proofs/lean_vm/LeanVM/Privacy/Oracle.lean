module

public import LeanVM.Privacy.Natural
public import LeanVM.Privacy.Experiment
public import LeanVM.Privacy.Lazy

/-!
# The prover and the verifier as queriers of the native permutation

The experiment of `Experiment.lean` runs the specification's prover and verifier in `Id` at
one permutation `π`. Both are written over any monad, so they also run in `Querier`, the free
monad over the permutation's queries, with `Querier.ask` as the permutation. Answering every
query with `π` (`Querier.run π`) is a monad morphism into `Id` sending `ask` to `π`, so
`Natural.prove_natural` and `Natural.leanVmVerifier_natural` give `prove_eq_run` and
`leanVmVerifier_eq_run`: the prover and the verifier at `π` are the runs at `π` of one
querier each, which does not depend on `π`.

The wrapper's private tests `keep : Bool → Native → Proof → Bool` are an arbitrary function
of the whole permutation, so they enter as a querier the caller supplies: `Wrapper.KeepQ g
keepQ` says that `keepQ fast p` computes `g.keep fast · p` at every permutation. Every
function of a permutation of a finite set is computed by the querier that asks every point,
so the hypothesis has content only together with a budget on `keepQ` (`Querier.AtMost`),
which the statements here do not need and the bounds that use them will add. Under it one
attempt is the run of `Wrapper.attemptQ` (`Wrapper.attempt_eq_run`), which asks the
verifier and then the tests only of a candidate the prover produced, and the capped retry
loop over a fixed list of coins is the run of `Wrapper.publishQ`, the attempts in sequence
until the first success (`Wrapper.publish_eq_run`).

The observer then continues on the same permutation, so an attempt followed by the
observer, at a uniform permutation, is the lazy sampler run on the two queriers in sequence
(`Wrapper.attempt_observe_lazy`), and the real experiment is, for each fixed tuple of coins,
the lazy sampler run on the retry loop followed by the observer (`Wrapper.real_eq_lazy`).
The proof bytes form an infinite type, so the split of these laws at the end of the first
querier (`Querier.lazy_bind`) needs a finite readout of the proof first.
-/

@[expose] public section

namespace LeanVM.Privacy

open LeanVM.Protocol.Compile LeanVM.Semantics

/-! ## The prover and the verifier -/

/-- **The prover at a permutation** is the run at that permutation of the prover over the
forward query. -/
theorem prove_eq_run (π : Native) (prog : LeanIsaProgram) (input : PublicInput)
    (t : Execution prog) (ρ fuel : Nat) :
    Prover.prove (m := Id) π prog input t ρ fuel =
      (Prover.prove (m := Querier KeccakState) Querier.ask prog input t ρ fuel).run π :=
  (Natural.prove_natural (m := Querier KeccakState) (n := Id) (fun q ↦ q.run π)
    (fun _ ↦ rfl) (fun q k ↦ Querier.run_bind π q k) Querier.ask prog input t ρ fuel).symm

/-- **The verifier at a permutation** is the run at that permutation of the verifier over
the forward query. -/
theorem leanVmVerifier_eq_run (π : Native) (prog : LeanIsaProgram) (input : PublicInput)
    (proof : Proof) :
    leanVmVerifier (m := Id) π prog input proof =
      (leanVmVerifier (m := Querier KeccakState) Querier.ask prog input proof).run π :=
  (Natural.leanVmVerifier_natural (m := Querier KeccakState) (n := Id) (fun q ↦ q.run π)
    (fun _ ↦ rfl) (fun q k ↦ Querier.run_bind π q k) Querier.ask prog input proof).symm

/-! ## Queriers until the first success -/

namespace Querier

universe u v

variable {α β : Type u} {γ : Type v}

/-- Run the queriers of a list in order and return the first value found, asking nothing
after it. -/
def findSome? (f : γ → Querier α (Option β)) : List γ → Querier α (Option β)
  | [] => pure none
  | c :: cs => f c >>= fun o ↦ match o with
    | some b => pure (some b)
    | none => findSome? f cs

/-- The run of the queriers until the first success finds the first value of their runs. -/
theorem run_findSome? (π : Equiv.Perm α) (f : γ → Querier α (Option β)) (l : List γ) :
    (findSome? f l).run π = l.findSome? fun c ↦ (f c).run π := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    rw [findSome?, run_bind, List.findSome?_cons]
    cases (f c).run π with
    | none => exact ih
    | some b => rfl

end Querier

/-! ## One attempt and the retry loop -/

variable {s : ChildStatement} {R : Type}

/-- The candidate proof as a querier of the native permutation. -/
def Wrapper.candidateQ (g : Wrapper s R) (w : Child s) (r : R) :
    Querier KeccakState (Option Proof) :=
  Prover.prove (m := Querier KeccakState) Querier.ask g.program s.input (g.execute w r) 4
    nonceLimit

/-- The candidate at a permutation is the run of its querier. -/
theorem Wrapper.candidate_eq_run (g : Wrapper s R) (w : Child s) (π : Native) (r : R) :
    g.candidate w π r = (g.candidateQ w r).run π :=
  prove_eq_run π _ _ _ _ _

/-- The private tests are computed by the querier `keepQ`: at every permutation, its run on
a route and a proof is the wrapper's test. -/
def Wrapper.KeepQ (g : Wrapper s R) (keepQ : Bool → Proof → Querier KeccakState Bool) :
    Prop :=
  ∀ fast π p, (keepQ fast p).run π = g.keep fast π p

/-- One attempt as a querier: the candidate, then, for a candidate, the native verifier,
then, for an accepted one, the private tests. -/
def Wrapper.attemptQ (g : Wrapper s R) (keepQ : Bool → Proof → Querier KeccakState Bool)
    (w : Child s) (fast : Bool) (r : R) : Querier KeccakState (Option Proof) :=
  g.candidateQ w r >>= fun c ↦ match c with
  | none => pure none
  | some p =>
    leanVmVerifier (m := Querier KeccakState) Querier.ask g.program s.input p >>= fun ok ↦
      if ok then (fun k ↦ if k then some p else none) <$> keepQ fast p else pure none

/-- **One attempt at a permutation** is the run of its querier, when `keepQ` computes the
private tests. -/
theorem Wrapper.attempt_eq_run (g : Wrapper s R)
    {keepQ : Bool → Proof → Querier KeccakState Bool} (hk : g.KeepQ keepQ) (w : Child s)
    (fast : Bool) (π : Native) (r : R) :
    g.attempt w fast π r = (g.attemptQ keepQ w fast r).run π := by
  rw [Wrapper.attempt, Wrapper.attemptQ, g.candidate_eq_run, Querier.run_bind]
  cases (g.candidateQ w r).run π with
  | none => rfl
  | some p =>
    rw [Option.filter_some, Querier.run_bind, ← leanVmVerifier_eq_run]
    cases leanVmVerifier (m := Id) π g.program s.input p with
    | false => rfl
    | true =>
      simp only [ite_true, Querier.run_map, hk fast π p]
      cases g.keep fast π p <;> rfl

/-- The retry loop over a fixed list of coins as a querier: the attempts in order until the
first retained proof. -/
def Wrapper.publishQ (g : Wrapper s R) (keepQ : Bool → Proof → Querier KeccakState Bool)
    (w : Child s) (fast : Bool) (draws : Fin (cap fast) → R) :
    Querier KeccakState (Option Proof) :=
  Querier.findSome? (g.attemptQ keepQ w fast) (List.ofFn draws)

/-- **The published proof at a permutation** is the run of the retry loop's querier, when
`keepQ` computes the private tests. -/
theorem Wrapper.publish_eq_run (g : Wrapper s R)
    {keepQ : Bool → Proof → Querier KeccakState Bool} (hk : g.KeepQ keepQ) (w : Child s)
    (fast : Bool) (π : Native) (draws : Fin (cap fast) → R) :
    g.publish w fast π draws = (g.publishQ keepQ w fast draws).run π := by
  rw [Wrapper.publishQ, Querier.run_findSome?, Wrapper.publish]
  exact congrArg (List.ofFn draws).findSome? (funext (g.attempt_eq_run hk w fast π))

/-! ## The observer on the same permutation -/

noncomputable section

/-- Two independent draws can be made in either order. -/
theorem step_comm {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] (p : Law X)
    (q : Law Y) (K : X → Y → Law Z) :
    step p (fun x ↦ step q fun y ↦ K x y) = step q fun y ↦ step p fun x ↦ K x y :=
  Law.ext_mass fun z ↦ by
    simp only [step, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- **One attempt, then the observer, at a uniform permutation** is the lazy sampler run on
the attempt's querier followed by the observer's. -/
theorem Wrapper.attempt_observe_lazy (g : Wrapper s R)
    {keepQ : Bool → Proof → Querier KeccakState Bool} (hk : g.KeepQ keepQ) (w : Child s)
    (fast : Bool) {n : Nat} (a : Observer n) (r : R) :
    step permutationLaw (fun π ↦ observe a π (g.attempt w fast π r)) =
      (g.attemptQ keepQ w fast r >>= fun p ↦ (a p).toQuerier).lazy [] := by
  rw [← Querier.uniform_run]
  simp only [permutationLaw, observe, Querier.run_bind, Decision.run_toQuerier,
    g.attempt_eq_run hk]

/-- **The real experiment** draws the coins, then runs the lazy sampler on the retry loop's
querier followed by the observer's. -/
theorem Wrapper.real_eq_lazy [Fintype R] [Nonempty R] (g : Wrapper s R)
    {keepQ : Bool → Proof → Querier KeccakState Bool} (hk : g.KeepQ keepQ) (w : Child s)
    (fast : Bool) {n : Nat} (a : Observer n) :
    g.real w fast a = step (iid (uniform R) (cap fast)) fun draws ↦
      (g.publishQ keepQ w fast draws >>= fun p ↦ (a p).toQuerier).lazy [] := by
  rw [Wrapper.real, step_comm]
  refine congrArg (step _) (funext fun draws ↦ ?_)
  rw [← Querier.uniform_run]
  simp only [permutationLaw, observe, Querier.run_bind, Decision.run_toQuerier,
    g.publish_eq_run hk]

end

end LeanVM.Privacy
