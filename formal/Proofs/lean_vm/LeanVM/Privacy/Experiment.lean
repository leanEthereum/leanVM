module

public import LeanVM.Privacy.Native
public import LeanVM.Privacy.Relax
public import Spec.Prover.Prove

/-!
# One layer and the public view of its first success

The experiment calls the executable prover and verifier of the specification. The
guest program, the execution from coins and child, and the private selection rule are
parameters. The guest does not receive the outside permutation or the choice of test.
The simulator receives neither the child nor the observer.

To take finite sums without truncating the type of proof bytes, `kept` remembers the
coins of the first success privately. `Wrapper.real_eq_attempts` shows that reading
only the corresponding proof gives the law of the literal list of attempted proofs.
-/

@[expose] public section

namespace LeanVM.Privacy

open LeanVM.Protocol.Compile LeanVM.Semantics

noncomputable section

/-- The child is accepted by the real hash verifier at exactly the announced shape. -/
abbrev Child (s : ChildStatement) := {p : Proof // s.Accepts p}

/-- Fast and low attempts use different caps but the same ordinary prover. -/
def cap (fast : Bool) : ℕ := if fast then 2 ^ 26 else 2 ^ 480

/-- The public verifier permits any passing nonce. The private prover limits its search. -/
def nonceLimit : ℕ := 2 ^ 25

/-- The single public program, its execution with hints, and the private tests.
The native permutation is available to the tests, only after a candidate is produced. -/
structure Wrapper (s : ChildStatement) (R : Type) where
  /-- Specified independently of the child proof, hints, selector and native permutation. -/
  program : LeanIsaProgram
  /-- The fixed guest checks the child and does the extra work on its private coins. -/
  execute : Proof → R → Execution program
  /-- The route, public oracle and candidate suffice for the extra tests. -/
  keep : Bool → Native → Proof → Bool

variable {s : ChildStatement} {R S : Type} {n : ℕ}

/-- The public dimensions of the single program and all its honest witnesses. -/
def Wrapper.FixedShape (g : Wrapper s R) : Prop :=
  g.program.logSize = 24 ∧ ∀ (w : Child s) r, ∃ t,
    Prover.witness? g.program s.input (g.execute w r) = some t ∧
    t.layout.logMemory = 27 ∧ t.layout.stackLog = 30 ∧ t.layout.stackLanes = 61 ∧
    t.rows = [131072, 1048576, 2048, 2097152, 8192, 4194304]

/-- One proof by the ordinary prover of the outer program at inverse rate 16. -/
def Wrapper.candidate (g : Wrapper s R) (w : Child s) (π : Native) (r : R) : Option Proof :=
  Prover.prove (m := Id) π g.program s.input (g.execute w r) 4 nonceLimit

/-- An attempt fails on prover failure, native rejection or failed private tests. -/
def Wrapper.attempt (g : Wrapper s R) (w : Child s) (fast : Bool) (π : Native) (r : R) :
    Option Proof :=
  (g.candidate w π r).filter fun p ↦
    leanVmVerifier (m := Id) π g.program s.input p && g.keep fast π p

/-- The published proof is the first retained candidate, or failure after all attempts. -/
def Wrapper.publish (g : Wrapper s R) (w : Child s) (fast : Bool) (π : Native)
    (draws : Fin (cap fast) → R) : Option Proof :=
  (List.ofFn draws).findSome? (g.attempt w fast π)

/-- Every published proof is an ordinary proof, passes the native checker and
passes the private rule. The conclusion also identifies the exact attempted execution. -/
theorem Wrapper.published (g : Wrapper s R) (w : Child s) (fast : Bool) (π : Native)
    (draws : Fin (cap fast) → R) {p : Proof} (h : g.publish w fast π draws = some p) :
    (∃ i, Prover.prove (m := Id) π g.program s.input (g.execute w (draws i)) 4 nonceLimit =
      some p) ∧ leanVmVerifier (m := Id) π g.program s.input p = true ∧
      g.keep fast π p = true := by
  obtain ⟨l, r, t, he, ha, _⟩ := List.findSome?_eq_some_iff.mp h
  have hr : r ∈ List.ofFn draws := he.symm ▸ List.mem_append_right l List.mem_cons_self
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨hc, hk⟩ := Option.filter_eq_some_iff.mp ha
  exact ⟨⟨i, hc⟩, Bool.and_eq_true _ _ |>.mp hk⟩

/-- On failure, no attempt in the sampled list would have been retained. -/
theorem Wrapper.failure_iff (g : Wrapper s R) (w : Child s) (fast : Bool) (π : Native)
    (draws : Fin (cap fast) → R) :
    g.publish w fast π draws = none ↔ ∀ i, g.attempt w fast π (draws i) = none := by
  simp [publish, List.findSome?_eq_none_iff, List.mem_ofFn]

/-- Remember the private seed on success, discarding the candidate until readout. -/
def kept (run : R → Option Proof) (r : R) : Option R := (run r).map fun _ ↦ r

/-- Recomputing a deterministic proof at the retained seed gives the first success,
including the case where there is no retained seed. -/
theorem read_kept (run : R → Option Proof) (draws : List R) :
    (draws.findSome? (kept run)).bind run = draws.findSome? run := by
  induction draws with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.findSome?_cons, kept]
    cases h : run r with
    | none => exact ih
    | some p => exact h

/-- The observer sees the proof alone. It can make queries even on exhaustion. -/
def Wrapper.readout (g : Wrapper s R) (w : Child s) (fast : Bool) (a : Observer n)
    (π : Native) (seed : Option R) : Law Bool :=
  observe a π (seed.bind (g.attempt w fast π))

variable [Fintype R] [Nonempty R] [Fintype S] [Nonempty S]

/-- Draw one native permutation and independent private coins. Run the observer
against that same permutation on the retained proof or the failure symbol. -/
def Wrapper.real (g : Wrapper s R) (w : Child s) (fast : Bool) (a : Observer n) : Law Bool :=
  step permutationLaw fun π ↦ step (iid (uniform R) (cap fast)) fun draws ↦
    observe a π (g.publish w fast π draws)

/-- The real proof experiment is exactly the finite retry experiment at one oracle. -/
theorem Wrapper.real_eq_attempts [DecidableEq R] (g : Wrapper s R) (w : Child s)
    (fast : Bool) (a : Observer n) :
    g.real w fast a = attempts permutationLaw
      (fun π ↦ trial (uniform R) (kept (g.attempt w fast π))) (g.readout w fast a)
      (cap fast) := by
  rw [attempts_eq_first permutationLaw (uniform R) (fun π ↦ kept (g.attempt w fast π))]
  simp only [real, publish, readout, read_kept]

/-- A finite simulator for one public statement. It supplies proof bytes or failure
and one completed permutation available to the observer in both directions. -/
abbrev Simulator (S : Type) := Bool → S → Native × Option Proof

/-- The simulator samples before any observer query. Its seed is independent of the
selector and of the real coins. It has no access to the particular accepted child. -/
def simulated (sim : Simulator S) (fast : Bool) (a : Observer n) : Law Bool :=
  step (uniform S) fun u ↦ observe a (sim fast u).1 (sim fast u).2

/-- Finite statistical comparison in the model of `doc/zk/recursion/routes.md`.
One simulator must serve every accepted child and every adaptive observer. -/
def StatisticalPrivacy (g : Wrapper s R) (choice : Law Bool) (sim : Simulator S) : Prop :=
  ∀ (w : Child s) (a : Observer (2 ^ 32)),
    tv (step choice fun fast ↦ g.real w fast a)
      (step choice fun fast ↦ simulated sim fast a) < (1 / 2 : ℝ) ^ 130

/-- A separate bound on failure. Always returning the failure symbol cannot suffice. -/
def RareFailure (g : Wrapper s R) (choice : Law Bool) : Prop :=
  ∀ w : Child s, (step choice fun fast ↦ g.real w fast (exhausted 0)).mass true <
    (1 / 2 : ℝ) ^ 130

end

end LeanVM.Privacy
