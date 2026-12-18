module

public import LeanVM.Pcs.Zk.Stop.Program
public import LeanVM.Pcs.Zk.Calls

/-!
# The real world with the stopped opening

The honest prover of the layout, with the opening stopped at the first fold challenge of level
`0` in `K` (`zkProveStopH`), gives the proof the honest prover gives, for every tree hash and
every permutation fixed from the start (`zkProveH_eq_stop`): where a fold challenge is in `K`
both give none. So the real world and the real world with the stopped opening (`zkGameStop`)
have one law against the lazily sampled permutation (`zkGame_pr_eq_stop`), and the transfer
starts from the stopped game (`real_close_romStop`).

* `runFromH_stop_cases`: the prover's run on the stopped program and script is the run on the
  program and script, or its bytes start every proof of that run and the verifier's run of the
  stopped program rejects whatever follows them.
* `runH_stopInK_of_tracks`: where the verifier's run of a program returns a value whose reported
  challenges (`Tracks`) are outside `K`, its run of the stopped program returns the same.
* `EagerCongr`: the lemma of eager sampling this file takes as a hypothesis, on `fixedPerm`.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script)
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The stopped opening -/

section Defs

variable {M : Type → Type} [Monad M] (H : Bytes → M Digest320) (π : KeccakState → M KeccakState)

/-- **`Prover.proveH` with the opening stopped**: the prover's program and the verifier's program
end at the first fold challenge of level `0` in `K`. -/
def proveStopH {shape : Shape} (committed : Committed shape) (point : Vector E shape.n)
    (fuel : Nat) : M (Option Proof) := do
  let some levels := ladder shape.n shape.logInvRate | pure none
  let claim := committed.claimAt point
  let oodPoint ← oodPointWith π shape committed.commitment.root
  let seed ← claimSeedWith π shape committed.commitment claim
  let verifier :=
    verifyWhir levels shape.n point.toList claim.value oodPoint committed.commitment.oodValue
  let prover := proveWhir levels shape.n committed.words.toArray point.toList oodPoint
  runFromH H π fuel (stopInK 1 Whir.initialFold verifier)
    (some (stopScript 1 Whir.initialFold prover)) ⟨seed, [], none⟩
    [(committed.tree, shape.lanes)]

/-- **`Prover.Zk.proveH` with the opening stopped** (`proveStopH`), and the same end: the
verifier's run on the bytes, none if it rejects or if a fold challenge of level `0` is in `K`. -/
def zkProveStopH {n logInvRate : Nat} (committed : Committed ⟨n + 2, logInvRate⟩) (p : Vector E n)
    (fuel : Nat) : M (Option Proof) := do
  if !LeanPcs.Zk.hides p then return none
  let point := LeanPcs.Zk.point p
  let some proof ← proveStopH H π committed point fuel | pure none
  let some folds ← verifyFoldsH H π ⟨n + 2, logInvRate⟩ committed.commitment
    (committed.claimAt point) proof | pure none
  return if (folds.take Whir.initialFold).all fun x ↦ !inK x then some proof else none

/-- **The real world with the stopped opening**, its tree hash and permutation given, as
`realWorldWith`. -/
def realWorldStopWith (lift : ∀ {α : Type}, Rpm.Comp α → M α)
    (distinguisher : ZeroKnowledgeDistinguisher) : M Bool := do
  let choice ← lift distinguisher
  if ZkValid choice.n choice.logInvRate then
    let masks ← lift (Rpm.liftCoins (draws zkAttempts (uniformTable (choice.n + 2))))
    match ← Prover.Zk.commitH H π choice.logInvRate choice.data masks with
    | none => pure false
    | some committed =>
      let (p, decide) ← lift (choice.choosePoint committed.commitment)
      lift (decide (← zkProveStopH H π committed p proverFuel))
  else
    pure false

end Defs

/-- **The real world with the stopped opening and SHAKE256-320 a call**, as `zkGame`. -/
def zkGameStop (distinguisher : ZeroKnowledgeDistinguisher) : OracleComp ZSpec Bool :=
  realWorldStopWith callH callPi liftZ distinguisher

/-- The transfer's adversary for the stopped game, as `zkAdversary`. -/
def zkAdversaryStop (distinguisher : ZeroKnowledgeDistinguisher) : OracleComp RSpec Bool :=
  simulateQ toRSpec (zkGameStop distinguisher)

/-- **Hybrid `H1` with the stopped opening**, as `romWorld`. -/
noncomputable def romStopWorld (distinguisher : ZeroKnowledgeDistinguisher) : ProbComp Bool :=
  Common.romRun2
    (Common.advS2 Common.padding320 Common.KState320.zero (zkAdversaryStop distinguisher))

/-! ## For every permutation, the same proof -/

section Fixed

variable (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState)

set_option warningAsError false in
/-- **The prover's run on the stopped program and script.** It is the run on the program and
script; or it returns bytes that start every proof of that run, after which the verifier's run of
the stopped program rejects, whatever the bytes that follow and the roots. -/
theorem runFromH_stop_cases (fuel : ℕ) {A B : Type} [Inhabited B] (P : VerifierProgram A) :
    ∀ (s n : ℕ) (S : Option (Script B)) (sp : Sponge) (cs : List (Tree × ℕ)),
      runFromH (M := Id) H π fuel (stopInK s n P) (S.map (stopScript s n)) sp cs =
          runFromH (M := Id) H π fuel P S sp cs ∨
        ∃ front : Bytes,
          runFromH (M := Id) H π fuel (stopInK s n P) (S.map (stopScript s n)) sp cs =
            some front ∧
          (∀ proof, runFromH (M := Id) H π fuel P S sp cs = some proof →
            ∃ back, proof = front ++ back) ∧
          ∀ (back : Bytes) (roots : List (Digest320 × ℕ × ℕ × ℕ)),
            runH (M := Id) H π (stopInK s n P) ⟨sp, front ++ back, roots⟩ = none := by
  sorry -- TODO(ZK, part 2, WP-R)

set_option warningAsError false in
/-- **The verifier's run of the stopped program, where the reported challenges are outside
`K`.** If a program reports its challenges in its values (`Tracks`) and its run returns `a`, some
challenges `cs'` after `cs` are reported with `a`, and if those the stopped program checks are
outside `K` its run returns the same. -/
theorem runH_stopInK_of_tracks {A : Type} {p : ℕ → Prop} {Q : List E → A → Prop}
    (P : VerifierProgram A) :
    ∀ (s n : ℕ) (cs : List E) (st : PcsState) (a : A) (st' : PcsState),
      Tracks p Q cs P → runH (M := Id) H π P st = some (a, st') →
      ∃ cs', Q (cs ++ cs') a ∧ ((∀ x ∈ (cs'.drop s).take n, inK x = false) →
        runH (M := Id) H π (stopInK s n P) st = some (a, st')) := by
  sorry -- TODO(ZK, part 2, WP-R)

set_option warningAsError false in
/-- **For every tree hash and every permutation, the honest prover and the stopped one give the
same proof**, on an admitted layout: where no fold challenge of level `0` is in `K` the two runs
are one, and where one is both give none. -/
theorem zkProveH_eq_stop {n logInvRate : ℕ} (hvalid : ZkValid n logInvRate)
    (committed : Committed ⟨n + 2, logInvRate⟩) (p : Vector E n) (fuel : ℕ) :
    Prover.Zk.proveH (M := Id) H π committed p fuel =
      zkProveStopH (M := Id) H π committed p fuel := by
  sorry -- TODO(ZK, part 2, WP-R)

end Fixed

/-! ## The two real worlds have one law -/

/-- **The oracles with the permutation fixed**: coins forwarded, `π x = σ x`, `π⁻¹ y = σ⁻¹ y`.
The definition of the eager sampling lemma (`Common/RandomPermutationEager.lean`), which
replaces this one. -/
def fixedPerm (σ : Equiv.Perm KeccakState) :
    QueryImpl Common.RandomPermutationOracles ProbComp
  | .inl n => liftM (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr (.forward x) => pure (σ x)
  | .inr (.inverse y) => pure (σ.symm y)

/-- **Eager sampling, as this file takes it**: two games that give an event one probability for
every permutation fixed from the start give it one probability against the lazily sampled
permutation. -/
def EagerCongr : Prop :=
  ∀ {α : Type} (g₁ g₂ : OracleComp Common.RandomPermutationOracles α) (p : α → Prop),
    (∀ σ : Equiv.Perm KeccakState,
      Pr{let a ← simulateQ (fixedPerm σ) g₁}[p a] = Pr{let a ← simulateQ (fixedPerm σ) g₂}[p a]) →
    Pr{let a ← Common.runWithRandomPermutation g₁}[p a] =
      Pr{let a ← Common.runWithRandomPermutation g₂}[p a]

set_option warningAsError false in
/-- **The real game and the stopped real game are one computation for every permutation fixed
from the start.** -/
theorem simulateQ_fixedPerm_zkGame (σ : Equiv.Perm KeccakState)
    (distinguisher : ZeroKnowledgeDistinguisher) :
    simulateQ (fixedPerm σ) (simulateQ toModel (zkGame distinguisher)) =
      simulateQ (fixedPerm σ) (simulateQ toModel (zkGameStop distinguisher)) := by
  sorry -- TODO(ZK, part 2, WP-R)

set_option warningAsError false in
/-- **The real world and the real world with the stopped opening output `true` with one
probability**, against the lazily sampled permutation. -/
theorem zkGame_pr_eq_stop (eager : EagerCongr) (distinguisher : ZeroKnowledgeDistinguisher) :
    Pr{let b ← Common.runWithRandomPermutation (simulateQ toModel (zkGame distinguisher))}[
        b = true] =
      Pr{let b ← Common.runWithRandomPermutation (simulateQ toModel (zkGameStop distinguisher))}[
        b = true] := by
  sorry -- TODO(ZK, part 2, WP-R)

/-! ## The transfer, from the stopped game -/

set_option warningAsError false in
/-- **The stopped opening** costs at most `2^81` calls, as the honest opening (`HonestCalls`). -/
theorem zkProveStopH_cost {n logInvRate : Nat} (hv : ZkValid n logInvRate)
    (committed : Committed ⟨n + 2, logInvRate⟩) (p : Vector E n) :
    Common.QueryCostAtMost (zkProveStopH callH callPi committed p proverFuel) zCost (2 ^ 81) := by
  sorry -- TODO(ZK, part 2, WP-R)

/-- **From the real world to `H1` with the stopped opening**, as `RealCloseRom`: the statement's
real world on the left, `romStopWorld` on the right. -/
def RealCloseRomStop : Prop :=
  ∀ (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat), distinguisher.CallsAtMost Q →
    ENNReal.ofReal (Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true)) ≤
        Pr{let b ← romStopWorld distinguisher}[b = true] +
          ((Q + 2 ^ 82 : ℕ) ^ 2 : ℝ≥0∞) / 2 ^ 508 ∧
      Pr{let b ← romStopWorld distinguisher}[b = true] ≤
        ENNReal.ofReal (Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true)) +
          ((Q + 2 ^ 82 : ℕ) ^ 2 : ℝ≥0∞) / 2 ^ 508

set_option warningAsError false in
/-- **From the real world to `H1` with the stopped opening.** -/
theorem real_close_romStop (eager : EagerCongr) : RealCloseRomStop := by
  sorry -- TODO(ZK, part 2, WP-R)

end LeanPcs.Zk

end
