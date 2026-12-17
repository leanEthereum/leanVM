module

public import LeanVM.Privacy.Reduction
public import LeanVM.Protocol.Compile.Rom.Encoding
public import Spec.LeanVm
public import Mathlib.Data.Fintype.Perm

/-!
# Observers of the outer proof

The outside permutation is uniform on the permutations of the actual state type.
A decision tree can keep its whole history in its continuations. Each branch uses at
most the indicated number of queries in either direction combined. Its initial input is
the proof bytes or the public failure symbol. Its private randomness can be fixed.

`ChildStatement.Accepts` instead checks the child with the concrete executable verifier.
It fixes all eight size scalars, including the row counts before rounding.
-/

@[expose] public section

namespace LeanVM.Privacy

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Semantics

noncomputable section

/-- The state space has the same size as the set of 1600-bit strings. -/
theorem card_nativeStates : Fintype.card KeccakState = 2 ^ 1600 :=
  LeanVM.Protocol.Compile.Rom.card_kstate

/-- The forward and inverse queries of one native permutation. -/
abbrev Native := Equiv.Perm KeccakState

/-- The native ideal object is drawn once for all the attempts and the observer. -/
def permutationLaw : Law Native := uniform Native

/-- A decision with at most `n` classical permutation queries, chosen adaptively. -/
inductive Decision : ℕ → Type
  /-- Stop before using up the budget. -/
  | done {n : ℕ} (answer : Bool) : Decision n
  /-- Spend one query on the forward permutation, then branch on its answer. -/
  | forward {n : ℕ} (x : KeccakState) (next : KeccakState → Decision n) : Decision (n + 1)
  /-- Spend one query on the inverse permutation, then branch on its answer. -/
  | inverse {n : ℕ} (y : KeccakState) (next : KeccakState → Decision n) : Decision (n + 1)

/-- Execute the whole adaptive test against the same permutation in both directions. -/
def Decision.run (π : Native) : {n : ℕ} → Decision n → Bool
  | _, .done answer => answer
  | _, .forward x next => Decision.run π (next (π x))
  | _, .inverse y next => Decision.run π (next (π.symm y))

/-- A test may use the exact proof bytes, or see the failure symbol, before querying. -/
abbrev Observer (n : ℕ) := Option Proof → Decision n

/-- The output of an observer given the public result and the native permutation. -/
def observe {n : ℕ} (a : Observer n) (π : Native) (result : Option Proof) : Law Bool :=
  fixed (Decision.run π (a result))

/-- An observer which simply reports exhaustion. -/
def exhausted (n : ℕ) : Observer n := fun result ↦ .done result.isNone

/-- The observer can check consecutive forward and inverse replies for consistency. -/
theorem inverse_consistent (π : Native) (x : KeccakState) :
    Decision.run π (.forward (n := 1) x fun y ↦
      .inverse y fun z ↦ .done (decide (z = x))) = true := by
  simp [Decision.run]

/-- The child's public statement, including the eight words announced at the front. -/
structure ChildStatement where
  /-- The program whose execution the child proves. -/
  program : LeanIsaProgram
  /-- The public input of both programs. -/
  input : PublicInput
  /-- Memory log, six exact table row counts and inverse rate log, in that order. -/
  sizes : Vector K 8

/-- Read the announcement with the existing scalar parser before any challenge. -/
def announcement (proof : Proof) : Option (List E) :=
  (runPure (VerifierProgram.readScalars 8) ⟨⟨default, [], none⟩, proof, [], {}⟩).map Prod.fst

/-- A witness is a complete, accepted child proof with the required public shape. -/
def ChildStatement.Accepts (s : ChildStatement) (proof : Proof) : Prop :=
  leanVmVerifier (m := Id) keccakF1600 s.program s.input proof = true ∧
    announcement proof = some (s.sizes.toList.map ofK)

/-- The shape is unique even when two different row counts give the same table height. -/
theorem child_shape_unique {s t : ChildStatement} {p : Proof}
    (hs : s.Accepts p) (ht : t.Accepts p) : s.sizes = t.sizes := by
  have h := congrArg (List.map (fun x : E ↦ x.limb 0)) (Option.some.inj (hs.2.symm.trans ht.2))
  have recover : (fun x : E ↦ x.limb 0) ∘ ofK = id := by
    funext x
    rfl
  simp only [List.map_map, recover, List.map_id] at h
  exact Vector.toList_inj.mp h

end

end LeanVM.Privacy
