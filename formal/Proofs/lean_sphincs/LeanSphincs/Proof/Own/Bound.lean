module

public import LeanSphincs.Proof.Reduction.OneOracle
public import LeanSphincs.Proof.Transfer.QueryCost

@[expose] public section

/-! The adversary's own hash calls in the one-oracle world, bounded on every path (`OwnBound`), and hash
computations of at most `n` queries (`HashBound`). -/

open OracleComp OracleSpec
open leanSphincs.Transfer (isWeightBound_query_bind_iff)

namespace leanSphincs.Security

variable [Params]

/-- The cost of a query of an adversary of the one-oracle world: one for a hash query. -/
def ownCost : (OracleWorld + SigningSpec).Domain → ℕ
  | .inl (.inr _) => 1
  | _ => 0

/-- `M` itself makes at most `a` hash queries on every path. -/
def OwnBound {α : Type} (M : OracleComp (OracleWorld + SigningSpec) α) (a : ℕ) : Prop :=
  Model.QueryCostAtMost M ownCost a

/-- The adversary itself makes at most `a` hash queries on every path, for every public key. -/
def Adversary.OwnBound (adversary : Adversary) (a : ℕ) : Prop :=
  ∀ pk, Security.OwnBound (adversary.main pk) a

/-- A hash computation makes at most `n` queries on every path. -/
def HashBound {α : Type} (computation : OracleComp HashSpec α) (n : ℕ) : Prop :=
  Model.QueryCostAtMost computation (fun _ => 1) n

theorem ownBound_draw {α : Type} (draw : ℕ)
    (next : Fin (draw + 1) → OracleComp (OracleWorld + SigningSpec) α) (a : ℕ) :
    OwnBound (liftM ((OracleWorld + SigningSpec).query (.inl (.inl draw))) >>= next) a ↔
      ∀ v, OwnBound (next v) a := by
  unfold OwnBound
  rw [isWeightBound_query_bind_iff]
  simp [ownCost]

theorem ownBound_hash {α : Type} (x : HashInput)
    (next : HashOutput → OracleComp (OracleWorld + SigningSpec) α) (a : ℕ) :
    OwnBound (liftM ((OracleWorld + SigningSpec).query (.inl (.inr x))) >>= next) a ↔
      1 ≤ a ∧ ∀ v, OwnBound (next v) (a - 1) := by
  unfold OwnBound
  rw [isWeightBound_query_bind_iff]
  simp [ownCost]

theorem ownBound_sign {α : Type} (message : Message)
    (next : Option Signature → OracleComp (OracleWorld + SigningSpec) α) (a : ℕ) :
    OwnBound (liftM ((OracleWorld + SigningSpec).query (.inr message)) >>= next) a ↔
      ∀ r, OwnBound (next r) a := by
  unfold OwnBound
  rw [isWeightBound_query_bind_iff]
  simp [ownCost]

theorem hashBound_pure {α : Type} (x : α) (n : ℕ) : HashBound (pure x : OracleComp HashSpec α) n := trivial

theorem hashBound_query_bind {α : Type} (x : HashInput) (next : HashOutput → OracleComp HashSpec α) (n : ℕ) :
    HashBound (liftM (HashSpec.query x) >>= next) n ↔ 1 ≤ n ∧ ∀ v, HashBound (next v) (n - 1) := by
  unfold HashBound
  rw [isWeightBound_query_bind_iff]

end leanSphincs.Security
