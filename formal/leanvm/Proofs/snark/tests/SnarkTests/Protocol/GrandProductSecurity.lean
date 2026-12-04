import Snark.Bridges.ToArkLib.GrandProductSecurity
import Snark.Bridges.ToArkLib.Oracles
import SnarkTests.Protocol.GrandProduct

/-!
# Grand-product knowledge-soundness tests

Over `E`, on the trees of the grand-product tests.

* **The riders are tracked.** At the last layer of `gkr 1 2`, the rider `1 - x` is zero on the
  coordinates fixed so far exactly when the first combination challenge is its root.
* **The round check is load-bearing.** Without it, the challenge of the second step's first round escapes at every challenge: from a statement outside the stage's relation, whose running claim is the family's plus one, the honest polynomial lands in the next relation at every challenge (`unchecked_round_escape`).
* **The descendants' check is load-bearing.** Without it, from a statement outside the sumcheck's final relation, whose final claim is the family's plus one, the honest descendants land in the relation after the message (`unchecked_children_escape`).
* **Partial points.** The coordinates the state function tracks: the sumcheck challenges fill
  `ρ, …, ρ + j − 1`, the combination challenges `0, …, i − 1`, and together the whole new point.

The refutations take their statement at a variable layer statement and point: a statement
built from the hand run's values puts the trees' evaluation over `E` into a definitional
comparison, which does not finish. They are stated at the honest relations, `family` and `childRel`: with no riders these are the soundness relations, `familyT` at `constTrack` definitionally and `childRelT … 0` by agreement on no challenge being equality, so the verifier refuted is the one soundness is proved for.
-/

namespace SnarkTests.GrandProductSecurity

open Common.Parameters Snark Snark.Gkr Snark.SumcheckRound SnarkTests.GrandProduct CompPoly
  CMlPolynomialEval
open scoped NNReal

/-! ## The riders are tracked -/

instance {n : ℕ} (t : CMlPolynomialEval E n) (σ : Partial E) : Decidable (RestrictedZero t σ) :=
  inferInstanceAs (Decidable (∀ b : Fin (2 ^ n), evalMle t (σ.point b) = 0))

instance (rd : Unit → (∀ i, NoOracle i) → List (Σ τ : Fin 3, CMlPolynomialEval E τ))
    (σ : Partial E) : Decidable (RidersZeroOn 2 rd () noO σ) :=
  List.decidableBAll _ _

-- At the last layer of `gkr 1 2` there is no sumcheck round, and the combination challenges fix
-- the coordinates from `0` up. Before any, the rider is not zero; after the first, it is zero
-- on the coordinates fixed exactly when the challenge is `1`, the root of `1 - x`.
#guard ¬ RidersZeroOn 2 rider () noO (interpPartial 2 (#v[] : Vector E 0) (#v[] : Vector E 0))
#guard RidersZeroOn 2 rider () noO (interpPartial 2 (#v[] : Vector E 0) (#v[one] : Vector E 1))
#guard ¬ RidersZeroOn 2 rider () noO (interpPartial 2 (#v[] : Vector E 0) (#v[a] : Vector E 1))

/-! ## The round check is load-bearing -/

/-- The second step's family, on the tests' three sixteen-leaf trees. -/
def Φ : SumcheckRound.Family E (LayerX Unit E 3 2) NoOracle Unit 4 :=
  family 3 4 sixteen noRiders 2 2

/-- The map of the first round's challenge: the polynomial's value at it is the next claim. -/
def nextClaim (p : MidStmt (LayerX Unit E 3 2) E 0 4) (c : E) :
    SumcheckRound.Stmt (LayerX Unit E 3 2) E 1 :=
  SumcheckRound.next 0 p.1 (SumcheckRound.evaluate 4 p.2 c) c

/-- A verifier that draws the first round's challenge without checking the polynomial lets every
challenge escape: from a running claim off by one, outside the stage's relation, the honest
polynomial lands in the next relation at every challenge. -/
theorem unchecked_round_escape (x : LayerX Unit E 3 2) :
    let p : MidStmt (LayerX Unit E 3 2) E 0 4 :=
      ((x, (#v[], Φ.claim ((x, noO), ()) 0 #v[] + 1)), Φ.poly ((x, noO), ()) 0 #v[])
    ((p, noO), ()) ∉ relMid Φ 0 ∧ ∀ c, ((nextClaim p c, noO), ()) ∈ rel Φ 1 := by
  intro p
  exact ⟨fun h ↦ one_ne_zero (add_eq_left.mp h.1.2), fun c ↦
    ⟨fun r hr ↦ absurd hr List.not_mem_nil,
      (family_honest 3 4 sixteen noRiders 2 2).next ((x, noO), ()) 0 #v[] c (by decide)⟩⟩

/-! ## The descendants' check is load-bearing -/

/-- A verifier that reads the descendants without checking them accepts a statement outside the
sumcheck's final relation: from a final claim off by one, the honest descendants land in the
relation after the message. -/
theorem unchecked_children_escape (x : LayerX Unit E 3 2) (cv : Vector E 2) :
    let s : SumcheckRound.Stmt (LayerX Unit E 3 2) E 2 := (x, (cv, Φ.claim ((x, noO), ()) 2 cv + 1))
    ((s, noO), ()) ∉ rel Φ 2 ∧
      ((childNext 3 2 2 s (children 3 4 sixteen 2 2 x.1.1 noO cv), noO), ()) ∈
        childRel 3 4 sixteen noRiders 2 2 0 := by
  intro s
  exact ⟨fun hmem ↦ one_ne_zero (add_eq_left.mp hmem.2),
    ⟨fun r hr ↦ absurd hr List.not_mem_nil, rfl⟩⟩

/-! ## Partial points -/

/-- Two sumcheck challenges of a radix-four layer. -/
def χ : Vector E 2 := #v[a, b]

/-- Two combination challenges. -/
def u : Vector E 2 := #v[c, one]

-- The sumcheck challenges fill coordinates `2` and `3`; nothing else is fixed.
#guard (List.range 6).map (roundsPartial 2 χ) = [none, none, some a, some b, none, none]
-- One combination challenge fills coordinate `0` as well.
#guard (List.range 6).map (interpPartial 2 χ (#v[c] : Vector E 1)) =
  [some c, none, some a, some b, none, none]
-- Both fill the whole new point `(u, χ)`.
#guard (List.range 6).map (interpPartial 2 χ u) = [some c, some one, some a, some b, none, none]
-- The descendants' coordinates, by the combination challenges alone.
#guard (List.range 3).map (combPartial u) = [some c, some one, none]

end SnarkTests.GrandProductSecurity
