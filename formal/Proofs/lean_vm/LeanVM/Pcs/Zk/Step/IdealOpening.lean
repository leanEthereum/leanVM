module

public import LeanVM.Pcs.Zk.Step.BadSplit
public import LeanVM.Pcs.Zk.Alg.BadCount
public import LeanVM.Protocol.FieldOracle
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# The ideal opening

The challenges of an opening whose every draw is fresh, as an experiment with no oracle
(`idealOpening`): the out-of-domain point is the first of `zkAttempts` uniform points with no
coordinate in `K`; the point and the batching challenge are chosen from it, by any rule; the six
fold challenges of level `0` are uniform; the opened positions follow any law.

* `idealOpening_foldInK_le`: a fold challenge is in `K` with probability at most `foldError`.
* `idealOpening_not_good_le`: the challenges are not `good` with probability at most `goodError`,
  for any law of at most `2^9 - 3` positions.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec LeanPcs.ZkAlg
open scoped ENNReal

/-! ## The experiment -/

/-- **The out-of-domain point of the ideal commitment** after `k + 1` attempts, as its
coordinates: the first of `k + 1` uniform points with no coordinate in `K`, the last if each has
one. -/
noncomputable def idealPoint (m : Nat) : Nat → ProbComp (Fin m → E)
  | 0 => $ᵗ (Fin m → E)
  | k + 1 => ($ᵗ (Fin m → E)) >>= fun w ↦
      if ((List.ofFn w).all fun x ↦ !inK x) = true then pure w else idealPoint m k

/-- **The ideal opening** of data of `2^n` words, with the challenges it draws: the
out-of-domain point `z` of the ideal commitment, the point and the batching challenge that
`choose` gives from `z`, six uniform fold challenges of level `0`, and opened positions drawn by
`queries`. -/
noncomputable def idealDraws {n : Nat} (choose : List E → Vector E n × E)
    (queries : ProbComp (List Nat)) : ProbComp (Vector E n × List E × Level0Coins) :=
  idealPoint (n + 2) (zkAttempts - 1) >>= fun w ↦
    ($ᵗ (Fin Whir.initialFold → E)) >>= fun a ↦
      queries >>= fun positions ↦
        pure ((choose (List.ofFn w)).1, List.ofFn w,
          ⟨(choose (List.ofFn w)).2, List.ofFn a, positions⟩)

/-- **Whether the challenges of the ideal opening are in `B`.** -/
noncomputable def idealOpening {n : Nat} (B : Vector E n → List E → Level0Coins → Prop)
    (choose : List E → Vector E n × E) (queries : ProbComp (List Nat)) : ProbComp Prop :=
  (fun y ↦ B y.1 y.2.1 y.2.2) <$> idealDraws choose queries

/-! ## The error terms -/

/-- **A fold challenge of level `0` in `K`**: six uniform challenges, each in `K` with
probability `2^-128`. -/
noncomputable def foldError : ℝ := 6 / 2 ^ 128

/-- **The challenges of the ideal opening are not good.** It pays: a coordinate of the
out-of-domain point in `K` (`2 · 32 / 2^128`, the point of the last attempt if both are refused);
a fold challenge in `K` (`6 / 2^128`); the two conjugate clauses of `Bad` (`15 / 2^192` and
`18 / 2^192`); and its third clause, for each of the two attempts (`2 · 9 / 2^192`). -/
noncomputable def goodError : ℝ := 70 / 2 ^ 128 + 51 / 2 ^ 192

set_option warningAsError false in
/-- **A fold challenge of the ideal opening is in `K`** with probability at most `foldError`. -/
theorem idealOpening_foldInK_le {n : Nat} (choose : List E → Vector E n × E)
    (queries : ProbComp (List Nat)) :
    Pr{let b ← idealOpening (fun _ _ coins ↦ ∃ x ∈ coins.alphas, inK x = true) choose
        queries}[b] ≤ ENNReal.ofReal foldError := by
  -- TODO(ZK, WP-F)
  sorry

set_option warningAsError false in
/-- **The challenges of the ideal opening are good** but with probability at most `goodError`,
on an admitted layout, at a point that hides the data, for positions of which there are at most
`2^9 - 3`. -/
theorem idealOpening_not_good_le {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (choose : List E → Vector E n × E) (hchoose : ∀ z, Zk.hides (choose z).1 = true)
    (queries : ProbComp (List Nat))
    (hqueries : ∀ positions ∈ support queries, positions.length + 3 ≤ 2 ^ 9) :
    Pr{let b ← idealOpening (fun p z coins ↦ ¬good n logInvRate p z coins) choose queries}[b] ≤
      ENNReal.ofReal goodError := by
  -- TODO(ZK, WP-F)
  sorry

end LeanPcs.Zk

end
