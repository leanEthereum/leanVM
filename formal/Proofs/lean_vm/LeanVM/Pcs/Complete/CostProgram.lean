module

public import LeanVM.Pcs.Complete.Levels
public import LeanVM.Protocol.Verifier.Cost

/-!
# The cost of the verifier's program

The cost, in leanVM's calculus (`VerifierProgram.Costs`), of leanPCS's `verifyWhir`: the levels'
rounds, each a round polynomial, a proof of work and a challenge (`costs_foldRounds`), then the
levels' commitments, samples and openings (`costs_whirLevels`). On every valid shape the levels
are admitted and `pcsCost` is at most `2^20` at height `36` (`pcsCheck_all`).
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## The fold rounds -/

/-- **The fold rounds of a level cost `11` each**: a round polynomial (`2`), a proof of work
(`5`) and a challenge (`4`); they return one challenge each. -/
theorem costs_foldRounds {height : ℕ} (bits : ℕ) :
    ∀ (rounds : ℕ) (claim : E), VerifierProgram.Costs height (foldRounds bits rounds claim)
      (11 * rounds) fun r ↦ r.1.length = rounds
  | 0, _ => rfl
  | rounds + 1, claim => by
    refine VerifierProgram.Costs.seq (a := 2) (costs_sumcheckRoundPoly 3 claim none)
      (fun msg _ ↦ VerifierProgram.Costs.seq (a := 5) (VerifierProgram.Costs.grindP bits)
        (fun _ _ ↦ VerifierProgram.Costs.seq (a := 4) VerifierProgram.Costs.sampleE
          (fun c _ ↦ VerifierProgram.Costs.seq (costs_foldRounds bits rounds _)
            (fun r hr ↦ ?_) ?_) ?_) ?_) ?_
    · obtain ⟨point, final⟩ := r
      show (c :: point).length = rounds + 1
      simpa using hr
    all_goals simp only [Nat.mul_succ]; omega

/-! ## The levels -/

/-- The cost of the levels from a message of `μ` variables: per level its fold rounds, and, on a
level before the last, the commitment, the out-of-domain point and its value, the proof of work,
the query positions, the batching challenge and the openings at `height`; on the last level the
folded polynomial, the proof of work, the query positions, the openings and the tail sumcheck. -/
def pcsCost (height : ℕ) : ℕ → List Level → ℕ
  | _, [] => 0
  | μ, [level] =>
    level.whir.fold * 11 + 2 ^ (μ - level.whir.fold) + 5 +
      4 * queryRounds (μ - level.whir.fold + level.whir.logInvRate) level.whir.queries +
      VerifierProgram.openCost height level.whir.queries + (μ - level.whir.fold) * roundCost 3
  | μ, level :: next :: rest =>
    level.whir.fold * 11 + 2 + 4 * (μ - level.whir.fold) + 1 + 5 +
      4 * queryRounds (μ - level.whir.fold + level.whir.logInvRate) level.whir.queries +
      4 + VerifierProgram.openCost height level.whir.queries +
      pcsCost height (μ - level.whir.fold) (next :: rest)

/-- Every commitment the levels read from a message of `μ` variables has height at most `height`
and rows of at most `64` words. -/
def pcsHeightsLE (height : ℕ) : ℕ → List Level → Bool
  | _, [] => true
  | _, [_] => true
  | μ, level :: next :: rest =>
    decide (μ - level.whir.fold - next.whir.fold + next.whir.logInvRate ≤ height) &&
      decide (3 * 2 ^ next.whir.fold ≤ 64) &&
      pcsHeightsLE height (μ - level.whir.fold) (next :: rest)

/-- Every query position of the levels has between `1` and `64` bits. -/
def pcsDepthsLE : ℕ → List Level → Bool
  | _, [] => true
  | μ, level :: rest =>
    decide (1 ≤ μ - level.whir.fold + level.whir.logInvRate ∧
      μ - level.whir.fold + level.whir.logInvRate ≤ 64) &&
      pcsDepthsLE (μ - level.whir.fold) rest

section Whir

variable {height : ℕ}

/-- **The levels cost `pcsCost`**, when their commitments have height at most `height` and their
query positions at most `64` bits. -/
theorem costs_whirLevels (logN laneFolds : ℕ) (evaluateBasis : List E → E) :
    ∀ (levels : List Level) (index : ℕ) (s : WhirState) (μ : ℕ),
      logN - s.alphas.length = μ → pcsHeightsLE height μ levels = true →
      pcsDepthsLE μ levels = true →
      VerifierProgram.Costs height (whirLevels logN laneFolds evaluateBasis index levels s)
        (pcsCost height μ levels) fun _ ↦ True
  | [], _, _, _, _, _, _ => trivial
  | ⟨level, bits⟩ :: [], index, s, μ, hμ, _, hD => by
    simp only [pcsDepthsLE, Bool.and_eq_true, decide_eq_true_eq] at hD
    have hr3 : roundCost 3 = 6 := rfl
    simp only [pcsCost]
    generalize hP : 2 ^ (μ - level.fold) = P
    refine VerifierProgram.Costs.seq (costs_foldRounds bits level.fold s.claim)
      (fun r hr ↦ ?_) (by omega)
    obtain ⟨alphas, claim⟩ := r
    simp only at hr
    have hm : logN - (s.alphas ++ alphas).length = μ - level.fold := by
      rw [List.length_append, hr]; omega
    refine VerifierProgram.Costs.seq (VerifierProgram.Costs.readN _) (fun _ _ ↦
      VerifierProgram.Costs.seq (VerifierProgram.Costs.grindP _) (fun _ _ ↦
          VerifierProgram.Costs.seq
        (costs_sampleQueries _ level.queries (by rw [hm]; exact hD.1)) (fun queries hq ↦ ?_)
          ?_) ?_) ?_
    · have hqm := openCost_mono (height := height) hq
      refine VerifierProgram.Costs.seq (VerifierProgram.Costs.queryP index queries) (fun words _ ↦
        VerifierProgram.Costs.seq (VerifierProgram.Costs.require (n := 0) _) (fun _ _ ↦
          VerifierProgram.Costs.seq (costs_sumcheck 3 _ _) (fun r _ ↦ ?_) ?_)
            (Nat.zero_le _)) ?_
      · obtain ⟨tail, claim⟩ := r
        refine VerifierProgram.Costs.seq (VerifierProgram.Costs.require (n := 0) _)
          (fun _ _ ↦ ?_) (Nat.zero_le _)
        exact (VerifierProgram.Costs.pure0 _).mono (Nat.zero_le _) fun _ _ ↦ trivial
      all_goals simp only [hm, hP, hr3, List.length_replicate]
      all_goals omega
    all_goals simp only [hm, hP, hr3]
    all_goals omega
  | ⟨level, bits⟩ :: next :: rest, index, s, μ, hμ, hH, hD => by
    simp only [pcsHeightsLE, Bool.and_eq_true, decide_eq_true_eq] at hH
    rw [pcsDepthsLE, Bool.and_eq_true, decide_eq_true_eq] at hD
    simp only [pcsCost]
    refine VerifierProgram.Costs.seq (costs_foldRounds bits level.fold s.claim)
      (fun r hr ↦ ?_) (by omega)
    obtain ⟨alphas, claim⟩ := r
    simp only at hr
    have hm : logN - (s.alphas ++ alphas).length = μ - level.fold := by
      rw [List.length_append, hr]; omega
    refine VerifierProgram.Costs.seq (VerifierProgram.Costs.commitP _
        (by rw [hm]; exact hH.1.1) hH.1.2) (fun _ _ ↦
      VerifierProgram.Costs.seq (VerifierProgram.Costs.sampleN _) (fun _ _ ↦
      VerifierProgram.Costs.seq VerifierProgram.Costs.readE (fun _ _ ↦
      VerifierProgram.Costs.seq (VerifierProgram.Costs.grindP _) (fun _ _ ↦
      VerifierProgram.Costs.seq
        (costs_sampleQueries _ level.queries (by rw [hm]; exact hD.1)) (fun queries hq ↦ ?_)
          ?_) ?_) ?_) ?_) ?_
    · have hqm := openCost_mono (height := height) hq
      refine VerifierProgram.Costs.seq VerifierProgram.Costs.sampleE (fun lam _ ↦
        VerifierProgram.Costs.seq (VerifierProgram.Costs.queryP index queries) (fun words _ ↦
          (costs_whirLevels logN laneFolds evaluateBasis (next :: rest) (index + 1) _
            (μ - level.fold) (by rw [glueLevel_alphas]; exact hm) hH.2 hD.2).mono ?_
            fun _ h ↦ h) ?_) ?_
      all_goals simp only [hm]
      all_goals omega
    all_goals (try simp only [hm])
    all_goals omega

end Whir

/-! ## The levels of a valid shape -/

/-- Whether the levels of `(n, logInvRate)` are admitted at height `36` and cost, with the
batching challenge, at most `2^20` quarters. -/
def pcsCheck (n logInvRate : ℕ) : Bool :=
  match ladder n logInvRate with
  | some levels =>
    pcsHeightsLE 36 n levels && pcsDepthsLE n levels && decide (4 + pcsCost 36 n levels ≤ 2 ^ 20)
  | none => false

/-- **The levels of every valid shape are admitted and cost at most `2^20 - 4`.** -/
theorem pcsCheck_of_valid {shape : Shape} (h : shape.Valid) :
    pcsCheck shape.n shape.logInvRate = true := by
  have key : ∀ n < maxVariables + 1, ∀ r < 5, Shape.Valid ⟨n, r⟩ → pcsCheck n r = true := by
    decide +kernel
  exact key shape.n (Nat.lt_succ_of_le h.2.1) shape.logInvRate (Nat.lt_succ_of_le h.2.2.2) h

end LeanPcs.Complete

end
