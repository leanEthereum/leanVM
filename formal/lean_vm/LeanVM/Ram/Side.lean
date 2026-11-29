module

public import Statement.LeanVm
import Common.Linear
import VCVio.OracleComp.QueryTracking.QueryBound.Simulation

/-!
# Side facts of the RAM translation

* `ValidExecution.stepCount_lt`: a valid run takes fewer than `2^128` steps, since it visits
  distinct registers (a repeat would cycle and never halt at `Registers.final`).
* `permutationQueries_length_le`: an adversary of at most `Q` permutation calls leaves at most `Q`
  permutation queries in its transcript.
* `knowledgeSoundness_iff_capped`: `KnowledgeSoundness` is equivalent to its form capped at `2^128`
  queries, past which its bound exceeds one.
* `knowledgeSoundness_of_agree`: an extractor inherits knowledge soundness from one it agrees with
  on accepted proofs of at most `2^128` permutation queries.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanVM.Ram

open LeanVM.Parameters LeanVM.Semantics

/-! ## The step count -/

section Run

variable {κ : ℕ} (program : LeanIsaProgram) (memory : MemoryImage κ)

/-- Runs compose. -/
theorem run_add (a b : ℕ) (r : Registers K) :
    run program memory (a + b) r = run program memory a r >>= run program memory b := by
  induction a generalizing r with
  | zero => simp [run]
  | succ a ih =>
    rw [Nat.add_right_comm, run, run]
    split
    · rfl
    · simp only [ih, Option.bind_eq_bind, Option.bind_assoc]

/-- No step leaves the final state. -/
theorem run_final_succ (m : ℕ) : run program memory (m + 1) (Registers.final program) = none := by
  simp [run]

variable {program memory}

/-- A state that returns to itself never reaches the final state. -/
theorem run_ne_final_of_cycle {x : Registers K} {p : ℕ} (hp : 0 < p)
    (hx : run program memory p x = some x) (d : ℕ) :
    run program memory d x ≠ some (Registers.final program) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    rcases lt_or_ge d p with h | h
    · have hrun := run_add program memory d (p - d) x
      obtain ⟨m, hm⟩ : ∃ m, p - d = m + 1 := ⟨p - d - 1, by omega⟩
      rw [Nat.add_sub_cancel' h.le, hx, hd, hm, Option.bind_eq_bind, Option.bind_some,
        run_final_succ] at hrun
      exact Option.some_ne_none _ hrun
    · have hrun := run_add program memory p (d - p) x
      rw [Nat.add_sub_cancel' h, hx, Option.bind_eq_bind, Option.bind_some] at hrun
      exact ih (d - p) (by omega) (hrun ▸ hd)

end Run

/-- Registers embed into pairs of 64-bit words. -/
theorem registers_encode_injective :
    Function.Injective fun r : Registers K ↦
      ((BF64.toBitVec r.pc).toFin, (BF64.toBitVec r.fp).toFin) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [Prod.mk.injEq] at h
  rw [BF64.ext (BitVec.toFin_inj.1 h.1), BF64.ext (BitVec.toFin_inj.1 h.2)]

end LeanVM.Ram

open LeanVM.Parameters LeanVM.Ram in
/-- **A valid run takes fewer than `2^128` steps**: its `stepCount + 1` states are distinct, a
repeat being a cycle that never reaches `Registers.final`, and there are `2^128` registers. -/
theorem LeanVM.Semantics.ValidExecution.stepCount_lt {program : LeanIsaProgram}
    {input : PublicInput} {t : Execution program} (h : ValidExecution program input t) :
    t.stepCount < 2 ^ 128 := by
  have hrun := h.2
  have hsplit (i : ℕ) (hi : i ≤ t.stepCount) :
      run program t.memory i Registers.initial >>= run program t.memory (t.stepCount - i) =
        some (Registers.final program) := by
    rw [← run_add, Nat.add_sub_cancel' hi, hrun]
  have hex (i : Fin (t.stepCount + 1)) :
      ∃ r, run program t.memory i Registers.initial = some r := by
    have := hsplit i (Nat.lt_succ_iff.1 i.2)
    cases hi : run program t.memory i Registers.initial with
    | none => simp [hi] at this
    | some r => exact ⟨r, rfl⟩
  choose s hs using hex
  have hne (i j : Fin (t.stepCount + 1)) (hij : i < j) : s i ≠ s j := by
    intro heq
    have hij' : (i : ℕ) < j := hij
    have hj : (j : ℕ) = i + (j - i) := by omega
    have hcyc : run program t.memory (j - i) (s i) = some (s i) := by
      have := hs j
      rw [hj, run_add, hs i, Option.bind_eq_bind, Option.bind_some, ← heq] at this
      exact this
    have hfin := hsplit i (Nat.lt_succ_iff.1 i.2)
    rw [hs i, Option.bind_eq_bind, Option.bind_some] at hfin
    exact run_ne_final_of_cycle (p := j - i) (by omega) hcyc _ hfin
  have hinj : Function.Injective s := fun i j heq ↦ by
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd heq (hne i j hij)
    · exact hij
    · exact absurd heq.symm (hne j i hij)
  have hcard := Fintype.card_le_of_injective _ (registers_encode_injective.comp hinj)
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, ← pow_add] at hcard
  exact Nat.lt_of_succ_le hcard

namespace LeanVM.Ram

open Common (OracleQueryLog RandomPermutationOracles queryPermutation)

/-! ## The permutation queries of a transcript -/

/-- Appending a query adds one permutation query if it is a permutation call. -/
theorem permutationQueries_append_length (T : OracleQueryLog) (t : RandomPermutationOracles.Domain)
    (u : RandomPermutationOracles.Range t) :
    (permutationQueries (T ++ [⟨t, u⟩])).length =
      (permutationQueries T).length + if t.isRight = true then 1 else 0 := by
  rcases t with t | t <;> simp [permutationQueries, List.filterMap_append]

/-- A permutation-call cost bound is a bound on the queries to `π` and `π⁻¹`. -/
theorem isQueryBoundP_of_queryCostAtMost {α : Type} {oa : OracleComp RandomPermutationOracles α}
    {Q : ℕ} (h : Common.QueryCostAtMost oa Common.permutationCallCost Q) :
    IsQueryBoundP oa (fun t ↦ t.isRight = true) Q :=
  (isQueryBound_congr (fun t b ↦ by
      rcases t with t | t <;> simp [Common.permutationCallCost, Nat.one_le_iff_ne_zero,
        Nat.pos_iff_ne_zero])
    (fun t b ↦ by rcases t with t | t <;> simp [Common.permutationCallCost])).1 h

/-- An outcome of the experiment: the adversary's logged run, then the verifier's verdict, which
is a possible output of the verifier over any answers of `π`. -/
theorem mem_support_knowledgeSoundnessExperiment {adversary : RandomPermutationAdversary}
    {o : ExperimentOutcome} (ho : o ∈ support (knowledgeSoundnessExperiment adversary)) :
    (((o.program, o.input), o.proof), o.transcript) ∈
        support ((simulateQ Common.loggedOracles adversary).run []) ∧
      o.accepted ∈ support (leanVmVerifier queryPermutation o.program o.input o.proof) := by
  have ho := support_simulateQ_run'_subset _ _ _ ho
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ho
  obtain ⟨⟨⟨⟨prog, input⟩, π⟩, T⟩, hT, b, hb, rfl⟩ := ho
  exact ⟨hT, hb⟩

/-- **An adversary of at most `Q` permutation calls leaves at most `Q` permutation queries in its
transcript**, on every outcome of the experiment. -/
theorem permutationQueries_length_le {adversary : RandomPermutationAdversary} {Q : ℕ}
    (hA : Common.QueryCostAtMost adversary Common.permutationCallCost Q) {o : ExperimentOutcome}
    (ho : o ∈ support (knowledgeSoundnessExperiment adversary)) :
    (permutationQueries o.transcript).length ≤ Q := by
  have hstep (t : RandomPermutationOracles.Domain) (T : OracleQueryLog)
      (z : RandomPermutationOracles.Range t × OracleQueryLog)
      (hz : z ∈ support ((Common.loggedOracles t).run T)) :
      (permutationQueries z.2).length =
        (permutationQueries T).length + if t.isRight = true then 1 else 0 := by
    simp only [Common.loggedOracles, StateT.run_bind, StateT.run_monadLift, StateT.run_modify,
      StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact permutationQueries_append_length T t u
  have := (isQueryBoundP_of_queryCostAtMost hA).cost_le_of_mem_support_run_simulateQ
    (fun T ↦ (permutationQueries T).length)
    (fun t ht T z hz ↦ by simp [hstep t T z hz, ht])
    (fun t ht T z hz ↦ by simp [hstep t T z hz, ht]) [] _
    (mem_support_knowledgeSoundnessExperiment ho).1
  simpa [permutationQueries] using this

/-! ## Knowledge soundness under a query cap -/

/-- `KnowledgeSoundness` capped at `Q ≤ 2^128`. -/
def KnowledgeSoundnessCapped (extractor : StraightLineExtractor) : Prop :=
  ∀ (adversary : RandomPermutationAdversary) (Q : ℕ),
    Common.QueryCostAtMost adversary Common.permutationCallCost Q → Q ≤ 2 ^ 128 →
    Pr{let outcome ← knowledgeSoundnessExperiment adversary}[
        BreaksKnowledgeSoundness extractor outcome] ≤
      knowledgeSoundnessBound Q

/-- Past `2^128` queries the bound of `KnowledgeSoundness` exceeds one. -/
private theorem one_le_knowledgeSoundnessBound {Q : ℕ} (hQ : 2 ^ 128 < Q) :
    1 ≤ knowledgeSoundnessBound Q := by
  unfold knowledgeSoundnessBound
  exact le_add_right (Common.one_le_mul_inv_two_pow (le_add_right (by
    exact_mod_cast (by norm_num : 2 ^ 125 ≤ 2 ^ 128).trans hQ.le)))

/-- **`KnowledgeSoundness` is its form capped at `2^128` queries.** -/
theorem knowledgeSoundness_iff_capped (extractor : StraightLineExtractor) :
    KnowledgeSoundnessCapped extractor ↔ KnowledgeSoundness extractor :=
  ⟨fun h A Q hA ↦ (le_or_gt Q (2 ^ 128)).elim (h A Q hA) fun hQ ↦
      (prEvent_le_one _).trans (one_le_knowledgeSoundnessBound hQ),
    fun h A Q hA _ ↦ h A Q hA⟩

/-- **Agreement on the experiment's accepted outcomes**: an extractor that agrees with `e'` on
every outcome the verifier accepts with at most `2^128` permutation queries breaks soundness on
the same outcomes, so inherits its knowledge soundness. -/
theorem knowledgeSoundness_of_agree_on_outcomes {e e' : StraightLineExtractor}
    (h : ∀ adversary (o : ExperimentOutcome),
      o ∈ support (knowledgeSoundnessExperiment adversary) → o.accepted = true →
      (permutationQueries o.transcript).length ≤ 2 ^ 128 →
      e o.program o.input o.transcript o.proof = e' o.program o.input o.transcript o.proof) :
    KnowledgeSoundness e' → KnowledgeSoundness e := by
  intro he'
  refine (knowledgeSoundness_iff_capped e).1 fun A Q hA hQ ↦ le_of_eq_of_le
    (prEvent_congr_of_support _ _ _ fun o ho ↦ ?_) (he' A Q hA)
  have hN := (permutationQueries_length_le hA ho).trans hQ
  unfold BreaksKnowledgeSoundness
  exact and_congr_right fun hacc ↦ by rw [h A o ho hacc hN]

/-- **Agreement on accepted proofs**: extractors that agree on every input of at most `2^128`
permutation queries whose proof the verifier can accept (`true` is a possible verdict, over some
answers of `π`) have the same knowledge soundness. -/
theorem knowledgeSoundness_of_agree {e e' : StraightLineExtractor}
    (h : ∀ prog input T π, (permutationQueries T).length ≤ 2 ^ 128 →
      true ∈ support (leanVmVerifier queryPermutation prog input π) →
      e prog input T π = e' prog input T π) :
    KnowledgeSoundness e' → KnowledgeSoundness e :=
  knowledgeSoundness_of_agree_on_outcomes fun _ _ ho hacc hN ↦
    h _ _ _ _ hN (hacc ▸ (mem_support_knowledgeSoundnessExperiment ho).2)

end LeanVM.Ram

end
