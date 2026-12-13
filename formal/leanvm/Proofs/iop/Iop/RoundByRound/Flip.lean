/-
  Iop.RoundByRound.Flip

  WHIR's round-by-round notions (`Theory.Iop.Verifier.Knowledge`) and their extension to
  reductions against the specifications (`Spec`): the flip probability of a round is at most the
  potential, a specification gives round-by-round soundness, and round-by-round soundness gives a
  specification.
-/

module

public import Iop.RoundByRound.SpecRules.Frame
public import Theory.Iop.Verifier.Knowledge
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Flip probabilities and specifications

* `flipProbCont_le_V`: from a history in an invalid state, if the state is `1` only outside `Invalid` and away from a rejection on the round's histories, and the potential covers the continuation error at a return at state `0`, the round's flip probability with that continuation error is at most the specification's potential (the potential is a supermartingale over the round's challenges, `1` in a valid state at its end, and covers the continuation error at a return in an invalid state). `flipProb_le_V` is the case of no continuation error (`flipProbCont_zero`).
* `rbrSoundRel_of_spec`: a specification of `p` from `h₀`, returning in an invalid state only values failing the output relation, its start invalid out of the language, gives round-by-round soundness of the reduction with the errors `L` on the first round and `εmax` on the others and the specification's continuation error (every proof of work at most `64` bits, so that the specification's discount `2^-b` is the definition's `2^-min(b, 64)`). `rbrSound_of_spec` is WHIR's case, every output accepted and no continuation error, through `rbrSoundRel_iff`.
* `rbrSoundRel_false`: from the empty language to the empty relation, a program is round-by-round sound when every round that may return covers the continuation error.
* `Spec.ofRbrSoundRel`: round-by-round soundness of a reduction at every start history satisfying `Good` gives a specification from `Good` outside the language, `Invalid` the state `0`, potential the flip probability with the continuation error of the round in progress, returning in an invalid state only values failing the output relation. `Spec.ofRbrSound` is WHIR's case.
-/

namespace Iop

open Common.Parameters Iop.VerifierProgram
open scoped ENNReal

@[expose] public section

variable {α β : Type}

/-! ## Histories -/

/-- **No prover move** among the events. -/
def NoMoves (m : List Ev) : Prop := ∀ e ∈ m, ¬ EndsMove [e]

theorem noMoves_nil : NoMoves [] := fun _ h ↦ absurd h List.not_mem_nil

theorem NoMoves.sample {m : List Ev} (hm : NoMoves m) (c : E) : NoMoves (m ++ [Ev.sample c]) := by
  intro e he
  rcases List.mem_append.1 he with he | he
  · exact hm e he
  · rw [List.mem_singleton.1 he]; simp [EndsMove]

theorem NoMoves.query {m : List Ev} (hm : NoMoves m) (rows : List (List K)) :
    NoMoves (m ++ [Ev.query rows]) := by
  intro e he
  rcases List.mem_append.1 he with he | he
  · exact hm e he
  · rw [List.mem_singleton.1 he]; simp [EndsMove]

/-- A nonempty history with no prover move does not end in one. -/
theorem NoMoves.not_endsMove {m : List Ev} (hm : NoMoves m) (hne : m ≠ []) : ¬ EndsMove m := by
  obtain ⟨m', e, rfl⟩ := List.eq_nil_or_concat m |>.resolve_left hne
  rw [List.concat_eq_append, endsMove_append (List.cons_ne_nil _ _)]
  exact hm e (by simp)

/-- **A prover move preserves the invalid state**, read off the move's event. -/
theorem Spec.invalid_move {p : VerifierProgram α} {Pre : List Ev → Prop} {Post : α → List Ev → Prop}
    {εmax L T : ℝ≥0∞} (S : Spec p Pre Post εmax L T) {h₀ l : List Ev} {e : Ev}
    (hl : p.Reach h₀ (l ++ [e])) (he : EndsMove [e]) (hD : S.Invalid h₀ l) : S.Invalid h₀ (l ++ [e]) := by
  generalize hL : l ++ [e] = L' at hl
  cases hl with
  | nil => simp at hL
  | read x hr ha =>
    obtain ⟨rfl, h⟩ := List.append_inj' hL rfl
    obtain rfl : e = Ev.read x := by simpa using h
    exact S.read x hr ha hD
  | sample c hr ha =>
    obtain ⟨rfl, h⟩ := List.append_inj' hL rfl
    obtain rfl : e = Ev.sample c := by simpa using h
    simp [EndsMove] at he
  | grind hr ha =>
    obtain ⟨rfl, h⟩ := List.append_inj' hL rfl
    obtain rfl := List.singleton_inj.1 h
    exact S.grind hr ha hD
  | commit word hr ha hw =>
    obtain ⟨rfl, h⟩ := List.append_inj' hL rfl
    obtain rfl := List.singleton_inj.1 h
    exact S.commit word hr ha hw hD
  | query hr ha hans =>
    obtain ⟨rfl, h⟩ := List.append_inj' hL rfl
    obtain rfl := List.singleton_inj.1 h
    simp [EndsMove] at he

/-- **A move of a state function**, read off the move's event: the history before is a run, and the
program there is no rejection. -/
theorem reach_snoc_prefix {p : VerifierProgram α} {h₀ l : List Ev} {e : Ev}
    (hl : p.Reach h₀ (l ++ [e])) : p.Reach h₀ l ∧ p.after l ≠ some .fail := by
  generalize hL : l ++ [e] = L' at hl
  cases hl with
  | nil => simp at hL
  | read x hr ha | sample x hr ha =>
    obtain ⟨rfl, -⟩ := List.append_inj' hL rfl
    exact ⟨hr, by rw [ha]; simp⟩
  | grind hr ha | query hr ha _ =>
    obtain ⟨rfl, -⟩ := List.append_inj' hL rfl
    exact ⟨hr, by rw [ha]; simp⟩
  | commit word hr ha _ =>
    obtain ⟨rfl, -⟩ := List.append_inj' hL rfl
    exact ⟨hr, by rw [ha]; simp⟩

/-- After a commitment node, a run's next event is a well-shaped commitment of its shape. -/
theorem reach_snoc_commit {p : VerifierProgram α} {h₀ l : List Ev} {e : Ev} {ht w r : ℕ}
    {k : VerifierProgram α} (hl : p.Reach h₀ (l ++ [e])) (hc : p.after l = some (.commit ht w r k)) :
    ∃ W, e = .commit ht w W ∧ WellShaped w W := by
  generalize hL : l ++ [e] = L' at hl
  cases hl with
  | nil => simp at hL
  | commit word hr ha hw =>
    obtain ⟨rfl, h⟩ := List.append_inj' hL rfl
    obtain rfl := List.singleton_inj.1 h
    rw [hc, Option.some.injEq, VerifierProgram.commit.injEq] at ha
    obtain ⟨rfl, rfl, -⟩ := ha
    exact ⟨word, rfl, hw⟩
  | read x hr ha | sample x hr ha =>
    obtain ⟨rfl, -⟩ := List.append_inj' hL rfl
    simp [hc] at ha
  | grind hr ha | query hr ha _ =>
    obtain ⟨rfl, -⟩ := List.append_inj' hL rfl
    simp [hc] at ha

/-! ## Proofs of work -/

/-- A run ends with a proof of work of the program, so with at most `B` bits when every proof of
work of the program has at most `B` bits. -/
theorem grindBits_le_of_reach {p : VerifierProgram α} {B : ℕ}
    (hB : ∀ l b k, p.after l = some (.grind b k) → b ≤ B) {h₀ l : List Ev} (hl : p.Reach h₀ l) :
    grindBits l ≤ B := by
  cases hl with
  | nil => simp [grindBits]
  | read => simp [grindBits]
  | sample => simp [grindBits]
  | grind _ ha => simpa [grindBits] using hB _ _ _ ha
  | commit => simp [grindBits]
  | query => simp [grindBits]

/-- Below `64` bits, the discount is the specifications' `2^-b`. -/
theorem grindDiscount_eq {l : List Ev} (h : grindBits l ≤ 64) :
    grindDiscount l = (2 : ℝ≥0∞)⁻¹ ^ grindBits l := by
  rw [grindDiscount, min_eq_left h]

/-- The specifications' discount `2^-b` is at most the definition's `2^-min(b, 64)`. -/
theorem pow_grindBits_le (l : List Ev) : (2 : ℝ≥0∞)⁻¹ ^ grindBits l ≤ grindDiscount l :=
  pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.2 (by norm_num)) (min_le_left _ _)

theorem grindDiscount_le_one (l : List Ev) : grindDiscount l ≤ 1 :=
  pow_le_one₀ zero_le (ENNReal.inv_le_one.2 (by norm_num))

theorem grindDiscount_nil : grindDiscount [] = 1 := by simp [grindDiscount, grindBits]

/-! ## The flip probability -/

theorem flipProb_le_one (St : List Ev → Prop) (h₀ : List Ev) :
    ∀ (q : VerifierProgram α) (l : List Ev), flipProb St h₀ q l ≤ 1
  | .sample k, l => by
    simp only [flipProb]
    exact avg_le_one _ fun c ↦ flipProb_le_one St h₀ (k c) _
  | .query i ps k, l => by
    simp only [flipProb]
    cases answer (h₀ ++ l) i ps with
    | none => exact zero_le
    | some rows => exact flipProb_le_one St h₀ (k rows) _
  | .ret _, l | .fail, l | .read _, l | .grind _ _, l | .commit _ _ _ _, l => by
    simp only [flipProb]; split_ifs <;> simp

/-- The flip probability after a prefix is the flip probability of the run after it. -/
theorem flipProb_shift (St : List Ev → Prop) (h₀ l₁ : List Ev) :
    ∀ (q : VerifierProgram α) (m : List Ev),
      flipProb St h₀ q (l₁ ++ m) = flipProb (fun m' ↦ St (l₁ ++ m')) (h₀ ++ l₁) q m
  | .sample k, m => by
    simp only [flipProb]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [List.append_assoc]
    exact flipProb_shift St h₀ l₁ (k c) _
  | .query i ps k, m => by
    simp only [flipProb]
    rw [List.append_assoc h₀ l₁ m]
    cases answer (h₀ ++ (l₁ ++ m)) i ps with
    | none => rfl
    | some rows =>
      simp only
      rw [List.append_assoc]
      exact flipProb_shift St h₀ l₁ (k rows) _
  | .ret _, m | .fail, m | .read _, m | .grind _ _, m | .commit _ _ _ _, m => by
    simp only [flipProb]

/-- **The flip probability of a sequence**, while its first part does not return within the
round, is its first part's. -/
theorem flipProb_bind_eq (St : List Ev → Prop) (h₀ l : List Ev) (f : α → VerifierProgram β)
    {p : VerifierProgram α} (hr : ∀ m, NoMoves m → ∀ a, p.after (l ++ m) ≠ some (.ret a)) :
    ∀ (q : VerifierProgram α) (m : List Ev), NoMoves m → p.after (l ++ m) = some q →
      flipProb St h₀ (q.bind f) (l ++ m) = flipProb St h₀ q (l ++ m)
  | .ret a, m, hm, ha => absurd ha (hr m hm a)
  | .sample k, m, hm, ha => by
    simp only [VerifierProgram.bind, flipProb]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [List.append_assoc]
    refine flipProb_bind_eq St h₀ l f hr (k c) _ (hm.sample c) ?_
    rw [← List.append_assoc, after_snoc _ ha]
    simp [VerifierProgram.after]
  | .query i ps k, m, hm, ha => by
    simp only [VerifierProgram.bind, flipProb]
    cases hans : answer (h₀ ++ (l ++ m)) i ps with
    | none => rfl
    | some rows =>
      simp only
      rw [List.append_assoc]
      refine flipProb_bind_eq St h₀ l f hr (k rows) _ (hm.query rows) ?_
      rw [← List.append_assoc, after_snoc _ ha]
      simp [VerifierProgram.after]
  | .fail, m, _, _ | .read _, m, _, _ | .grind _ _, m, _, _ | .commit _ _ _ _, m, _, _ => by
    simp only [VerifierProgram.bind, flipProb]

theorem flipProbCont_le_one (St : List Ev → Prop) (T : ℝ≥0∞) (h₀ : List Ev) :
    ∀ (q : VerifierProgram α) (l : List Ev), flipProbCont St T h₀ q l ≤ 1
  | .sample k, l => by
    simp only [flipProbCont]
    exact avg_le_one _ fun c ↦ flipProbCont_le_one St T h₀ (k c) _
  | .query i ps k, l => by
    simp only [flipProbCont]
    cases answer (h₀ ++ l) i ps with
    | none => exact zero_le
    | some rows => exact flipProbCont_le_one St T h₀ (k rows) _
  | .ret _, l => by
    simp only [flipProbCont]; split_ifs
    exacts [le_rfl, min_le_left _ _]
  | .fail, l | .read _, l | .grind _ _, l | .commit _ _ _ _, l => by
    simp only [flipProbCont]; split_ifs <;> simp

/-- **With no continuation error, the flip probability is WHIR's.** -/
theorem flipProbCont_zero (St : List Ev → Prop) (h₀ : List Ev) :
    ∀ (q : VerifierProgram α) (l : List Ev), flipProbCont St 0 h₀ q l = flipProb St h₀ q l
  | .sample k, l => by
    simp only [flipProbCont, flipProb]
    congr 1
    exact Finset.sum_congr rfl fun c _ ↦ flipProbCont_zero St h₀ (k c) _
  | .query i ps k, l => by
    simp only [flipProbCont, flipProb]
    cases answer (h₀ ++ l) i ps with
    | none => rfl
    | some rows => exact flipProbCont_zero St h₀ (k rows) _
  | .ret _, l => by simp only [flipProbCont, flipProb, min_eq_right zero_le]
  | .fail, l | .read _, l | .grind _ _, l | .commit _ _ _ _, l => by
    simp only [flipProbCont, flipProb]

/-- **The flip probability is at most the potential**: from `l`, if along the round's histories
the state is `1` only outside `Invalid` and away from a rejection, and the potential covers the
continuation error `T` at a return at state `0`, the round ends at state `1`, or returns at state
`0` counted `min 1 T`, with probability at most the potential. -/
theorem flipProbCont_le_V {p : VerifierProgram α} {Pre : List Ev → Prop}
    {Post : α → List Ev → Prop} {εmax L T' : ℝ≥0∞} (S : Spec p Pre Post εmax L T')
    (St : List Ev → Prop) (T : ℝ≥0∞) (h₀ l : List Ev)
    (hSt : ∀ m, NoMoves m → p.Reach h₀ (l ++ m) → St (l ++ m) →
      ¬ S.Invalid h₀ (l ++ m) ∧ p.after (l ++ m) ≠ some .fail)
    (hRet : ∀ m a, NoMoves m → p.Reach h₀ (l ++ m) → p.after (l ++ m) = some (.ret a) →
      ¬ St (l ++ m) → min 1 T ≤ S.V h₀ (l ++ m)) :
    ∀ (q : VerifierProgram α) (m : List Ev), NoMoves m → p.Reach h₀ (l ++ m) →
      p.after (l ++ m) = some q → flipProbCont St T h₀ q (l ++ m) ≤ S.V h₀ (l ++ m)
  | .sample k, m, hm, hl, ha => by
    simp only [flipProbCont]
    calc (Fintype.card E : ℝ≥0∞)⁻¹ * ∑ c : E, flipProbCont St T h₀ (k c) (l ++ m ++ [Ev.sample c])
        ≤ (Fintype.card E : ℝ≥0∞)⁻¹ * ∑ c : E, S.V h₀ (l ++ m ++ [Ev.sample c]) := by
          gcongr with c
          have h := flipProbCont_le_V S St T h₀ l hSt hRet (k c) (m ++ [Ev.sample c])
            (hm.sample c) (by rw [← List.append_assoc]; exact .sample c hl ha)
            (by rw [← List.append_assoc, after_snoc _ ha]; simp [VerifierProgram.after])
          rwa [← List.append_assoc] at h
      _ ≤ S.V h₀ (l ++ m) := S.sample hl ha
  | .query i ps k, m, hm, hl, ha => by
    simp only [flipProbCont]
    cases hans : answer (h₀ ++ (l ++ m)) i ps with
    | none => exact zero_le
    | some rows =>
      simp only
      have h := flipProbCont_le_V S St T h₀ l hSt hRet (k rows) (m ++ [Ev.query rows])
        (hm.query rows) (by rw [← List.append_assoc]; exact .query hl ha hans)
        (by rw [← List.append_assoc, after_snoc _ ha]; simp [VerifierProgram.after])
      rw [← List.append_assoc] at h
      exact h.trans (S.query hl ha hans)
  | .read _, m, hm, hl, ha | .grind _ _, m, hm, hl, ha | .commit _ _ _ _, m, hm, hl, ha => by
    simp only [flipProbCont]
    split_ifs with hs
    · exact S.moveEnd hl ha trivial (hSt m hm hl hs).1
    · exact zero_le
  | .ret _, m, hm, hl, ha => by
    simp only [flipProbCont]
    split_ifs with hs
    · exact S.retEnd hl ha (hSt m hm hl hs).1
    · exact hRet m _ hm hl ha hs
  | .fail, m, hm, hl, ha => by
    simp only [flipProbCont]
    split_ifs with hs
    · exact absurd ha (hSt m hm hl hs).2
    · exact zero_le

/-- **The flip probability is at most the potential**: `flipProbCont_le_V` with no continuation
error. -/
theorem flipProb_le_V {p : VerifierProgram α} {Pre : List Ev → Prop}
    {Post : α → List Ev → Prop} {εmax L T : ℝ≥0∞} (S : Spec p Pre Post εmax L T)
    (St : List Ev → Prop) (h₀ l : List Ev)
    (hSt : ∀ m, NoMoves m → p.Reach h₀ (l ++ m) → St (l ++ m) →
      ¬ S.Invalid h₀ (l ++ m) ∧ p.after (l ++ m) ≠ some .fail) :
    ∀ (q : VerifierProgram α) (m : List Ev), NoMoves m → p.Reach h₀ (l ++ m) →
      p.after (l ++ m) = some q → flipProb St h₀ q (l ++ m) ≤ S.V h₀ (l ++ m) :=
  fun q m hm hl ha ↦ flipProbCont_zero St h₀ q _ ▸
    flipProbCont_le_V S St 0 h₀ l hSt (fun _ _ _ _ _ _ ↦ (min_le_right _ _).trans zero_le) q m hm
      hl ha

/-- `flipProbCont_le_V` at the history itself. -/
theorem flipProbCont_le_V₀ {p : VerifierProgram α} {Pre : List Ev → Prop}
    {Post : α → List Ev → Prop} {εmax L T' : ℝ≥0∞} (S : Spec p Pre Post εmax L T')
    (St : List Ev → Prop) (T : ℝ≥0∞) {h₀ l : List Ev} {q : VerifierProgram α}
    (hSt : ∀ m, NoMoves m → p.Reach h₀ (l ++ m) → St (l ++ m) →
      ¬ S.Invalid h₀ (l ++ m) ∧ p.after (l ++ m) ≠ some .fail)
    (hRet : ∀ m a, NoMoves m → p.Reach h₀ (l ++ m) → p.after (l ++ m) = some (.ret a) →
      ¬ St (l ++ m) → min 1 T ≤ S.V h₀ (l ++ m))
    (hl : p.Reach h₀ l) (ha : p.after l = some q) : flipProbCont St T h₀ q l ≤ S.V h₀ l := by
  simpa using flipProbCont_le_V S St T h₀ l hSt hRet q [] noMoves_nil (by simpa using hl)
    (by simpa using ha)

/-- `flipProb_le_V` at the history itself. -/
theorem flipProb_le_V₀ {p : VerifierProgram α} {Pre : List Ev → Prop}
    {Post : α → List Ev → Prop} {εmax L T : ℝ≥0∞} (S : Spec p Pre Post εmax L T)
    (St : List Ev → Prop) {h₀ l : List Ev} {q : VerifierProgram α}
    (hSt : ∀ m, NoMoves m → p.Reach h₀ (l ++ m) → St (l ++ m) →
      ¬ S.Invalid h₀ (l ++ m) ∧ p.after (l ++ m) ≠ some .fail)
    (hl : p.Reach h₀ l) (ha : p.after l = some q) : flipProb St h₀ q l ≤ S.V h₀ l := by
  simpa using flipProb_le_V S St h₀ l hSt q [] noMoves_nil (by simpa using hl) (by simpa using ha)

/-- At a node that is neither a challenge nor an opening, the flip probability is the state. -/
theorem flipProb_zero_of_not {St : List Ev → Prop} {h₀ l : List Ev} {q : VerifierProgram α}
    (hq : (∀ k, q ≠ .sample k) ∧ ∀ i ps k, q ≠ .query i ps k) (hs : ¬ St l) :
    flipProb St h₀ q l = 0 := by
  cases q with
  | sample k => exact absurd rfl (hq.1 k)
  | query i ps k => exact absurd rfl (hq.2 i ps k)
  | _ => simp [flipProb, hs]

/-- **With the state `0` throughout**, the flip probability is at most the continuation error. -/
theorem flipProbCont_false_le (T : ℝ≥0∞) (h₀ : List Ev) :
    ∀ (q : VerifierProgram α) (l : List Ev), flipProbCont (fun _ ↦ False) T h₀ q l ≤ min 1 T
  | .sample k, l => by
    simp only [flipProbCont]
    calc _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ * ∑ _c : E, min 1 T := by
          gcongr with c
          exact flipProbCont_false_le T h₀ (k c) _
      _ = min 1 T := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  | .query i ps k, l => by
    simp only [flipProbCont]
    cases answer (h₀ ++ l) i ps with
    | none => exact zero_le
    | some rows => exact flipProbCont_false_le T h₀ (k rows) _
  | .ret _, l => by simp [flipProbCont]
  | .fail, l | .read _, l | .grind _ _, l | .commit _ _ _ _, l => by simp [flipProbCont]

/-- **With the state `0` throughout and no return within the round**, the flip probability is
`0`. -/
theorem flipProbCont_false_eq_zero (T : ℝ≥0∞) (h₀ : List Ev) :
    ∀ (q : VerifierProgram α) (l : List Ev), (∀ m a, NoMoves m → q.after m ≠ some (.ret a)) →
      flipProbCont (fun _ ↦ False) T h₀ q l = 0
  | .sample k, l, h => by
    simp only [flipProbCont]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun c _ ↦ ?_)
    refine flipProbCont_false_eq_zero T h₀ (k c) _ fun m a hm ↦ ?_
    refine h (Ev.sample c :: m) a (fun e he ↦ ?_)
    rcases List.mem_cons.1 he with rfl | he
    · simp [EndsMove]
    · exact hm e he
  | .query i ps k, l, h => by
    simp only [flipProbCont]
    cases answer (h₀ ++ l) i ps with
    | none => rfl
    | some rows =>
      refine flipProbCont_false_eq_zero T h₀ (k rows) _ fun m a hm ↦ ?_
      refine h (Ev.query rows :: m) a (fun e he ↦ ?_)
      rcases List.mem_cons.1 he with rfl | he
      · simp [EndsMove]
      · exact hm e he
  | .ret a, l, h => absurd (by simp [VerifierProgram.after]) (h [] a noMoves_nil)
  | .fail, l, _ | .read _, l, _ | .grind _ _, l, _ | .commit _ _ _ _, l, _ => by
    simp [flipProbCont]

/-! ## From specifications to round-by-round soundness -/

/-- At a rejection, the flip probability is the state. -/
theorem flipProbCont_fail {St : List Ev → Prop} {T : ℝ≥0∞} {h₀ l : List Ev} (hs : ¬ St l) :
    flipProbCont St T h₀ (.fail : VerifierProgram α) l = 0 := by
  simp [flipProbCont, hs]

open Classical in
/-- **Round-by-round soundness of a reduction from a specification** of `p` from the one start
history `h₀`, in which `p` returns in an invalid state only values failing `Out`, starting in an
invalid state out of the language: the state is the language on the empty history and, after it,
outside `Invalid` and away from a rejection; errors `L` on the first round and `εmax` on the
others, the specification's continuation error `T`, every proof of work at most `64` bits. -/
theorem rbrSoundRel_of_spec {p : VerifierProgram α} {h₀ : List Ev} {Pre : List Ev → Prop}
    {Post : α → List Ev → Prop} {Lang : Prop} {Out : α → Prop} {εmax L T : ℝ≥0∞}
    (S : Spec p (fun h ↦ h = h₀ ∧ Pre h) Post εmax L T) (hPre : ¬ Lang → Pre h₀)
    (hPost : ∀ a h, Post a h → ¬ Out a) (hg : ∀ l b k, p.after l = some (.grind b k) → b ≤ 64) :
    RbrSoundRel p h₀ Lang Out (fun l ↦ if l = [] then L else εmax) T := by
  let St : List Ev → Prop := fun l ↦ if l = [] then Lang else ¬ S.Invalid h₀ l ∧ p.after l ≠ some .fail
  have hD0 : ¬ Lang → S.Invalid h₀ [] := fun h ↦ S.start_invalid h₀ ⟨rfl, hPre h⟩
  have hSt : ∀ l, l ≠ [] → (St l ↔ ¬ S.Invalid h₀ l ∧ p.after l ≠ some .fail) := fun l hl ↦ by
    simp [St, hl]
  -- At state `0`, the history is in an invalid state or rejected.
  have hD : ∀ {l : List Ev}, ¬ St l → S.Invalid h₀ l ∨ p.after l = some .fail := by
    intro l hn
    by_cases h0 : l = []
    · subst h0; exact .inl (hD0 (by simpa [St] using hn))
    · by_contra hc
      exact hn ((hSt l h0).2 (not_or.1 hc))
  refine ⟨{ St := St, empty := by simp [St], move := ?_, full := ?_ }, ?_⟩
  · intro l e hl he hn
    have hDl : S.Invalid h₀ l := (hD hn).resolve_right (reach_snoc_prefix hl).2
    rw [hSt _ (by simp)]
    exact fun h ↦ h.1 (S.invalid_move hl he hDl)
  · intro l a hl ha ho
    by_contra hn
    rcases hD hn with h | h
    · exact hPost a _ (S.post hl ha h) ho
    · exact absurd (ha.symm.trans h) (by simp)
  · intro l q hl hb ha hn hlt
    by_contra hL
    -- On the round's histories, the state is `1` only outside `Invalid`.
    have hSt' : ∀ m, NoMoves m → p.Reach h₀ (l ++ m) → St (l ++ m) →
        ¬ S.Invalid h₀ (l ++ m) ∧ p.after (l ++ m) ≠ some .fail := fun m _ _ hs ↦ by
      by_cases h0 : l ++ m = []
      · rw [h0] at hs ⊢; exact absurd (by simpa [St] using hs) hL
      · exact (hSt _ h0).1 hs
    -- A return at state `0` is in an invalid state, where the potential covers the continuation
    -- error.
    have hRet : ∀ m a, NoMoves m → p.Reach h₀ (l ++ m) → p.after (l ++ m) = some (.ret a) →
        ¬ St (l ++ m) → min 1 T ≤ S.V h₀ (l ++ m) := fun m a _ hr ha' hs ↦
      S.retInvalid hr ha' ((hD hs).resolve_right (by rw [ha']; simp))
    rcases hD hn with hDl | hf
    · have hle := flipProbCont_le_V₀ S St T hSt' hRet hl ha
      rcases hb with rfl | hm
      · have := S.start_V h₀ ⟨rfl, hPre hL⟩
        simp only [grindDiscount_nil, one_mul, ↓reduceIte] at hlt
        exact absurd (hle.trans this) (not_le.2 hlt)
      · have hne : l ≠ [] := by rintro rfl; simp [EndsMove] at hm
        have hbd := S.bound hl hne hm hDl
        rw [grindDiscount_eq (grindBits_le_of_reach hg hl)] at hlt
        simp only [hne, ↓reduceIte] at hlt
        exact absurd ((mul_le_mul_of_nonneg_left hle zero_le).trans hbd) (not_le.2 hlt)
    · rw [ha, Option.some.injEq] at hf
      subst hf
      rw [flipProbCont_fail hn, mul_zero] at hlt
      exact absurd hlt (not_lt.2 zero_le)

/-- **WHIR's round-by-round soundness** is round-by-round soundness of a reduction with every
output accepted and no continuation error. -/
theorem rbrSoundRel_iff {p : VerifierProgram α} {h₀ : List Ev} {Lang : Prop}
    {ε : List Ev → ℝ≥0∞} : RbrSoundRel p h₀ Lang (fun _ ↦ True) ε 0 ↔ RbrSound p h₀ Lang ε := by
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨⟨S.St, S.empty, S.move, fun hl ha ↦ S.full hl ha trivial⟩,
      fun hl hb ha hn hlt ↦ hS hl hb ha hn ?_⟩
    rwa [flipProbCont_zero]
  · rintro ⟨S, hS⟩
    refine ⟨⟨S.St, S.empty, S.move, fun hl ha _ ↦ S.full hl ha⟩,
      fun hl hb ha hn hlt ↦ hS hl hb ha hn ?_⟩
    rwa [← flipProbCont_zero]

/-- **Round-by-round soundness from a specification** of `p` from the one start history `h₀`, in
which `p` never accepts in an invalid state, starting in an invalid state out of the language:
`rbrSoundRel_of_spec` with every output accepted and no continuation error. -/
theorem rbrSound_of_spec {p : VerifierProgram α} {h₀ : List Ev} {Pre : List Ev → Prop}
    {Post : α → List Ev → Prop} {Lang : Prop} {εmax L : ℝ≥0∞}
    (S : Spec p (fun h ↦ h = h₀ ∧ Pre h) Post εmax L 0) (hPre : ¬ Lang → Pre h₀)
    (hPost : ∀ a h, ¬ Post a h) (hg : ∀ l b k, p.after l = some (.grind b k) → b ≤ 64) :
    RbrSound p h₀ Lang fun l ↦ if l = [] then L else εmax :=
  rbrSoundRel_iff.1 (rbrSoundRel_of_spec S hPre (fun a h hp _ ↦ hPost a h hp) hg)

/-- **A reduction from the empty language to the empty relation** is round-by-round sound, at state
`0` throughout, when every round that may return is within its error with the continuation error
charged at the return, discounted by the round's proof of work. -/
theorem rbrSoundRel_false {p : VerifierProgram α} {h₀ : List Ev} {ε : List Ev → ℝ≥0∞}
    {T : ℝ≥0∞}
    (ht : ∀ l, (l = [] ∨ EndsMove l) → p.MayReturnFrom l → grindDiscount l * min 1 T ≤ ε l) :
    RbrSoundRel p h₀ False (fun _ ↦ False) ε T := by
  refine ⟨⟨fun _ ↦ False, Iff.rfl, fun _ _ h ↦ h, fun _ _ h ↦ h⟩, ?_⟩
  intro l q _ hb ha _ hlt
  refine absurd hlt (not_lt.2 ?_)
  by_cases hr : p.MayReturnFrom l
  · exact (mul_le_mul_of_nonneg_left (flipProbCont_false_le T h₀ q l) zero_le).trans
      (ht l hb hr)
  · have h0 : flipProbCont (fun _ ↦ False) T h₀ q l = 0 :=
      flipProbCont_false_eq_zero T h₀ q l fun m a hm hq ↦
        hr ⟨m, a, hm, by simpa [VerifierProgram.after_append, ha] using hq⟩
    simp only [h0, mul_zero]
    exact zero_le

/-! ## From round-by-round soundness to specifications -/

/-- The state function of a round-by-round sound reduction. -/
noncomputable def RbrSoundRel.state {p : VerifierProgram α} {h₀ : List Ev} {Lang : Prop}
    {Out : α → Prop} {ε : List Ev → ℝ≥0∞} {T : ℝ≥0∞} (h : RbrSoundRel p h₀ Lang Out ε T) :
    StateFunctionRel p h₀ Lang Out :=
  Classical.choose h

theorem RbrSoundRel.state_spec {p : VerifierProgram α} {h₀ : List Ev} {Lang : Prop}
    {Out : α → Prop} {ε : List Ev → ℝ≥0∞} {T : ℝ≥0∞} (h : RbrSoundRel p h₀ Lang Out ε T)
    {l : List Ev} {q : VerifierProgram α} (hl : p.Reach h₀ l) (hb : l = [] ∨ EndsMove l)
    (ha : p.after l = some q) (hn : ¬ h.state.St l)
    (hlt : ε l < grindDiscount l * flipProbCont h.state.St T h₀ q l) : Lang :=
  Classical.choose_spec h hl hb ha hn hlt

/-- The flip probability, with the continuation error `T`, of the round in progress at `l`. -/
noncomputable def flipVCont (St : List Ev → Prop) (T : ℝ≥0∞) (h₀ : List Ev)
    (p : VerifierProgram α) (l : List Ev) : ℝ≥0∞ :=
  match p.after l with
  | some q => flipProbCont St T h₀ q l
  | none => 1

theorem flipVCont_of_after {St : List Ev → Prop} {T : ℝ≥0∞} {h₀ l : List Ev}
    {p q : VerifierProgram α} (ha : p.after l = some q) :
    flipVCont St T h₀ p l = flipProbCont St T h₀ q l := by
  simp [flipVCont, ha]

theorem flipVCont_le_one (St : List Ev → Prop) (T : ℝ≥0∞) (h₀ : List Ev) (p : VerifierProgram α)
    (l : List Ev) : flipVCont St T h₀ p l ≤ 1 := by
  unfold flipVCont
  split
  · exact flipProbCont_le_one St T h₀ _ _
  · exact le_rfl

open Classical in
/-- **A specification from round-by-round soundness of a reduction** at every start history
satisfying `Good`: from `Good` outside the language, the invalid state is the state `0` and the
potential the flip probability, with the continuation error `T`, of the round in progress; where
the reduction returns in an invalid state, its value fails `Out`. The first round is within `L`,
the others within `εmax`, the continuation error `T`. -/
noncomputable def Spec.ofRbrSoundRel {p : VerifierProgram α} {Good Lang : List Ev → Prop}
    {Out : List Ev → α → Prop} {ε : List Ev → ℝ≥0∞} {εmax L T : ℝ≥0∞}
    (hR : ∀ h₀, Good h₀ → RbrSoundRel p h₀ (Lang h₀) (Out h₀) ε T) (hL : ε [] ≤ L)
    (hε : ∀ l, l ≠ [] → ε l ≤ εmax) :
    Spec p (fun h ↦ Good h ∧ ¬ Lang h)
      (fun a h ↦ ∃ h₀ l, h = h₀ ++ l ∧ Good h₀ ∧ ¬ Out h₀ a) εmax L T where
  Invalid h₀ l := if h : Good h₀ ∧ ¬ Lang h₀ then ¬ (hR h₀ h.1).state.St l else False
  V h₀ l := if h : Good h₀ ∧ ¬ Lang h₀ then flipVCont (hR h₀ h.1).state.St T h₀ p l else 1
  le_one h₀ l := by
    split_ifs
    · exact flipVCont_le_one _ _ _ _ _
    · exact le_rfl
  start_invalid h₀ hp := by
    rw [dite_eq_left hp]
    exact fun h ↦ hp.2 ((hR h₀ hp.1).state.empty.1 h)
  start_V h₀ hp := by
    have h0 : p.after [] = some p := by simp [after]
    rw [dite_eq_left hp, flipVCont_of_after h0]
    have hn : ¬ (hR h₀ hp.1).state.St [] := fun h ↦ hp.2 ((hR h₀ hp.1).state.empty.1 h)
    refine le_trans (not_lt.1 fun h ↦ hp.2 ?_) hL
    refine (hR h₀ hp.1).state_spec .nil (.inl rfl) h0 hn ?_
    rwa [grindDiscount_nil, one_mul]
  read x hl ha hD := by
    split_ifs at hD ⊢ with hp
    exact (hR _ hp.1).state.move (.read x hl ha) (by simp [EndsMove]) hD
  grind hl ha hD := by
    split_ifs at hD ⊢ with hp
    exact (hR _ hp.1).state.move (.grind hl ha) (by simp [EndsMove]) hD
  commit word hl ha hw hD := by
    split_ifs at hD ⊢ with hp
    exact (hR _ hp.1).state.move (.commit word hl ha hw) (by simp [EndsMove]) hD
  sample {h₀ l k} hl ha := by
    split_ifs with hp
    · rw [flipVCont_of_after ha]
      simp only [flipProbCont]
      refine le_of_eq (congrArg _ (Finset.sum_congr rfl fun c _ ↦ ?_))
      exact flipVCont_of_after (by rw [after_snoc _ ha]; simp [VerifierProgram.after])
    · exact avg_le_one _ fun _ ↦ le_rfl
  query {h₀ l i ps k rows} hl ha hans := by
    split_ifs with hp
    · rw [flipVCont_of_after ha, flipVCont_of_after (q := k rows)
        (by rw [after_snoc _ ha]; simp [VerifierProgram.after])]
      simp only [flipProbCont, hans]
      exact le_rfl
    · exact le_rfl
  moveEnd {h₀ l q} hl ha hm hD := by
    split_ifs at hD ⊢ with hp
    · rw [flipVCont_of_after ha]
      have hs := not_not.1 hD
      cases q with
      | read k => simp [flipProbCont, hs]
      | grind b k => simp [flipProbCont, hs]
      | commit ht w r k => simp [flipProbCont, hs]
      | _ => simp [IsMove] at hm
    · exact le_rfl
  retEnd {h₀ l a} hl ha hD := by
    split_ifs at hD ⊢ with hp
    · rw [flipVCont_of_after ha]
      simp [flipProbCont, not_not.1 hD]
    · exact le_rfl
  retInvalid {h₀ l a} hl ha hD := by
    split_ifs at hD ⊢ with hp
    rw [flipVCont_of_after ha]
    simp [flipProbCont, hD]
  post {h₀ l a} hl ha hD := by
    split_ifs at hD with hp
    exact ⟨h₀, l, rfl, hp.1, fun ho ↦ hD ((hR _ hp.1).state.full hl ha ho)⟩
  bound {h₀ l} hl hne hm hD := by
    split_ifs at hD ⊢ with hp
    obtain ⟨q, hq⟩ := hl.after_isSome
    rw [flipVCont_of_after hq]
    have hle : grindDiscount l * flipProbCont (hR h₀ hp.1).state.St T h₀ q l ≤ ε l :=
      not_lt.1 fun h ↦ hp.2 ((hR h₀ hp.1).state_spec hl (.inr hm) hq hD h)
    exact ((mul_le_mul_of_nonneg_right (pow_grindBits_le l) zero_le).trans hle).trans
      (hε l hne)

/-- **A specification from round-by-round soundness** at every start history satisfying `Good`:
`Spec.ofRbrSoundRel` with every output accepted and no continuation error; the program never
accepts in an invalid state. -/
noncomputable def Spec.ofRbrSound {p : VerifierProgram α} {Good Lang : List Ev → Prop}
    {ε : List Ev → ℝ≥0∞} {εmax L : ℝ≥0∞}
    (hR : ∀ h₀, Good h₀ → RbrSound p h₀ (Lang h₀) ε) (hL : ε [] ≤ L)
    (hε : ∀ l, l ≠ [] → ε l ≤ εmax) :
    Spec p (fun h ↦ Good h ∧ ¬ Lang h) (fun _ _ ↦ False) εmax L 0 :=
  (Spec.ofRbrSoundRel (Out := fun _ _ ↦ True) (fun h₀ hg ↦ rbrSoundRel_iff.2 (hR h₀ hg)) hL
    hε).mono (fun _ h ↦ h) (fun _ _ ⟨_, _, _, _, hn⟩ ↦ hn trivial) le_rfl le_rfl le_rfl

end
end Iop
