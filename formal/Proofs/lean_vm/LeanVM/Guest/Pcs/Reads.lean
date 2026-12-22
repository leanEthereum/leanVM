/-
  LeanVM.Guest.Pcs.Reads

  The scalars a leanPCS opening reads: at most `137`, for every size.
-/

module

public import LeanVM.Guest.Child.Reads
public import LeanVM.Guest.Pcs.Typed
public import LeanVM.Protocol.Pcs.Ladder

/-!
# The scalars an opening reads

The reads calculus of `LeanVM.Guest.Child.Reads` (`Reads p n Q`: every run of `p` reads at most `n`
scalars of the proof, a commitment two, and every value it returns satisfies `Q`) on leanPCS's
programs.

* `run_reads`: a run on the bytes records at most its reads; `runTyped_returns`: what a typed run
  returns satisfies the postcondition;
* `reads_foldRounds`: fold rounds read at most three scalars each (the round's two coefficients
  and a nonce) and return one challenge each;
* `reads_whirLevels`, `reads_verifyWhir`: the levels read at most `openReadsOf`;
* **`openReads_le`**: an opening of `2^n` words reads at most `137` scalars, for `16 ≤ n ≤ 32`.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.Child (Reads roundReads reads_sumcheckRoundPoly reads_sumcheck
  reads_sampleQueriesAux)

variable {α : Type}

/-! ## Runs -/

/-- **A run of a program of `n` reads records at most `n` scalars.** -/
theorem run_reads (H : Bytes → Id Digest320) (F : KeccakState → Id KeccakState) :
    ∀ {p : VerifierProgram α} {n : ℕ} {Q : α → Prop}, Reads p n Q →
      ∀ {s : PcsState} {r : α × PcsState},
        runWithHash (m := Id) H F p s = some r →
          r.2.read.scalars.length ≤ s.read.scalars.length + n := by
  intro p
  induction p with
  | ret a =>
    intro n Q _ s r h
    obtain rfl : (a, s) = r := Option.some.inj h
    exact Nat.le_add_right _ _
  | fail => intro n Q _ s r h; cases h
  | read k ih =>
    intro n Q hp s r h
    obtain ⟨x, rest, -, -, h⟩ := (runWithHash_read_eq_some_iff H F k s r).mp h
    have := ih x (hp.2 x) h
    have hn := hp.1
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  | sample k ih =>
    intro n Q hp s r h
    exact ih (Id.run (squeeze F s.sponge)).1 (hp.2 _)
      (s := { s with sponge := (Id.run (squeeze F s.sponge)).2 }) h
  | grind b k ih =>
    intro n Q hp s r h
    obtain ⟨x, rest, -, -, -, h⟩ := (runWithHash_grind_eq_some_iff H F b k s r).mp h
    have := ih hp.2 h
    have hn := hp.1
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  | commit ht w row k ih =>
    intro n Q hp s r h
    obtain ⟨root, low, high, rest, -, -, h⟩ :=
      (runWithHash_commit_eq_some_iff H F ht w row k s r).mp h
    have := ih hp.2 h
    have hn := hp.1
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  | query i ps k ih =>
    intro n Q hp s r h
    obtain ⟨_, _, _, _, ops, rest, -, -, h'⟩ :=
      (runWithHash_query_eq_some_iff H F i ps k s r).mp h
    have := ih _ (hp.2 _) h'
    exact this

/-- **What a typed run returns satisfies the program's postcondition.** -/
theorem runTyped_returns (H : Bytes → Id Digest320) (F : KeccakState → Id KeccakState) :
    ∀ {p : VerifierProgram α} {n : ℕ} {Q : α → Prop}, Reads p n Q →
      ∀ {st : TypedState} {r : α × TypedState},
        runTyped (m := Id) H F p st = some r → Q r.1 := by
  intro p
  induction p with
  | ret a =>
    intro n Q hp st r h
    obtain rfl : (a, st) = r := Option.some.inj h
    exact hp
  | fail => intro n Q _ st r h; cases h
  | read k ih =>
    intro n Q hp st r h
    simp only [runTyped] at h
    split at h
    · exact ih _ (hp.2 _) h
    · cases h
  | sample k ih =>
    intro n Q hp st r h
    exact ih (Id.run (squeeze F st.sponge)).1 (hp.2 _)
      (st := { st with sponge := (Id.run (squeeze F st.sponge)).2 }) h
  | grind b k ih =>
    intro n Q hp st r h
    simp only [runTyped] at h
    split at h
    · change (if _ then _ else _) = _ at h
      split at h
      · exact ih hp.2 h
      · cases h
    · cases h
  | commit ht w row k ih =>
    intro n Q hp st r h
    simp only [runTyped] at h
    split at h
    · split at h
      · exact ih hp.2 h
      · cases h
    · cases h
  | query i ps k ih =>
    intro n Q hp st r h
    obtain ⟨_, _, _, _, _, _, rows, -, -, -, h'⟩ :=
      (runTyped_query_eq_some_iff H F i ps k st r).mp h
    exact ih rows (hp.2 rows) h'

/-! ## The opening's programs -/

/-- Fold rounds read at most three scalars each, the round's two coefficients and the nonce of its
grind, and return one challenge each. -/
theorem reads_foldRounds (bits : ℕ) : ∀ (rounds : ℕ) (claim : E),
    Reads (foldRounds bits rounds claim) (rounds * 3) fun r ↦ r.1.length = rounds
  | 0, _ => rfl
  | rounds + 1, claim => by
    refine Reads.seq (reads_sumcheckRoundPoly 3 claim none) (fun msg _ ↦
      Reads.seq (Reads.grindP bits) (fun _ _ ↦
        Reads.seq Reads.sampleE (fun c _ ↦
          Reads.seq (reads_foldRounds bits rounds _) (fun r hr ↦ ?_) ?_) ?_) ?_) ?_
    · obtain ⟨point, final⟩ := r
      show (c :: point).length = rounds + 1
      simpa using hr
    all_goals omega

/-- The scalars the levels read from a message of `μ` variables, at most: a level's fold rounds;
a level's root before the last, its out-of-domain value and the nonce of its queries; the final
level's polynomial, the nonce of its queries and its tail sumcheck. -/
def openReadsOf : ℕ → List Level → ℕ
  | _, [] => 0
  | μ, [level] =>
    level.whir.fold * 3 + 2 ^ (μ - level.whir.fold) + 1 + (μ - level.whir.fold) * roundReads 3
  | μ, level :: next :: rest =>
    level.whir.fold * 3 + 2 + 1 + 1 + openReadsOf (μ - level.whir.fold) (next :: rest)

/-- **The levels** from a message of `μ` variables read at most `openReadsOf μ levels`. -/
theorem reads_whirLevels (logN laneFolds : ℕ) (evaluateBasis : List E → E) :
    ∀ (levels : List Level) (index : ℕ) (s : WhirState) (μ : ℕ),
      logN - s.alphas.length = μ →
      Reads (whirLevels logN laneFolds evaluateBasis index levels s)
        (openReadsOf μ levels) fun _ ↦ True
  | [], _, _, _, _ => trivial
  | [⟨level, bits⟩], index, s, μ, hμ => by
    have hr3 : roundReads 3 = 2 := rfl
    simp only [openReadsOf]
    generalize hP : 2 ^ (μ - level.fold) = P
    refine Reads.seq (reads_foldRounds bits level.fold s.claim) (fun r hr ↦ ?_) (by omega)
    obtain ⟨alphas, claim⟩ := r
    simp only at hr
    have hm : logN - (s.alphas.length + level.fold) = μ - level.fold := by omega
    refine Reads.seq (Reads.readN _) (fun _ _ ↦
      Reads.seq (Reads.grindP _) (fun _ _ ↦ Reads.seq
        (reads_sampleQueriesAux _ level.queries level.queries) (fun queries _ ↦ ?_)
          ?_) ?_) ?_
    · refine Reads.seq (Reads.queryP index queries) (fun words _ ↦
        Reads.seq (Reads.require (n := 0) _) (fun _ _ ↦
          Reads.seq (reads_sumcheck 3 _ _) (fun r _ ↦ ?_) ?_) (Nat.zero_le _)) ?_
      · obtain ⟨tail, claim⟩ := r
        exact Reads.seq (Reads.require (n := 0) _) (fun _ _ ↦ trivial) (Nat.zero_le _)
      all_goals simp only [List.length_replicate, List.length_append, hr, hm, hP, hr3] at *
      all_goals omega
    all_goals simp only [List.length_append, hr, hm, hP, hr3] at *
    all_goals omega
  | ⟨level, bits⟩ :: ⟨next, nextBits⟩ :: rest, index, s, μ, hμ => by
    simp only [openReadsOf]
    refine Reads.seq (reads_foldRounds bits level.fold s.claim) (fun r hr ↦ ?_) (by omega)
    obtain ⟨alphas, claim⟩ := r
    simp only at hr
    have hm : logN - (s.alphas.length + level.fold) = μ - level.fold := by omega
    refine Reads.seq (Reads.commitP _ _ _) (fun _ _ ↦
      Reads.seq (Reads.sampleN _) (fun _ _ ↦
      Reads.seq Reads.readE (fun _ _ ↦
      Reads.seq (Reads.grindP _) (fun _ _ ↦
      Reads.seq (reads_sampleQueriesAux _ level.queries level.queries) (fun queries _ ↦ ?_)
          ?_) ?_) ?_) ?_) ?_
    · refine Reads.seq Reads.sampleE (fun lam _ ↦
        Reads.seq (Reads.queryP index queries) (fun words _ ↦
          (reads_whirLevels logN laneFolds evaluateBasis (⟨next, nextBits⟩ :: rest) (index + 1) _
            (μ - level.fold) (by rw [glueLevel_alphas, List.length_append, hr]; exact hm)).mono ?_
            fun _ h ↦ h) ?_) ?_
      all_goals simp only [List.length_append, hr, hm] at *
      all_goals omega
    all_goals simp only [List.length_append, hr, hm] at *
    all_goals omega

/-- **The opening's program** on `2^n` words reads at most `openReadsOf n levels`. -/
theorem reads_verifyWhir (levels : List Level) (n : ℕ) (point : List E) (value : E)
    (oodPoint : List E) (oodValue : E) :
    Reads (verifyWhir levels n point value oodPoint oodValue) (openReadsOf n levels)
      fun _ ↦ True :=
  Reads.seq Reads.sampleE (fun _ _ ↦
    (reads_whirLevels n _ _ levels 0 _ n rfl).mono (by omega) fun _ h ↦ h) (Nat.zero_le _)

/-! ## Every size -/

/-- The scalars an opening of `2^n` words reads, at most. -/
def openReads (n : ℕ) : ℕ := openReadsOf n (levelsOf n)

theorem openReadsCheck_all :
    (List.range' 16 17).all (fun n ↦ decide (openReads n ≤ 137)) = true := by decide +kernel

/-- **An opening of `2^n` words reads at most `137` scalars**, for `16 ≤ n ≤ 32`. -/
theorem openReads_le {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) : openReads n ≤ 137 :=
  of_decide_eq_true
    (List.all_eq_true.mp openReadsCheck_all n (List.mem_range'_1.mpr ⟨h16, by omega⟩))

end LeanPcs

end
