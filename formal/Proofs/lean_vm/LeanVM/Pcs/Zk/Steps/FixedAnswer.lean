module

public import LeanVM.Pcs.Zk.Steps.Shift
public import LeanVM.Pcs.Zk.Steps.Follows
public import LeanVM.Pcs.Zk.Steps.Padding
public import LeanVM.Pcs.Zk.Coins
import LeanVM.Protocol.Whir.Complete.Tables
import Mathlib.Algebra.CharP.Two

/-!
# Fixed-answer equivalence of the honest prover on words of one leakage

For words of one leakage, the honest prover's strategies cut at the first bad history follow
every transcript to every result with the same probability, the coins uniform
(`fixedAnswer_equiv_proved`, the hypothesis of `Common.Interactive.adaptive_equiv_untilBad`).

Along a history with no bad prefix, the shift lemma (`shift_proved`) gives coins `η` that hide the
change of the words against the answers of a stream of challenges that extends the history's
(`exists_shift_history`). Adding `η` to the honest prover's coins keeps their law
(`pr_translate`): the samplers are uniform on the coins of the levels' lengths
(`proverCoins_uniformOn`), which the sum with `η` permutes. The lengths that `Coins.lean` names
`Sized` are those that `Iop.lean` names `WellFormed` (`laneSized_iff`, `proveWellFormed_iff`),
and the two sums of coins are the same function.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The two names of the coins' lengths -/

/-- The lengths of a level's coins, as the samplers and as the honest prover's inputs name
them. -/
theorem laneSized_iff {A : Type} (level : Level) (r : Prover.LaneRandomness A) :
    r.Sized level ↔ r.WellFormed level :=
  ⟨fun h ↦ ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩, fun h ↦ ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩⟩

/-- The lengths of a code switch's coins, as the samplers and as the honest prover's inputs name
them. -/
theorem switchSized_iff (level next : Level) (isLast : Prop) [Decidable isLast] (last : Bool)
    (h : isLast ↔ last = true) (r : Prover.SwitchRandomness) :
    r.Sized level next isLast ↔ r.WellFormed level next last := by
  unfold Prover.SwitchRandomness.Sized Prover.SwitchRandomness.WellFormed
  rw [laneSized_iff]
  by_cases hl : isLast
  · simp [hl, h.mp hl]
  · have hlast : ¬last = true := fun e ↦ hl (h.mpr e)
    simp [hl, hlast]

private theorem forall₂_sized_iff : ∀ (levels : List Level) (rs : List Prover.SwitchRandomness)
    (k total : ℕ), total = k + levels.length →
    (List.Forall₂ (fun r (x : (Level × Level) × ℕ) ↦ r.Sized x.1.1 x.1.2 (x.2 + 2 = total)) rs
        ((levels.zip levels.tail).zipIdx k) ↔ CoinsWellFormed levels rs)
  | [], rs, k, total, _ => by cases rs <;> simp [CoinsWellFormed]
  | [level], rs, k, total, _ => by cases rs <;> simp [CoinsWellFormed]
  | level :: next :: rest, [], k, total, _ => by simp [CoinsWellFormed]
  | level :: next :: rest, r :: rs, k, total, h => by
    have ih := forall₂_sized_iff (next :: rest) rs (k + 1) total (by
      simp only [List.length_cons] at h ⊢
      omega)
    have hlast : k + 2 = total ↔ rest.isEmpty = true := by
      rw [List.isEmpty_iff, ← List.length_eq_zero_iff]
      simp only [List.length_cons] at h
      omega
    simp only [List.tail_cons, List.zip_cons_cons, List.zipIdx_cons, List.forall₂_cons,
      CoinsWellFormed]
    exact and_congr (switchSized_iff level next _ _ hlast r) ih

/-- **The coins of `prove` have the samplers' lengths exactly when they have the levels'**
(`CoinsWellFormed`). -/
theorem proveWellFormed_iff {shape : Shape} {levels : List Level}
    (hlevels : ladder shape.n shape.logInvRate = some levels)
    (rs : List Prover.SwitchRandomness) : ProveWellFormed shape rs ↔ CoinsWellFormed levels rs := by
  unfold ProveWellFormed
  rw [hlevels]
  exact forall₂_sized_iff levels rs 0 levels.length (Nat.zero_add _).symm

/-- **The coins of `commit` have the samplers' lengths exactly when they have those of level
`0`.** -/
theorem commitWellFormed_iff {shape : Shape} {first : Level} {rest : List Level}
    (hlevels : ladder shape.n shape.logInvRate = some (first :: rest))
    (r : Prover.LaneRandomness K) : CommitWellFormed shape r ↔ r.WellFormed first := by
  unfold CommitWellFormed
  rw [hlevels]
  exact laneSized_iff first r

/-! ## The law of the prover's coins -/

/-- **The prover's coins are uniform** on the coins of the samplers' lengths. -/
theorem proverCoins_uniformOn (shape : Shape) :
    (proverCoins shape).UniformOn
      ({r | CommitWellFormed shape r} ×ˢ {rs | ProveWellFormed shape rs}) :=
  Rpm.uniformOn_prod (sampleCommitRandomness_uniformOn shape)
    (sampleProveRandomness_uniformOn shape)

/-- Two events that agree on the support of a uniform computation have the same probability. -/
theorem Pr_congr_of_uniformOn {α : Type} {c : Rpm.Coins α} {S : Set α} (hc : c.UniformOn S)
    {p q : α → Prop} (h : ∀ a ∈ S, p a ↔ q a) : Rpm.Pr c p = Rpm.Pr c q := by
  classical
  have hout : ∀ a ∉ hc.1.toFinset, Rpm.Pr c (· = a) = 0 := fun a ha ↦ by
    have : a ∉ S := by simpa using ha
    simp [hc.2.2 a, this]
  rw [Rpm.Pr_eq_sum c hc.1.toFinset hout, Rpm.Pr_eq_sum c hc.1.toFinset hout]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have haS : a ∈ S := by simpa using ha
  by_cases hp : p a
  · simp [hp, (h a haS).mp hp]
  · simp [hp, mt (h a haS).mpr hp]

/-- **Adding coins of the samplers' lengths keeps the law of the prover's coins**: an event of
the coins and an event of the coins shifted by `η` that agree on the coins of the samplers'
lengths have the same probability. -/
theorem pr_translate {shape : Shape}
    (η : Prover.LaneRandomness K × List Prover.SwitchRandomness)
    (hη₁ : CommitWellFormed shape η.1) (hη₂ : ProveWellFormed shape η.2)
    (p q : Prover.LaneRandomness K × List Prover.SwitchRandomness → Prop)
    (h : ∀ ρ, CommitWellFormed shape ρ.1 → ProveWellFormed shape ρ.2 →
      (p ρ ↔ q (ρ.1.add η.1, Prover.SwitchRandomness.addList ρ.2 η.2))) :
    Rpm.Pr (proverCoins shape) p = Rpm.Pr (proverCoins shape) q := by
  have hu := proverCoins_uniformOn shape
  have hmap := Rpm.uniformOn_map_self hu
    (f := fun ρ ↦ (ρ.1.add η.1, Prover.SwitchRandomness.addList ρ.2 η.2))
    (fun ρ hρ ↦ ⟨CommitWellFormed.add hρ.1 hη₁, ProveWellFormed.add hρ.2 hη₂⟩)
    (fun ρ hρ ρ' hρ' e ↦ Prod.ext
      (CommitWellFormed.add_right_cancel hρ.1 hρ'.1 hη₁ (congrArg Prod.fst e))
      (ProveWellFormed.add_right_cancel hρ.2 hρ'.2 hη₂ (congrArg Prod.snd e)))
  rw [Pr_congr_of_uniformOn hu fun ρ hρ ↦ h ρ hρ.1 hρ.2,
    ← Rpm.Pr_map (fun ρ ↦ (ρ.1.add η.1, Prover.SwitchRandomness.addList ρ.2 η.2))
      (proverCoins shape) q]
  exact Rpm.Coins.SameLaw.of_uniformOn hmap hu q

/-! ## Words of one leakage -/

private theorem ofK_add (a b : K) : ofK (a + b) = ofK a + ofK b := map_add ofKHom a b

/-- The multilinear extension of a sum of words. -/
theorem multilinearEval_add {n : ℕ} (w w' : Vector K (2 ^ n)) (z : List E) (hz : z.length = n) :
    multilinearEval ((w + w').toList.map ofK) z =
      multilinearEval (w.toList.map ofK) z + multilinearEval (w'.toList.map ofK) z := by
  have key : ∀ (v : Vector K (2 ^ n)) (i : ℕ) (hi : i < 2 ^ n),
      (v.toList.map ofK).getD i 0 = ofK v[i] := fun v i hi ↦ by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
    simp
  rw [Complete.multilinearEval_eq_sum n _ z (by simp) hz,
    Complete.multilinearEval_eq_sum n _ z (by simp) hz,
    Complete.multilinearEval_eq_sum n _ z (by simp) hz, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  rw [key _ i hi', key _ i hi', key _ i hi', Vector.getElem_add, ofK_add, add_mul]

/-- **Words of one leakage differ by words that vanish at the three claimed points.** -/
theorem multilinearEval_add_eq_zero {shape : Shape} (commitment : Commitment)
    (claim : PcsClaim shape.n) (oodPoints : List E × List E)
    (hood : oodPoints.1.length = shape.n ∧ oodPoints.2.length = shape.n)
    (words words' : Vector K (2 ^ shape.n))
    (hleak : leakage shape claim.point oodPoints words =
      leakage shape claim.point oodPoints words') :
    ∀ c ∈ inputClaims commitment claim oodPoints,
      multilinearEval ((words + words').toList.map ofK) c.1 = 0 := by
  simp only [leakage, Prod.mk.injEq] at hleak
  obtain ⟨h₁, h₂, h₃⟩ := hleak
  intro c hc
  have hc' : c ∈ [(claim.point.toList, claim.value), (oodPoints.1, commitment.oodValues.1),
      (oodPoints.2, commitment.oodValues.2)] := hc
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc'
  rcases hc' with rfl | rfl | rfl
  · rw [multilinearEval_add _ _ _ (by simp), h₁]
    exact CharTwo.add_self_eq_zero _
  · rw [multilinearEval_add _ _ _ hood.1, h₂]
    exact CharTwo.add_self_eq_zero _
  · rw [multilinearEval_add _ _ _ hood.2, h₃]
    exact CharTwo.add_self_eq_zero _

/-! ## The shift along a history -/

/-- **The shift along a history with no bad prefix.** At a valid shape, for words of one leakage
and a history with no bad prefix, some coins `η` of the samplers' lengths are such that the
honest prover on the first words and coins `ρ` and the honest prover on the second words and the
coins `ρ + η` follow the history to the same results and reach the same moves after it. -/
theorem exists_shift_history {shape : Shape} (hvalid : shape.Valid) {first : Level}
    {rest : List Level} (hlevels : ladder shape.n shape.logInvRate = some (first :: rest))
    (commitment : Commitment) (claim : PcsClaim shape.n) (oodPoints : List E × List E)
    (hood : oodPoints.1.length = shape.n ∧ oodPoints.2.length = shape.n)
    (words words' : Vector K (2 ^ shape.n))
    (hleak : leakage shape claim.point oodPoints words =
      leakage shape claim.point oodPoints words')
    (history : History) (hgood : ¬Rpm.Free.EverBad (BadHistory (first :: rest)) history) :
    ∃ η : Prover.LaneRandomness K × List Prover.SwitchRandomness,
      CommitWellFormed shape η.1 ∧ ProveWellFormed shape η.2 ∧
      ∀ ρ : Prover.LaneRandomness K × List Prover.SwitchRandomness,
        CommitWellFormed shape ρ.1 → ProveWellFormed shape ρ.2 →
        (∀ result,
          (iopStrategy shape (first :: rest) first commitment claim oodPoints words ρ).Follows
              history result ↔
            (iopStrategy shape (first :: rest) first commitment claim oodPoints words'
              (ρ.1.add η.1, Prover.SwitchRandomness.addList ρ.2 η.2)).Follows history result) ∧
        ∀ move,
          (iopStrategy shape (first :: rest) first commitment claim oodPoints words ρ).Reaches
              history move ↔
            (iopStrategy shape (first :: rest) first commitment claim oodPoints words'
              (ρ.1.add η.1, Prover.SwitchRandomness.addList ρ.2 η.2)).Reaches history move := by
  have hzero : zeroBeta (first :: rest) (challengesOf history) = false :=
    Bool.eq_false_iff.mpr fun hb ↦ hgood ⟨history, List.prefix_refl _, Or.inl hb⟩
  obtain ⟨ext, hbeta⟩ := exists_nonzeroBetas_ext hvalid hlevels _ hzero
  have hpoints : ∀ c ∈ inputClaims commitment claim oodPoints, c.1.length = shape.n := by
    intro c hc
    have hc' : c ∈ [(claim.point.toList, claim.value), (oodPoints.1, commitment.oodValues.1),
        (oodPoints.2, commitment.oodValues.2)] := hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc'
    rcases hc' with rfl | rfl | rfl
    · simp
    · exact hood.1
    · exact hood.2
  obtain ⟨rη, cη, hwf, hsilent⟩ := shift_proved hvalid hlevels
    (inputClaims commitment claim oodPoints) rfl hpoints (challengesOf history ++ ext) hbeta
    (words + words')
    (multilinearEval_add_eq_zero commitment claim oodPoints hood words words' hleak)
  refine ⟨(rη, cη), (commitWellFormed_iff hlevels rη).mpr hwf.1,
    (proveWellFormed_iff hlevels cη).mpr hwf.2, fun ρ hρ₁ hρ₂ ↦ ?_⟩
  have ha : (⟨words, ρ.1, ρ.2⟩ : ProverInput shape.n).WellFormed (first :: rest) :=
    ⟨(commitWellFormed_iff hlevels ρ.1).mp hρ₁, (proveWellFormed_iff hlevels ρ.2).mp hρ₂⟩
  have hsum : (⟨words, ρ.1, ρ.2⟩ : ProverInput shape.n) + ⟨words + words', rη, cη⟩ =
      ⟨words', ρ.1.add rη, Prover.SwitchRandomness.addList ρ.2 cη⟩ := by
    show ProverInput.mk _ _ _ = _
    congr 1
    refine Vector.ext fun i hi ↦ ?_
    show (words + (words + words'))[i] = words'[i]
    rw [Vector.getElem_add, Vector.getElem_add, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have hmessages := iopMessages_add_of_iopTranscript_eq_zero (first :: rest)
    (inputClaims commitment claim oodPoints) (whirAnswers (first :: rest)
      (challengesOf history ++ ext)) ha hwf hsilent
  have h := follows_congr hvalid hlevels (inputClaims commitment claim oodPoints) ha
    (ha.add hwf) history hgood ext hmessages.symm
  rw [hsum] at h
  exact h

/-! ## Fixed-answer equivalence -/

/-- **Fixed-answer equivalence** (`fixedAnswer_equiv` of `Hybrids.lean`, the hypothesis of
`Common.Interactive.adaptive_equiv_untilBad`). At a valid shape, for words of one leakage at the
claim's point and at out-of-domain points of `n` coordinates, the prover's strategies cut at the
first bad history follow every transcript to every result with the same probability, the coins
uniform. -/
theorem fixedAnswer_equiv_proved {shape : Shape} (hvalid : shape.Valid) {first : Level}
    {rest : List Level} (hlevels : ladder shape.n shape.logInvRate = some (first :: rest))
    (commitment : Commitment) (claim : PcsClaim shape.n) (oodPoints : List E × List E)
    (hood : oodPoints.1.length = shape.n ∧ oodPoints.2.length = shape.n)
    (words words' : Vector K (2 ^ shape.n))
    (hleak : leakage shape claim.point oodPoints words =
      leakage shape claim.point oodPoints words') :
    Common.Interactive.FixedAnswerEquiv (proverCoins shape).toProbComp
      (fun coins ↦ (iopStrategy shape (first :: rest) first commitment claim oodPoints words
        coins).trim (BadHistory (first :: rest)))
      (proverCoins shape).toProbComp
      (fun coins ↦ (iopStrategy shape (first :: rest) first commitment claim oodPoints words'
        coins).trim (BadHistory (first :: rest))) := by
  refine Common.Interactive.fixedAnswerEquiv_trim (BadHistory (first :: rest))
    (fun history result hgood ↦ ?_) (fun history move hgood ↦ ?_)
  · obtain ⟨η, hη₁, hη₂, h⟩ := exists_shift_history hvalid hlevels commitment claim oodPoints
      hood words words' hleak history hgood
    rw [Rpm.prEvent_toProbComp, Rpm.prEvent_toProbComp,
      pr_translate η hη₁ hη₂ _
        (fun ρ ↦ (iopStrategy shape (first :: rest) first commitment claim oodPoints words'
          ρ).Follows history result) fun ρ hρ₁ hρ₂ ↦ (h ρ hρ₁ hρ₂).1 result]
  · obtain ⟨η, hη₁, hη₂, h⟩ := exists_shift_history hvalid hlevels commitment claim oodPoints
      hood words words' hleak history hgood
    rw [Rpm.prEvent_toProbComp, Rpm.prEvent_toProbComp,
      pr_translate η hη₁ hη₂ _
        (fun ρ ↦ (iopStrategy shape (first :: rest) first commitment claim oodPoints words'
          ρ).Reaches history move) fun ρ hρ₁ hρ₂ ↦ (h ρ hρ₁ hρ₂).2 move]

end LeanPcs.Zk

end
