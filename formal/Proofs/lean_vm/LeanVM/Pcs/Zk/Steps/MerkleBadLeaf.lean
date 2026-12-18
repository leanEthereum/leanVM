module

public import LeanVM.Pcs.Zk.Steps.MerkleBadAlikeProve
public import LeanVM.Pcs.Zk.Steps.MerkleBadSeeds
public import LeanVM.Pcs.Zk.Steps.FixedAnswer
public import LeanVM.Pcs.Zk.Seeds

/-!
# An unopened leaf is unpredictable

The coset lemma of leanPCS's Merkle hiding (ZOOK Lemma B.1), on the honest prover's coins.

Fix the words and a history of the prover's moves. The matrices the honest prover commits against
the history's answers are `wordsAlong`. Take matrix `i`, a leaf `x` of its domain that the history
does not open, and a few more leaves `avoid`, the opened leaves and these being at most the
`ω_i` queries of level `i`. Then, given any event `R` of the coins that the messages against the
history's answers fix (reaching a move after the history, following it), row `x` of matrix `i`
equals a target with probability at most `2^-832` (`leafBound`), for every target read off the
matrices that does not read matrix `i` outside `avoid` (`row_unpredictable`): a constant, a row of
another matrix, another row of the same matrix.

The seeds of level `i` move along the directions `y_u z`, with `z` zero at the opened leaves and
at `avoid` and one at `x`, and `Σ_u eq(α, u) y_u = 0` for the fold challenges `α` of level `i`
in the history (zero where the history has none). Such a change of the seeds changes no message
against the history's answers (`seedInput_silent`): the seeds enter the messages through the
opened rows and the folded seeds alone. It keeps the law of the coins (`pr_translate`), and
moves row `x` by `y`, so the events of distinct `y` are disjoint: at least `2^832` of them.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.Whir (novel novelE)
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-- The positions at which the openings of a history open matrix `i`. -/
def openedOf (history : History) (i : Nat) : List Nat :=
  (openingsOf history).flatMap fun opening ↦ if opening.1 = i then opening.2 else []

/-- The honest prover's input on words and coins. -/
def coinsInput {shape : Shape} (words : Vector K (2 ^ shape.n))
    (coins : LaneRandomness K × List SwitchRandomness) : ProverInput shape.n :=
  ⟨words, coins.1, coins.2⟩

/-- **The matrices the honest prover commits against the answers of a history**, the oracle of
level `0` first. A matrix committed after the history's last answer is the one committed against
zero challenges. -/
def wordsAlong {n : Nat} (levels : List Level) (claims : List (List E × E)) (history : History)
    (input : ProverInput n) : List Word :=
  (iopRun levels claims (answersOf history) input).words

/-- **The bound on an unopened leaf**: `2^-832`, as level `0` has at least `16` lanes of `K` and
the folded seeds are in `E`. -/
noncomputable def leafBound : ℝ≥0∞ := ENNReal.ofReal (1 / 2 ^ 832)

/-! ## Sums of rows -/

/-- The second summand of a list is fixed by the sum and the first. -/
theorem listSum_right_unique : ∀ {t a b b' : List K}, ListSum t a b → ListSum t a b' → b = b'
  | _, _, _, _, .nil, .nil => rfl
  | _, _, _, _, .cons h hs, .cons h' hs' => by
    rw [listSum_right_unique hs hs', add_left_cancel (h.symm.trans h')]

/-- A sum with a list of zeros is the first summand. -/
theorem listSum_eq_left_of_zero : ∀ {l a b : List K}, ListSum l a b → (∀ k ∈ b, k = 0) → l = a
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons h hs, hb => by
    rw [h, hb _ List.mem_cons_self, add_zero,
      listSum_eq_left_of_zero hs fun k hk ↦ hb k (List.mem_cons_of_mem _ hk)]

/-! ## Disjoint events of uniform coins -/

/-- **Events that are disjoint on the support of uniform coins, each within `R`**, have
probabilities that sum to at most that of `R`. -/
theorem sum_Pr_le_of_disjoint {α N : Type} [Fintype N] {c : Rpm.Coins α} {S : Set α}
    (hc : c.UniformOn S) (Ev : N → α → Prop) (R : α → Prop)
    (hsub : ∀ y a, a ∈ S → Ev y a → R a)
    (hdisj : ∀ y y' a, a ∈ S → Ev y a → Ev y' a → y = y') :
    ∑ y, Rpm.Pr c (Ev y) ≤ Rpm.Pr c R := by
  classical
  have hout : ∀ a ∉ hc.1.toFinset, Rpm.Pr c (· = a) = 0 := fun a ha ↦ by
    have : a ∉ S := by simpa using ha
    rw [hc.2.2 a, ite_eq_right this]
  rw [Rpm.Pr_eq_sum c hc.1.toFinset hout R,
    Finset.sum_congr rfl fun y _ ↦ Rpm.Pr_eq_sum c hc.1.toFinset hout (Ev y), Finset.sum_comm]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  have haS : a ∈ S := by simpa using ha
  have hnn := Rpm.Pr_nonneg c (· = a)
  by_cases hex : ∃ y, Ev y a
  · obtain ⟨y0, hy0⟩ := hex
    rw [ite_eq_left (hsub y0 a haS hy0), Finset.sum_eq_single y0
      (fun y _ hne ↦ ite_eq_right fun h ↦ hne (hdisj y y0 a haS h hy0))
      (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left hy0]
  · rw [Finset.sum_eq_zero fun y _ ↦ ite_eq_right fun h ↦ hex ⟨y, h⟩]
    split_ifs
    · exact hnn
    · exact le_rfl

/-! ## A family of silent changes of the coins -/

/-- The honest prover's input on zero words and coins. -/
def zeroWordsInput {shape : Shape} (e : LaneRandomness K × List SwitchRandomness) :
    ProverInput shape.n :=
  ⟨Vector.replicate _ 0, e.1, e.2⟩

/-- Adding coins on zero words adds the coins. -/
theorem coinsInput_add {shape : Shape} (words : Vector K (2 ^ shape.n))
    (c e : LaneRandomness K × List SwitchRandomness) :
    coinsInput words c + zeroWordsInput e =
      coinsInput words (c.1.add e.1, Prover.SwitchRandomness.addList c.2 e.2) := by
  show ProverInput.mk _ _ _ = _
  congr 1
  refine Vector.ext fun i hi ↦ ?_
  show (words + Vector.replicate _ 0)[i] = words[i]
  rw [Vector.getElem_add, Vector.getElem_replicate, add_zero]

/-- **A row moved by a family of silent changes of the coins is unpredictable.** Let `e y`, for
`y` in a finite type, be coins of the levels' lengths that on zero words send zeros against the
history's answers, commit zero matrices but matrix `i`, whose rows at `avoid` are zero, and commit
distinct rows `x` of matrix `i` for distinct `y`. Then, for a target that does not read matrix `i`
outside `avoid` and an event `R` that the messages fix, `R` holds and row `x` of matrix `i` is the
target with probability at most `1 / B` times that of `R`, for `B` changes or more. -/
theorem row_unpredictable_of_family {shape : Shape} {first : Level} {rest : List Level}
    (hlevels : ladder shape.n shape.logInvRate = some (first :: rest))
    (claims : List (List E × E)) (words : Vector K (2 ^ shape.n)) (history : History) (i x : Nat)
    (avoid : List Nat) (target : List Word → List K)
    (htarget : ∀ W W' : List Word, W.length = W'.length →
      (∀ j, j ≠ i → W.getD j (fun _ ↦ []) = W'.getD j fun _ ↦ []) →
      (∀ a ∈ avoid, (W.getD i fun _ ↦ []) a = (W'.getD i fun _ ↦ []) a) → target W = target W')
    (R : LaneRandomness K × List SwitchRandomness → Prop)
    (hR : ∀ c c' : LaneRandomness K × List SwitchRandomness,
      (coinsInput words c).WellFormed (first :: rest) →
      (coinsInput words c').WellFormed (first :: rest) →
      iopMessages (first :: rest) claims (answersOf history) (coinsInput words c) =
        iopMessages (first :: rest) claims (answersOf history) (coinsInput words c') →
      (R c ↔ R c'))
    {N : Type} [Fintype N] (e : N → LaneRandomness K × List SwitchRandomness)
    (hwf : ∀ y, (zeroWordsInput (e y) : ProverInput shape.n).WellFormed (first :: rest))
    (hsilent : ∀ y, iopTranscript (first :: rest) claims (answersOf history)
      (zeroWordsInput (e y) : ProverInput shape.n) = 0)
    (hother : ∀ y j, j ≠ i → ∀ x', ∀ k ∈ ((wordsAlong (first :: rest) claims history
      (zeroWordsInput (e y) : ProverInput shape.n)).getD j fun _ ↦ []) x', k = 0)
    (havoid : ∀ y, ∀ a ∈ avoid, ∀ k ∈ ((wordsAlong (first :: rest) claims history
      (zeroWordsInput (e y) : ProverInput shape.n)).getD i fun _ ↦ []) a, k = 0)
    (hinj : ∀ y y', (∀ k, (((wordsAlong (first :: rest) claims history
        (zeroWordsInput (e y) : ProverInput shape.n)).getD i fun _ ↦ []) x).getD k 0 =
      (((wordsAlong (first :: rest) claims history
        (zeroWordsInput (e y') : ProverInput shape.n)).getD i fun _ ↦ []) x).getD k 0) → y = y')
    (B : ℕ) (hB : 0 < B) (hcard : B ≤ Fintype.card N) :
    Pr{let c ← (proverCoins shape).toProbComp}[R c ∧
        ((wordsAlong (first :: rest) claims history (coinsInput words c)).getD i fun _ ↦ []) x =
          target (wordsAlong (first :: rest) claims history (coinsInput words c))] ≤
      ENNReal.ofReal (1 / (B : ℝ)) * Pr{let c ← (proverCoins shape).toProbComp}[R c] := by
  classical
  have hu := proverCoins_uniformOn shape
  obtain ⟨H, hH⟩ : ∃ H : LaneRandomness K × List SwitchRandomness → Prop, H = fun c ↦
      ((wordsAlong (first :: rest) claims history (coinsInput words c)).getD i fun _ ↦ []) x =
        target (wordsAlong (first :: rest) claims history (coinsInput words c)) := ⟨_, rfl⟩
  have he1 : ∀ y, CommitWellFormed shape (e y).1 := fun y ↦
    (commitWellFormed_iff hlevels _).mpr (hwf y).1
  have he2 : ∀ y, ProveWellFormed shape (e y).2 := fun y ↦
    (proveWellFormed_iff hlevels _).mpr (hwf y).2
  have key : ∀ y c, CommitWellFormed shape c.1 → ProveWellFormed shape c.2 →
      (R (c.1.add (e y).1, Prover.SwitchRandomness.addList c.2 (e y).2) ↔ R c) ∧
      (H (c.1.add (e y).1, Prover.SwitchRandomness.addList c.2 (e y).2) →
        ListSum (target (wordsAlong (first :: rest) claims history (coinsInput words c)))
          (((wordsAlong (first :: rest) claims history (coinsInput words c)).getD i
            fun _ ↦ []) x)
          (((wordsAlong (first :: rest) claims history
            (zeroWordsInput (e y) : ProverInput shape.n)).getD i fun _ ↦ []) x)) := by
    intro y c h1 h2
    have hA : (coinsInput words c).WellFormed (first :: rest) :=
      ⟨(commitWellFormed_iff hlevels c.1).mp h1, (proveWellFormed_iff hlevels c.2).mp h2⟩
    have hsum := coinsInput_add words c (e y)
    have hmsg := iopMessages_add_of_iopTranscript_eq_zero (first :: rest) claims
      (answersOf history) hA (hwf y) (hsilent y)
    have hW0 := (iopRun_sum (first :: rest) claims (answersOf history) hA (hwf y)).words
    rw [hsum] at hmsg hW0
    have hW : Forall₃ WordSum
        (wordsAlong (first :: rest) claims history (coinsInput words
          (c.1.add (e y).1, Prover.SwitchRandomness.addList c.2 (e y).2)))
        (wordsAlong (first :: rest) claims history (coinsInput words c))
        (wordsAlong (first :: rest) claims history
          (zeroWordsInput (e y) : ProverInput shape.n)) := hW0
    have hget : ∀ j, WordSum
        ((wordsAlong (first :: rest) claims history (coinsInput words
          (c.1.add (e y).1, Prover.SwitchRandomness.addList c.2 (e y).2))).getD j fun _ ↦ [])
        ((wordsAlong (first :: rest) claims history (coinsInput words c)).getD j fun _ ↦ [])
        ((wordsAlong (first :: rest) claims history
          (zeroWordsInput (e y) : ProverInput shape.n)).getD j fun _ ↦ []) :=
      fun j ↦ Forall₃.getD hW j fun _ ↦ .nil
    have ht := htarget _ _ (Forall₃.length_left hW)
      (fun j hj ↦ funext fun x' ↦ listSum_eq_left_of_zero (hget j x') (hother y j hj x'))
      (fun a ha ↦ listSum_eq_left_of_zero (hget i a) (havoid y a ha))
    refine ⟨hR _ _ (hsum ▸ hA.add (hwf y)) hA hmsg, fun h ↦ ?_⟩
    rw [hH] at h
    rw [← ht, ← h]
    exact hget i x
  have h1 : ∀ y, Rpm.Pr (proverCoins shape) (fun c ↦ R c ∧
        H (c.1.add (e y).1, Prover.SwitchRandomness.addList c.2 (e y).2)) =
      Rpm.Pr (proverCoins shape) fun c ↦ R c ∧ H c := fun y ↦
    pr_translate (e y) (he1 y) (he2 y) _ (fun c ↦ R c ∧ H c) fun ρ hρ₁ hρ₂ ↦
      and_congr_left fun _ ↦ (key y ρ hρ₁ hρ₂).1.symm
  have h2 := sum_Pr_le_of_disjoint hu (fun y c ↦ R c ∧
      H (c.1.add (e y).1, Prover.SwitchRandomness.addList c.2 (e y).2)) R
    (fun y a _ h ↦ h.1)
    (fun y y' a ha hy hy' ↦ hinj y y' fun k ↦ by
      rw [listSum_right_unique ((key y a ha.1 ha.2).2 hy.2) ((key y' a ha.1 ha.2).2 hy'.2)])
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  have hp := Rpm.Pr_nonneg (proverCoins shape) fun c ↦ R c ∧ H c
  have h3 : (B : ℚ) * Rpm.Pr (proverCoins shape) (fun c ↦ R c ∧ H c) ≤
      Rpm.Pr (proverCoins shape) R :=
    le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hp) h2
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have h4 : ((Rpm.Pr (proverCoins shape) (fun c ↦ R c ∧ H c) : ℚ) : ℝ) ≤
      1 / (B : ℝ) * ((Rpm.Pr (proverCoins shape) R : ℚ) : ℝ) := by
    have h3' : (B : ℝ) * ((Rpm.Pr (proverCoins shape) (fun c ↦ R c ∧ H c) : ℚ) : ℝ) ≤
        ((Rpm.Pr (proverCoins shape) R : ℚ) : ℝ) := by exact_mod_cast h3
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hB']
    linarith
  have hgoal : Pr{let c ← (proverCoins shape).toProbComp}[R c ∧ H c] ≤
      ENNReal.ofReal (1 / (B : ℝ)) * Pr{let c ← (proverCoins shape).toProbComp}[R c] := by
    rw [Rpm.prEvent_toProbComp, Rpm.prEvent_toProbComp,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal h4
  rw [hH] at hgoal
  exact hgoal

/-! ## The family of the seeds of a level -/

/-- Each level of a chain is `LevelOK`. -/
theorem levelOK_of_chained : ∀ (levels : List Level), Chained levels → ∀ level ∈ levels,
    LevelOK level
  | [], _, _, h => absurd h (by simp)
  | [_], hc, _, h => by
    obtain rfl := List.mem_singleton.mp h
    exact hc
  | _ :: next :: rest, hc, level, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact hc.1
    · exact levelOK_of_chained (next :: rest) hc.2.2.2.2 level h

/-- **A row moved by the seeds `y_u z` of its level is unpredictable.** Take values `yv y` in `E`,
for `y` in a finite type, whose fold at the fold challenges of level `i` in the history is zero,
and a seed `z` that is zero at the leaves the history opens in matrix `i` and at `avoid`, and one
at `x`. Let `d0 y` be the seeds of level `0` in `K`: `yv y u` times `z` on lane `u` if `i = 0`,
zero otherwise. If distinct `y` have distinct values, then `R` holds and row `x` of matrix `i` is
the target with probability at most `1 / B` times that of `R`, for `B` values of `y` or more. -/
theorem row_unpredictable_of_seeds {shape : Shape} (hvalid : shape.Valid) {first : Level}
    {rest : List Level} (hlevels : ladder shape.n shape.logInvRate = some (first :: rest))
    (claims : List (List E × E)) (words : Vector K (2 ^ shape.n)) (history : History) (i : Nat)
    (level : Level) (hi : (first :: rest)[i]? = some level) (x : Nat)
    (hx : x < 2 ^ level.logDomain) (avoid : List Nat)
    (hdom : ∀ a ∈ openedOf history i ++ avoid, a < 2 ^ level.logDomain)
    (target : List Word → List K)
    (htarget : ∀ W W' : List Word, W.length = W'.length →
      (∀ j, j ≠ i → W.getD j (fun _ ↦ []) = W'.getD j fun _ ↦ []) →
      (∀ a ∈ avoid, (W.getD i fun _ ↦ []) a = (W'.getD i fun _ ↦ []) a) → target W = target W')
    (R : LaneRandomness K × List SwitchRandomness → Prop)
    (hR : ∀ c c' : LaneRandomness K × List SwitchRandomness,
      (coinsInput words c).WellFormed (first :: rest) →
      (coinsInput words c').WellFormed (first :: rest) →
      iopMessages (first :: rest) claims (answersOf history) (coinsInput words c) =
        iopMessages (first :: rest) claims (answersOf history) (coinsInput words c') →
      (R c ↔ R c'))
    {N : Type} [Fintype N] (yv : N → ℕ → E) (z : Fin level.seedLen → E)
    (d0 : N → List (List K))
    (hd0 : ∀ y, (d0 y).map (·.map ofK) =
      if i = 0 then dirSeeds level (yv y) z else zeroSeeds first)
    (hd0len : ∀ y, (d0 y).length = 2 ^ first.fold ∧
      ∀ seed ∈ d0 y, seed.length = first.seedLen)
    (hfold : ∀ y, ∑ u ∈ Finset.range (2 ^ level.fold),
      foldCoeff (seedAlphas (first :: rest) i (challengesOf history)) u * yv y u = 0)
    (hz : ∀ a ∈ openedOf history i ++ avoid, seedEval novelE z (ofK (K.ofBits a)) = 0)
    (hzx : seedEval novelE z (ofK (K.ofBits x)) = 1)
    (hinj : ∀ y y', (∀ u < 2 ^ level.fold,
      (yv y u).c0 = (yv y' u).c0 ∧ (i ≠ 0 → yv y u = yv y' u)) → y = y')
    (B : ℕ) (hB : 0 < B) (hcard : B ≤ Fintype.card N) :
    Pr{let c ← (proverCoins shape).toProbComp}[R c ∧
        ((wordsAlong (first :: rest) claims history (coinsInput words c)).getD i fun _ ↦ []) x =
          target (wordsAlong (first :: rest) claims history (coinsInput words c))] ≤
      ENNReal.ofReal (1 / (B : ℝ)) * Pr{let c ← (proverCoins shape).toProbComp}[R c] := by
  obtain ⟨levels', hl', hf⟩ := ladder_facts hvalid
  obtain rfl := Option.some.inj (hlevels.symm.trans hl')
  have hchain := hf.chained
  have hok := levelOK_of_chained _ hchain level (List.mem_of_getElem? hi)
  have hLz : ∀ y, ∀ a ∈ openedOf history i ++ avoid,
      ∀ lane ∈ seedLanes level (dirSeeds level (yv y) z),
        (Prover.encode level lane).getD a 0 = 0 := by
    intro y a ha lane hlane
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hlane
    have hu' : u < 2 ^ level.fold := by rwa [seedLanes, Mask.length_levelLanes] at hu
    rw [← List.getD_eq_getElem _ [] hu,
      encode_seedLanes_dirSeeds level hok.logLaneLen_le _ z hu' (hdom a ha), hz a ha, mul_zero]
  have hval : ∀ y u, u < 2 ^ level.fold →
      (Prover.encode level ((seedLanes level (dirSeeds level (yv y) z)).getD u [])).getD x 0 =
        yv y u := fun y u hu ↦ by
    rw [encode_seedLanes_dirSeeds level hok.logLaneLen_le _ z hu hx, hzx, mul_one]
  have hlen : ∀ y, (seedLanes level (dirSeeds level (yv y) z)).length = 2 ^ level.fold :=
    fun y ↦ by rw [seedLanes, Mask.length_levelLanes]
  have hL0 : ∀ y, (Prover.levelLanes first (Vector.replicate (2 ^ shape.n) (0 : K)).toArray
        ⟨d0 y, Mask.zeroSigma first⟩).map (·.map ofK) =
      seedLanes first (if i = 0 then dirSeeds level (yv y) z else zeroSeeds first) :=
    fun y ↦ by rw [levelLanes_seedInput, hd0 y]
  have hrun : ∀ y, ∃ new : List Word,
      wordsAlong (first :: rest) claims history (zeroWordsInput
        (⟨d0 y, Mask.zeroSigma first⟩,
          seedCoins (first :: rest) (some i) (dirSeeds level (yv y) z)) :
        ProverInput shape.n) =
        Prover.encodeFirst first (Prover.levelLanes first
          (Vector.replicate (2 ^ shape.n) (0 : K)).toArray ⟨d0 y, Mask.zeroSigma first⟩) ::
            new ∧
      new.length = rest.length ∧
      ∀ k < rest.length,
        (i = k + 1 → ∃ g' : List E, (∀ c ∈ g', c = 0) ∧ new.getD k (fun _ ↦ []) =
          Prover.encodeNext level (seedLanes level (dirSeeds level (yv y) z)) g') ∧
        (i ≠ k + 1 → ∀ x, ∀ c ∈ (new.getD k fun _ ↦ []) x, c = 0) := fun y ↦
    (iopRun_seedInput (n := shape.n) first rest hchain claims (answersOf history) i level hi
      (d0 y) (dirSeeds level (yv y) z) (seedShape_dirSeeds level _ z) (hd0 y)
      (dirSeeds_fold level _ z _ (hfold y))
      (fun o ho ho1 a ha ↦ hLz y a (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨o, ho, by rw [ite_eq_left ho1]; exact ha⟩)))).2
  have hrow0 : ∀ y a, ∀ k ∈ Prover.encodeFirst first (Prover.levelLanes first
      (Vector.replicate (2 ^ shape.n) (0 : K)).toArray ⟨d0 y, Mask.zeroSigma first⟩) a,
      ∃ lane ∈ seedLanes first (if i = 0 then dirSeeds level (yv y) z else zeroSeeds first),
        k = ((Prover.encode first lane).getD a 0).c0 := by
    intro y a k hk
    simp only [Prover.encodeFirst, Prover.encodeFirst.leavesOf, List.map_map, List.mem_map,
      Function.comp_apply] at hk
    obtain ⟨lane, hlane, rfl⟩ := hk
    exact ⟨lane.map ofK, hL0 y ▸ List.mem_map_of_mem hlane, rfl⟩
  refine row_unpredictable_of_family hlevels claims words history i x avoid target htarget R hR
    (fun y ↦ (⟨d0 y, Mask.zeroSigma first⟩,
      seedCoins (first :: rest) (some i) (dirSeeds level (yv y) z)))
    (fun y ↦ ⟨⟨(hd0len y).1, (hd0len y).2, (Mask.zeroSigma_shape first).1,
        (Mask.zeroSigma_shape first).2⟩,
      coinsWellFormed_seedCoins _ _ level _
        (fun j hj ↦ by obtain rfl := Option.some.inj hj; exact hi) (length_dirSeeds level _ z)
        (length_of_mem_dirSeeds level _ z)⟩)
    (fun y ↦ (iopRun_seedInput (n := shape.n) first rest hchain claims (answersOf history) i
      level hi (d0 y) (dirSeeds level (yv y) z) (seedShape_dirSeeds level _ z) (hd0 y)
      (dirSeeds_fold level _ z _ (hfold y))
      (fun o ho ho1 a ha ↦ hLz y a (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨o, ho, by rw [ite_eq_left ho1]; exact ha⟩)))).1)
    ?_ ?_ ?_ B hB hcard
  · intro y j hj x' k hk
    obtain ⟨new, hwords, hnew, hnk⟩ := hrun y
    rw [hwords] at hk
    cases j with
    | zero =>
      rw [List.getD_cons_zero] at hk
      obtain ⟨lane, hlane, rfl⟩ := hrow0 y x' k hk
      rw [ite_eq_right (Ne.symm hj)] at hlane
      rw [getD_encode_zero first _ (zeroLanes_seedLanes first _ hlane) x']
      rfl
    | succ j =>
      rw [List.getD_cons_succ] at hk
      by_cases hjr : j < rest.length
      · exact (hnk j hjr).2 (Ne.symm hj) x' k hk
      · rw [List.getD_eq_default _ _ (by omega)] at hk
        simp at hk
  · intro y a ha k hk
    obtain ⟨new, hwords, hnew, hnk⟩ := hrun y
    rw [hwords] at hk
    by_cases hi0 : i = 0
    · subst hi0
      obtain rfl : first = level := by simpa using hi
      rw [List.getD_cons_zero] at hk
      obtain ⟨lane, hlane, rfl⟩ := hrow0 y a k hk
      rw [ite_eq_left rfl] at hlane
      rw [hLz y a (List.mem_append_right _ ha) lane hlane]
      rfl
    · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hi0
      have hi' : i' < rest.length := by
        have h : rest[i']? = some level := by simpa using hi
        exact (List.getElem?_eq_some_iff.mp h).1
      rw [List.getD_cons_succ] at hk
      obtain ⟨g', hg', hnew'⟩ := (hnk i' hi').1 rfl
      rw [hnew'] at hk
      refine encodeNext_row_eq_zero level _ g' a (fun lane hlane ↦ ?_) k hk
      rcases List.mem_append.mp hlane with hlane | hlane
      · exact hLz y a (List.mem_append_right _ ha) lane hlane
      · split_ifs at hlane with hgn
        · simp at hlane
        · obtain rfl := List.mem_singleton.mp hlane
          exact getD_encode_zero level _ hg' a
  · intro y y' hrows
    refine hinj y y' fun u hu ↦ ?_
    obtain ⟨new, hwords, hnew, hnk⟩ := hrun y
    obtain ⟨new', hwords', hnew', hnk'⟩ := hrun y'
    rw [hwords, hwords'] at hrows
    by_cases hi0 : i = 0
    · subst hi0
      obtain rfl : first = level := by simpa using hi
      have h := hrows u
      have hul : ∀ y, u < (Prover.levelLanes first (Vector.replicate (2 ^ shape.n) (0 : K)).toArray
          ⟨d0 y, Mask.zeroSigma first⟩).length := fun y ↦ by
        rw [Prover.levelLanes, Mask.length_messageLanes]
        exact hu
      rw [List.getD_cons_zero, List.getD_cons_zero, getD_encodeFirst_row _ _ _ _ (hul y),
        getD_encodeFirst_row _ _ _ _ (hul y'), hL0 y, hL0 y', ite_eq_left rfl, ite_eq_left rfl,
        hval y u hu, hval y' u hu] at h
      exact ⟨h, fun hne ↦ absurd rfl hne⟩
    · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hi0
      have hi' : i' < rest.length := by
        have h : rest[i']? = some level := by simpa using hi
        exact (List.getElem?_eq_some_iff.mp h).1
      obtain ⟨g, -, hg⟩ := (hnk i' hi').1 rfl
      obtain ⟨g', -, hg'⟩ := (hnk' i' hi').1 rfl
      simp only [List.getD_cons_succ, hg, hg'] at hrows
      have hlimb : ∀ l < 3,
          [(yv y u).c0, (yv y u).c1, (yv y u).c2].getD l 0 =
            [(yv y' u).c0, (yv y' u).c1, (yv y' u).c2].getD l 0 := fun l hl ↦ by
        have h := hrows (3 * u + l)
        rwa [getD_encodeNext_row level _ g x u l (by rw [hlen]; exact hu) hl,
          getD_encodeNext_row level _ g' x u l (by rw [hlen]; exact hu) hl, hval y u hu,
          hval y' u hu] at h
      have h0 := hlimb 0 (by norm_num)
      have h1 := hlimb 1 (by norm_num)
      have h2 := hlimb 2 (by norm_num)
      simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2
      exact ⟨h0, fun _ ↦ E.ext_c h0 h1 h2⟩

/-- A function on `Fin n`, on the naturals: zero from `n` on. -/
def extendFin {A : Type} [Zero A] {n : ℕ} (y : Fin n → A) (u : ℕ) : A :=
  if h : u < n then y ⟨u, h⟩ else 0

theorem extendFin_val {A : Type} [Zero A] {n : ℕ} (y : Fin n → A) (u : Fin n) :
    extendFin y u.val = y u := by
  simp [extendFin]

/-- A number with `2^c ≤ n 2^b` is at least `2^a`, for `a + b ≤ c`. -/
theorem two_pow_le_of_mul (a b c n : ℕ) (hexp : a + b ≤ c) (h : 2 ^ c ≤ n * 2 ^ b) :
    2 ^ a ≤ n := by
  refine Nat.le_of_mul_le_mul_right (le_trans ?_ h) (Nat.two_pow_pos b)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) hexp

/-- The kernel of a fold of at least `16` lanes of `2^q` values, `q ≥ 64`, into `E` has at least
`2^832` elements. -/
theorem card_bound (q fold card : ℕ) (hq : 64 ≤ q) (h4 : 4 ≤ fold)
    (h : (2 ^ q) ^ 2 ^ fold ≤ card * 2 ^ 192) : 2 ^ 832 ≤ card := by
  have h16 : 2 ^ 4 ≤ 2 ^ fold := Nat.pow_le_pow_right (by norm_num) h4
  have hexp : 832 + 192 ≤ q * 2 ^ fold :=
    calc 832 + 192 = 64 * 2 ^ 4 := by norm_num
      _ ≤ q * 2 ^ fold := Nat.mul_le_mul hq h16
  exact two_pow_le_of_mul 832 192 (q * 2 ^ fold) card hexp ((pow_mul 2 q (2 ^ fold)).trans_le h)

/-- A power of two as a real number. -/
theorem cast_two_pow (n : ℕ) : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by
  push_cast
  rfl

/-- **An unopened leaf is unpredictable** (ZOOK Lemma B.1, on the honest prover's coins). At a
valid shape, take a history, a level `i`, a leaf `x` of its domain and leaves `avoid`, such that
the leaves the history opens in matrix `i` and `avoid` are in the domain, at most `ω_i` together,
and not `x`. Let `target` read the matrices but matrix `i` outside `avoid`, and let `R` be an
event of the coins that the messages against the history's answers fix. Then, the coins uniform,
`R` holds and row `x` of matrix `i` is the target with probability at most `leafBound` times
that of `R`. -/
theorem row_unpredictable {shape : Shape} (hvalid : shape.Valid) {first : Level}
    {rest : List Level} (hlevels : ladder shape.n shape.logInvRate = some (first :: rest))
    (claims : List (List E × E)) (words : Vector K (2 ^ shape.n)) (history : History) (i : Nat)
    (level : Level) (hi : (first :: rest)[i]? = some level) (x : Nat)
    (hx : x < 2 ^ level.logDomain) (avoid : List Nat)
    (hdom : ∀ a ∈ openedOf history i ++ avoid, a < 2 ^ level.logDomain)
    (hcard : (openedOf history i ++ avoid).toFinset.card ≤ level.queries)
    (hxo : x ∉ openedOf history i ++ avoid) (target : List Word → List K)
    (htarget : ∀ W W' : List Word, W.length = W'.length →
      (∀ j, j ≠ i → W.getD j (fun _ ↦ []) = W'.getD j fun _ ↦ []) →
      (∀ a ∈ avoid, (W.getD i fun _ ↦ []) a = (W'.getD i fun _ ↦ []) a) → target W = target W')
    (R : LaneRandomness K × List SwitchRandomness → Prop)
    (hR : ∀ c c' : LaneRandomness K × List SwitchRandomness,
      (coinsInput words c).WellFormed (first :: rest) →
      (coinsInput words c').WellFormed (first :: rest) →
      iopMessages (first :: rest) claims (answersOf history) (coinsInput words c) =
        iopMessages (first :: rest) claims (answersOf history) (coinsInput words c') →
      (R c ↔ R c')) :
    Pr{let c ← (proverCoins shape).toProbComp}[R c ∧
        ((wordsAlong (first :: rest) claims history (coinsInput words c)).getD i fun _ ↦ []) x =
          target (wordsAlong (first :: rest) claims history (coinsInput words c))] ≤
      leafBound * Pr{let c ← (proverCoins shape).toProbComp}[R c] := by
  classical
  obtain ⟨levels', hl', hf⟩ := ladder_facts hvalid
  obtain rfl := Option.some.inj (hlevels.symm.trans hl')
  obtain ⟨h4, -, -, -, hdom64, -, -⟩ := hf.level_bounds level (List.mem_of_getElem? hi)
  have hlt : ∀ a ∈ insert x ((openedOf history i ++ avoid).toFinset : Set ℕ), a < 2 ^ 64 := by
    intro a ha
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by norm_num) hdom64)
    rcases ha with rfl | ha
    · exact hx
    · exact hdom a (List.mem_toFinset.mp ha)
  have hS : (openedOf history i ++ avoid).toFinset.card < level.seedLen :=
    Nat.lt_succ_of_le hcard
  have hxS : x ∉ (openedOf history i ++ avoid).toFinset := fun h ↦ hxo (List.mem_toFinset.mp h)
  have hseed64 : ∀ j < level.seedLen, j < 2 ^ 64 := fun j hj ↦ by
    have hq := (hf.level_bounds level (List.mem_of_getElem? hi)).2.2.2.1
    have : level.seedLen = level.queries + 1 := rfl
    omega
  have hbound : leafBound = ENNReal.ofReal (1 / ((2 ^ 832 : ℕ) : ℝ)) :=
    congrArg (fun t : ℝ ↦ ENNReal.ofReal (1 / t)) (cast_two_pow 832).symm
  rw [hbound]
  by_cases hi0 : i = 0
  · subst hi0
    obtain rfl : first = level := by simpa using hi
    obtain ⟨zK, hzS, hzx⟩ := exists_seedEval_separator novel (m := first.seedLen)
      (fun j hj ↦ degree_novel (hseed64 j hj)) (S := (openedOf history 0 ++ avoid).toFinset)
      (x := x) K.ofBits (fun a ha b hb h ↦ K.ofBits_injOn (hlt a ha) (hlt b hb) h) hS hxS
    refine row_unpredictable_of_seeds hvalid hlevels claims words history 0 first hi x hx avoid
      hdom target htarget R hR
      (N := {y : Fin (2 ^ first.fold) → K // ∑ u,
        foldCoeff (seedAlphas (first :: rest) 0 (challengesOf history)) u.val *
          algebraMap K E (y u) = 0})
      (fun y u ↦ ofK (extendFin y.1 u)) (fun t ↦ ofK (zK t))
      (fun y ↦ (List.range (2 ^ first.fold)).map fun u ↦
        List.ofFn fun t ↦ extendFin y.1 u * zK t)
      (fun y ↦ by
        rw [ite_eq_left rfl]
        simp [dirSeeds, List.map_ofFn, Function.comp_def, ofK_mul])
      (fun y ↦ ⟨by simp, fun seed hs ↦ by
        obtain ⟨u, -, rfl⟩ := List.mem_map.mp hs
        simp⟩)
      (fun y ↦ by
        refine (Fin.sum_univ_eq_sum_range (fun u ↦
          foldCoeff (seedAlphas (first :: rest) 0 (challengesOf history)) u *
            ofK (extendFin y.1 u)) _).symm.trans ((Finset.sum_congr rfl fun u _ ↦ ?_).trans y.2)
        rw [extendFin_val, algebraMap_apply_eq_ofK])
      (fun a ha ↦ by
        rw [seedEval_ofK, hzS a (List.mem_toFinset.mpr ha)]
        exact ofK_zero)
      (by rw [seedEval_ofK, hzx]; rfl)
      (fun y y' h ↦ Subtype.ext (funext fun u ↦ by
        have hu : extendFin y.1 u.val = extendFin y'.1 u.val := (h u.val u.isLt).1
        rwa [extendFin_val, extendFin_val] at hu))
      (2 ^ 832) (by positivity) ?_
    have hk := card_pow_le_card_fold_kernel_mul (F := K) (G := E)
      (fun u : Fin (2 ^ first.fold) ↦
        foldCoeff (seedAlphas (first :: rest) 0 (challengesOf history)) u.val)
    rw [K.card, E.card, Fintype.card_fin] at hk
    exact card_bound 64 first.fold _ le_rfl h4 hk
  · obtain ⟨z, hzS, hzx⟩ := exists_seedEval_separator novelE (m := level.seedLen)
      (fun j hj ↦ degree_novelE (hseed64 j hj)) (S := (openedOf history i ++ avoid).toFinset)
      (x := x) (fun a ↦ ofK (K.ofBits a))
      (fun a ha b hb h ↦ K.ofBits_injOn (hlt a ha) (hlt b hb) (ofK_injective h)) hS hxS
    refine row_unpredictable_of_seeds hvalid hlevels claims words history i level hi x hx avoid
      hdom target htarget R hR
      (N := {y : Fin (2 ^ level.fold) → E // ∑ u,
        foldCoeff (seedAlphas (first :: rest) i (challengesOf history)) u.val *
          algebraMap E E (y u) = 0})
      (fun y u ↦ extendFin y.1 u) z
      (fun _ ↦ List.replicate (2 ^ first.fold) (List.replicate first.seedLen 0))
      (fun y ↦ by
        rw [ite_eq_right hi0]
        simp [zeroSeeds, List.map_replicate, ofK_zero])
      (fun y ↦ ⟨by simp, fun seed hs ↦ by
        rw [List.mem_replicate] at hs
        rw [hs.2, List.length_replicate]⟩)
      (fun y ↦ by
        refine (Fin.sum_univ_eq_sum_range (fun u ↦
          foldCoeff (seedAlphas (first :: rest) i (challengesOf history)) u *
            extendFin y.1 u) _).symm.trans ((Finset.sum_congr rfl fun u _ ↦ ?_).trans y.2)
        rw [extendFin_val]
        rfl)
      (fun a ha ↦ hzS a (List.mem_toFinset.mpr ha)) hzx
      (fun y y' h ↦ Subtype.ext (funext fun u ↦ by
        have hu : extendFin y.1 u.val = extendFin y'.1 u.val := (h u.val u.isLt).2 hi0
        rwa [extendFin_val, extendFin_val] at hu))
      (2 ^ 832) (by positivity) ?_
    have hk := card_pow_le_card_fold_kernel_mul (F := E) (G := E)
      (fun u : Fin (2 ^ level.fold) ↦
        foldCoeff (seedAlphas (first :: rest) i (challengesOf history)) u.val)
    rw [E.card, Fintype.card_fin] at hk
    exact card_bound 192 level.fold _ (by norm_num) h4 hk

/-- `row_unpredictable` given that the honest prover reaches a move after the history. -/
theorem row_unpredictable_reaches {shape : Shape} (hvalid : shape.Valid) {first : Level}
    {rest : List Level} (hlevels : ladder shape.n shape.logInvRate = some (first :: rest))
    (commitment : Commitment) (claim : PcsClaim shape.n) (oodPoints : List E × List E)
    (words : Vector K (2 ^ shape.n)) (history : History) (move : Move Unit) (i : Nat)
    (level : Level) (hi : (first :: rest)[i]? = some level) (x : Nat)
    (hx : x < 2 ^ level.logDomain) (avoid : List Nat)
    (hdom : ∀ a ∈ openedOf history i ++ avoid, a < 2 ^ level.logDomain)
    (hcard : (openedOf history i ++ avoid).toFinset.card ≤ level.queries)
    (hxo : x ∉ openedOf history i ++ avoid) (target : List Word → List K)
    (htarget : ∀ W W' : List Word, W.length = W'.length →
      (∀ j, j ≠ i → W.getD j (fun _ ↦ []) = W'.getD j fun _ ↦ []) →
      (∀ a ∈ avoid, (W.getD i fun _ ↦ []) a = (W'.getD i fun _ ↦ []) a) →
        target W = target W') :
    Pr{let c ← (proverCoins shape).toProbComp}[
        (iopStrategy shape (first :: rest) first commitment claim oodPoints words c).Reaches
            history move ∧
          ((wordsAlong (first :: rest) (inputClaims commitment claim oodPoints) history
              (coinsInput words c)).getD i fun _ ↦ []) x =
            target (wordsAlong (first :: rest) (inputClaims commitment claim oodPoints) history
              (coinsInput words c))] ≤
      leafBound * Pr{let c ← (proverCoins shape).toProbComp}[
        (iopStrategy shape (first :: rest) first commitment claim oodPoints words c).Reaches
          history move] :=
  row_unpredictable hvalid hlevels (inputClaims commitment claim oodPoints) words history i level
    hi x hx avoid hdom hcard hxo target htarget _ fun _ _ hc hc' hm ↦
      reaches_iff_of_messages first rest _ hc hc' history hm move

/-- `row_unpredictable` given that the honest prover follows the history to its end. -/
theorem row_unpredictable_follows {shape : Shape} (hvalid : shape.Valid) {first : Level}
    {rest : List Level} (hlevels : ladder shape.n shape.logInvRate = some (first :: rest))
    (commitment : Commitment) (claim : PcsClaim shape.n) (oodPoints : List E × List E)
    (words : Vector K (2 ^ shape.n)) (history : History) (i : Nat)
    (level : Level) (hi : (first :: rest)[i]? = some level) (x : Nat)
    (hx : x < 2 ^ level.logDomain) (avoid : List Nat)
    (hdom : ∀ a ∈ openedOf history i ++ avoid, a < 2 ^ level.logDomain)
    (hcard : (openedOf history i ++ avoid).toFinset.card ≤ level.queries)
    (hxo : x ∉ openedOf history i ++ avoid) (target : List Word → List K)
    (htarget : ∀ W W' : List Word, W.length = W'.length →
      (∀ j, j ≠ i → W.getD j (fun _ ↦ []) = W'.getD j fun _ ↦ []) →
      (∀ a ∈ avoid, (W.getD i fun _ ↦ []) a = (W'.getD i fun _ ↦ []) a) →
        target W = target W') :
    Pr{let c ← (proverCoins shape).toProbComp}[
        (iopStrategy shape (first :: rest) first commitment claim oodPoints words c).Follows
            history () ∧
          ((wordsAlong (first :: rest) (inputClaims commitment claim oodPoints) history
              (coinsInput words c)).getD i fun _ ↦ []) x =
            target (wordsAlong (first :: rest) (inputClaims commitment claim oodPoints) history
              (coinsInput words c))] ≤
      leafBound * Pr{let c ← (proverCoins shape).toProbComp}[
        (iopStrategy shape (first :: rest) first commitment claim oodPoints words c).Follows
          history ()] :=
  row_unpredictable hvalid hlevels (inputClaims commitment claim oodPoints) words history i level
    hi x hx avoid hdom hcard hxo target htarget _ fun _ _ hc hc' hm ↦
      follows_iff_of_messages first rest _ hc hc' history hm

end LeanPcs.Zk

end
