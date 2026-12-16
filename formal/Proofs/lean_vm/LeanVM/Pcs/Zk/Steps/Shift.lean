module

public import LeanVM.Pcs.Zk.Hybrids
public import LeanVM.Pcs.Zk.Shift.Absorb
import Common.Log2Ceil
import LeanVM.Prover.Mle
import Mathlib.Tactic.Ring

/-!
# The shift lemma

The algebraic heart of leanPCS's zero knowledge (ZOOK Lemma 6.2 and Construction 11.1). Against
the answers of a stream of challenges in which every code switch has a nonzero pad weight, words
that vanish at the three claimed points can be sent with coins that make every message of the
honest prover zero (`shift_proved`). As the transcript is additive in the prover's inputs
(`iopTranscript_add`), adding these coins to the honest prover's hides a change of the words that
keeps the leakage.

The coins are built level by level, with the invariant that the level's message has a zero dot
product with its weight (`LevelsAbsorb`):

* at level `0` the weight is the batch of `eq(point_j, ·)`, and the words vanish at the points;
* the masks absorb the rounds and the seeds the opened rows (`exists_level_coins`), so the folded
  lane `F` has `⟨W', F⟩ = 0` and `P_F = 0` at the opened leaves (`fold_step`);
* the pad absorbs the out-of-domain value, and the next message `F`, then the pad, has a zero dot
  product with its weight (`cons_step`);
* at the last level the mask lane is `g = γ* F`, so that `μ*`, the disclosed lane, its rounds and
  `P_g` at the opened leaves are zero (`levelsAbsorb`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Prover Finset
open LeanVM.Protocol.Compile (Word)

/-! ## The levels -/

/-- What the shift lemma needs of a level: six or two mask cells, and a lane and a domain of at
most `2^64` cells. -/
structure LevelOK (level : Level) : Prop where
  mask : level.maskLen = 2 ∨ level.maskLen = 6
  logLaneLen_le : level.logLaneLen ≤ 64
  logDomain_le : level.logDomain ≤ 64

/-- **Levels in a chain**: each is `LevelOK`, each after the first has two mask cells, its folds
leave `d_(i+1) = d_i - ℓ_(i+1)` variables, and its `a_(i+1) 2^(ℓ_(i+1))` aux cells are the seed,
mask, aux and pad cells of the level before. -/
def Chained : List Level → Prop
  | level :: next :: rest =>
    LevelOK level ∧ next.maskLen = 2 ∧ next.mainVars + next.fold = level.mainVars ∧
      level.seedMaskAuxLen + level.padLen = next.auxLen * 2 ^ next.fold ∧ Chained (next :: rest)
  | [level] => LevelOK level
  | [] => True

/-- Levels that are `LevelOK`, with two mask cells after the first and consecutive levels linked,
are in a chain. -/
theorem chained_of : ∀ (levels : List Level), (∀ level ∈ levels, LevelOK level) →
    (∀ level ∈ levels.tail, level.maskLen = 2) →
    (∀ pair ∈ levels.zip levels.tail, pair.2.mainVars + pair.2.fold = pair.1.mainVars ∧
      pair.1.seedMaskAuxLen + pair.1.padLen = pair.2.auxLen * 2 ^ pair.2.fold) →
    Chained levels
  | [], _, _, _ => trivial
  | [level], h, _, _ => h level (by simp)
  | level :: next :: rest, h, hmask, hpair =>
    ⟨h level (by simp), hmask next (by simp), (hpair (level, next) (by simp)).1,
      (hpair (level, next) (by simp)).2,
      chained_of (next :: rest) (fun l hl ↦ h l (List.mem_cons_of_mem _ hl))
        (fun l hl ↦ hmask l (List.mem_cons_of_mem _ hl))
        fun p hp ↦ hpair p (by simpa using Or.inr hp)⟩

/-- The levels of a valid shape are in a chain. -/
theorem _root_.LeanPcs.LadderFacts.chained {shape : Shape} {levels : List Level}
    (h : LadderFacts shape levels) : Chained levels := by
  refine chained_of levels (fun level hlevel ↦ ?_) (fun level hlevel ↦ (h.rest level hlevel).2)
    h.chain
  obtain ⟨-, -, -, -, hdom, hlane, -⟩ := h.level_bounds level hlevel
  refine ⟨?_, ?_, hdom⟩
  · cases levels with
    | nil => simp at hlevel
    | cons first rest =>
      rcases List.mem_cons.mp hlevel with rfl | hrest
      · exact Or.inr (h.first level (by simp)).2.2.1
      · exact Or.inl (h.rest level hrest).2
  · rw [Level.logLaneLen, LeanVM.log2Ceil_eq_clog]
    exact (Nat.clog_le_of_le_pow hlane.le).trans hdom

/-! ## The query positions -/

private theorem queryPositionsAux_spec (depth : ℕ) : ∀ (fuel remaining : ℕ) (cs : List E),
    (queryPositionsAux depth fuel remaining cs).1.length ≤ remaining ∧
      ∀ x ∈ (queryPositionsAux depth fuel remaining cs).1, x < 2 ^ depth
  | 0, _, _ => by simp [queryPositionsAux]
  | fuel + 1, remaining, cs => by
    by_cases h : remaining = 0
    · simp [queryPositionsAux, h]
    · obtain ⟨h₁, h₂⟩ := queryPositionsAux_spec depth fuel
        (remaining - min (192 / depth) remaining) cs.tail
      have hmin : min (192 / depth) remaining ≤ remaining := Nat.min_le_right _ _
      simp only [queryPositionsAux, h, ↓reduceIte]
      refine ⟨?_, fun x hx ↦ ?_⟩
      · rw [List.length_append, List.length_map, List.length_range]
        omega
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
          exact Nat.mod_lt _ (Nat.two_pow_pos _)
        · exact h₂ x hx

/-- **The query positions of a level**: at most `count` leaves of a domain of `2^depth` points. -/
theorem queryPositions_spec (depth count : ℕ) (cs : List E) :
    (queryPositions depth count cs).1.length ≤ count ∧
      ∀ x ∈ (queryPositions depth count cs).1, x < 2 ^ depth :=
  queryPositionsAux_spec depth count count cs

/-! ## The coins of a level -/

/-- **The coins of a level absorb its message.** For a message of an `E` level with a zero dot
product with its weight, challenges `ε`, `α` and at most `ω_i` leaves, some coins of the level
give lanes whose mask sum and rounds are zero, and whose polynomials are zero at the leaves. -/
theorem exists_level_coins (level : Level) (hok : LevelOK level) (hmask : level.maskLen = 2)
    (message : Array E) (W : List E) (epsilon : E) (alphas : List E)
    (halphas : alphas.length = level.fold) (positions : List ℕ)
    (hcount : positions.length ≤ level.queries)
    (hpos : ∀ x ∈ positions, x < 2 ^ level.logDomain)
    (hW : W.length ≤ (2 ^ level.mainVars + level.auxLen) * 2 ^ level.fold)
    (hdot : dot W message.toList = 0) :
    ∃ randomness : Prover.LaneRandomness E, randomness.WellFormed level ∧
      LanesShape level (Prover.levelLanes level message randomness) ∧
      lanesDot level (Prover.laneWeights level W)
        (Prover.levelLanes level message randomness) = 0 ∧
      maskSum level (Prover.levelLanes level message randomness) = 0 ∧
      (∀ c ∈ roundCoefficients (roundTables level (Prover.levelLanes level message randomness)
        (Prover.laneWeights level W) epsilon) alphas, c = 0) ∧
      ∀ lane ∈ Prover.levelLanes level message randomness, ∀ x ∈ positions,
        leafEval level lane x = 0 := by
  obtain ⟨sigma, hsigma, hrounds⟩ :=
    exists_sigma_rounds_zero level hmask message (fun _ ↦ W) epsilon alphas halphas
  obtain ⟨seeds, hlen, hseed, hleaf⟩ := exists_seeds_leaf_zero level hok.logLaneLen_le
    hok.logDomain_le message sigma hsigma positions
    (hcount.trans (Nat.le_succ _)) hpos
  have hseeds : Mask.SeedShape level seeds := fun u hu ↦ by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hu)]
    exact hseed _ (List.getElem_mem _)
  exact ⟨⟨seeds, sigma⟩, ⟨hlen, hseed, hsigma.1, hsigma.2⟩,
    lanesShape_levelLanes level message seeds sigma hseeds hsigma,
    (lanesDot_laneWeights level W message seeds sigma hseeds hsigma hW).trans hdot,
    (hrounds seeds hseeds).1, (hrounds seeds hseeds).2, hleaf⟩

/-! ## Opened rows -/

/-- A row of the oracle of a later level is zero if every codeword is zero there. -/
theorem encodeNext_row_eq_zero (level : Level) (lanes : List (List E)) (g : List E) (x : ℕ)
    (h : ∀ lane ∈ lanes ++ (if g = [] then [] else [g]),
      (Prover.encode level lane).getD x 0 = 0) :
    ∀ k ∈ Prover.encodeNext level lanes g x, k = 0 := by
  intro k hk
  simp only [Prover.encodeNext, Prover.encodeNext.leavesOf, List.mem_flatMap, List.mem_map] at hk
  obtain ⟨code, ⟨lane, hlane, rfl⟩, hk⟩ := hk
  rw [h lane hlane] at hk
  simpa using hk

/-- The matrix that a run's next query opens, when the next opening is of the last matrix but
one. -/
private theorem nextRows_eq (words : List Word) (M N : Word) (challenges : List E)
    (positions : List ℕ) (openings : List (ℕ × List ℕ)) (messages : List Message) :
    RunState.nextRows ⟨words ++ [M] ++ [N], challenges, (words.length, positions) :: openings,
      messages⟩ = positions.map M := by
  simp [RunState.nextRows]

/-- The matrix that a run's next query opens, when the next opening is of the last matrix. -/
private theorem nextRows_eq_last (words : List Word) (M : Word) (challenges : List E)
    (positions : List ℕ) (openings : List (ℕ × List ℕ)) (messages : List Message) :
    RunState.nextRows ⟨words ++ [M], challenges, (words.length, positions) :: openings,
      messages⟩ = positions.map M := by
  simp [RunState.nextRows]

/-! ## The levels absorb a message of zero weight -/

/-- **The levels from an `E` level absorb a message of zero weight**: for a message of the level
with a zero dot product with its weight, and challenges in which every code switch has a nonzero
pad weight, some coins of the level, a mask lane if it is the last, and coins of the code
switches after it make every message of the levels zero, the level's oracle being the last
matrix committed. -/
def LevelsAbsorb (level : Level) (levels : List Level) : Prop :=
  ∀ (message : Array E) (W : List E) (challenges : List E) (words : List Word),
    W.length ≤ (2 ^ level.mainVars + level.auxLen) * 2 ^ level.fold →
    dot W message.toList = 0 → NonzeroBetas (level :: levels) challenges →
    ∃ (randomness : Prover.LaneRandomness E) (g : List E) (coins : List Prover.SwitchRandomness),
      randomness.WellFormed level ∧ (g.length = if levels.isEmpty then level.laneLen else 0) ∧
      CoinsWellFormed (level :: levels) coins ∧
      ∀ messages : List Message, ∃ new : List Message,
        ((Prover.whirLevels (level :: levels) coins
            (Prover.levelLanes level message randomness) g
            fun _ ↦ Prover.laneWeights level W).iopRun
          ⟨words ++ [Prover.encodeNext level (Prover.levelLanes level message randomness) g],
            challenges, whirOpenings words.length (level :: levels) challenges,
            messages⟩).2.messages = messages ++ new ∧
          ∀ m ∈ new, m.entry = 0

/-- **A level before the last, then the levels after it.** On lanes of the level whose claim,
mask sum and rounds are zero and whose polynomials are zero at the queried leaves, with an oracle
whose queried rows are zero: if the levels after absorb a message of zero weight, some coins of
the code switches make every message from this level on zero. -/
theorem cons_step (level next : Level) (rest : List Level) (hok : LevelOK level)
    (hmain : next.mainVars + next.fold = level.mainVars)
    (hcarry : level.seedMaskAuxLen + level.padLen = next.auxLen * 2 ^ next.fold)
    (ih : LevelsAbsorb next rest) (lanes : List (List E)) (weightsOf : E → List (List E))
    (M : Word) (challenges : List E) (words : List Word) (hl : LanesShape level lanes)
    (hw : LanesShape level (weightsOf (roundChallenges level challenges).epsilon))
    (hdot : lanesDot level (weightsOf (roundChallenges level challenges).epsilon) lanes = 0)
    (hsum : maskSum level lanes = 0)
    (hrounds : ∀ c ∈ roundCoefficients
      (roundTables level lanes (weightsOf (roundChallenges level challenges).epsilon)
        (roundChallenges level challenges).epsilon) (roundChallenges level challenges).alphas,
      c = 0)
    (hleaf : ∀ lane ∈ lanes,
      ∀ x ∈ (switchChallenges level (roundChallenges level challenges).rest).queries,
        leafEval level lane x = 0)
    (hrows : ∀ x ∈ (switchChallenges level (roundChallenges level challenges).rest).queries,
      ∀ k ∈ M x, k = 0)
    (hbeta : NonzeroBetas (level :: next :: rest) challenges) :
    ∃ (randomness : Prover.SwitchRandomness) (coins : List Prover.SwitchRandomness),
      randomness.WellFormed level next rest.isEmpty ∧ CoinsWellFormed (next :: rest) coins ∧
      ∀ (g : List E) (messages : List Message), ∃ new : List Message,
        ((Prover.whirLevels (level :: next :: rest) (randomness :: coins) lanes g
            weightsOf).iopRun
          ⟨words ++ [M], challenges, whirOpenings words.length (level :: next :: rest) challenges,
            messages⟩).2.messages = messages ++ new ∧
          ∀ m ∈ new, m.entry = 0 := by
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = roundChallenges level challenges := ⟨_, rfl⟩
  obtain ⟨sw, hsw⟩ : ∃ sw, sw = switchChallenges level rc.rest := ⟨_, rfl⟩
  rw [← hrc] at hw hdot hrounds hleaf hrows
  rw [← hsw] at hleaf hrows
  have halphas : rc.alphas.length = level.fold := by rw [hrc]; exact List.takeD_length _ _ _
  have hbetas : sw.betas.length = level.padLen := by rw [hsw]; exact List.takeD_length _ _ _
  have hoodLen : sw.oodPoint.length = level.logLaneLen := by
    rw [hsw]; exact List.takeD_length _ _ _
  obtain ⟨hs₁, hs₂, hWF, hFleaf⟩ := fold_step level hok.mask lanes _ hl hw rc.epsilon rc.alphas
    halphas hdot hsum hrounds
  obtain ⟨folded, hfolded⟩ : ∃ folded, folded =
      foldTables (roundTables level lanes (weightsOf rc.epsilon) rc.epsilon) rc.alphas := ⟨_, rfl⟩
  rw [← hfolded] at hs₁ hs₂ hWF hFleaf
  have hbeta' : (∃ beta ∈ sw.betas, beta ≠ 0) ∧ NonzeroBetas (next :: rest) sw.rest := by
    rw [hsw, hrc]; exact hbeta
  obtain ⟨pad, hpadLen, hood⟩ := exists_pad_ood_zero sw.oodPoint sw.betas folded.2 hbeta'.1
  obtain ⟨W₂, hW₂⟩ : ∃ W₂, W₂ = Prover.messageWeight level folded.1.toList sw.oodPoint sw.betas
    sw.lam sw.queries := ⟨_, rfl⟩
  have hdot₂ : dot W₂ (folded.2.toList ++ pad) = 0 := by
    rw [hW₂]
    exact dot_messageWeight_eq_zero level _ _ (by simp [hs₁]) (by simp [hs₂]) _ hoodLen _ pad _ _
      hWF hood fun x hx ↦ hFleaf x fun lane hlane ↦ hleaf lane hlane x hx
  have hW₂len : W₂.length ≤ (2 ^ next.mainVars + next.auxLen) * 2 ^ next.fold := by
    rw [hW₂, length_messageWeight level _ (by simp [hs₁]) _ hoodLen, hbetas, Level.laneLen,
      add_assoc, hcarry, ← hmain, pow_add]
    exact le_of_eq (by ring)
  obtain ⟨r₂, g₂, coins₂, hr₂, hg₂, hc₂, hrun₂⟩ := ih (folded.2.toList ++ pad).toArray W₂ sw.rest
    (words ++ [M]) hW₂len (by simpa using hdot₂) hbeta'.2
  refine ⟨⟨pad, r₂, g₂⟩, coins₂, ⟨hpadLen.trans hbetas, hr₂, hg₂⟩, hc₂, fun g messages ↦ ?_⟩
  obtain ⟨new₂, hnew₂, hzero₂⟩ := hrun₂ (messages ++ (.scalar (maskSum level lanes) ::
    ((roundCoefficients (roundTables level lanes (weightsOf rc.epsilon) rc.epsilon)
        rc.alphas).map .scalar ++
      [.scalar (oodValue sw.oodPoint sw.betas folded.2 pad), .rows (sw.queries.map M)])))
  refine ⟨.scalar (maskSum level lanes) ::
    ((roundCoefficients (roundTables level lanes (weightsOf rc.epsilon) rc.epsilon)
        rc.alphas).map .scalar ++
      [.scalar (oodValue sw.oodPoint sw.betas folded.2 pad), .rows (sw.queries.map M)]) ++ new₂,
    ?_, fun m hm ↦ ?_⟩
  · rw [← List.append_assoc, ← hnew₂, iopRun_whirLevels_cons, iopRun_sumcheckRounds]
    dsimp only
    rw [iopRun_codeSwitch]
    dsimp only
    rw [← hrc, ← hsw, ← hfolded, ← hW₂]
    refine congrArg (fun s ↦ (Script.iopRun _ s).2.messages) ?_
    rw [RunState.mk.injEq]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · rw [whirOpenings_cons, List.tail_cons, List.length_append, List.length_singleton, ← hrc,
        ← hsw]
    · rw [whirOpenings_cons, ← hrc, ← hsw, nextRows_eq, List.append_assoc messages,
        List.cons_append]
  · rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact Message.entry_scalar_eq_zero.mpr hsum
      · rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
          exact Message.entry_scalar_eq_zero.mpr (hrounds c hc)
        · rcases List.mem_cons.mp hm with rfl | hm
          · exact Message.entry_scalar_eq_zero.mpr hood
          · obtain rfl := List.mem_singleton.mp hm
            refine Message.entry_rows_eq_zero.mpr fun row hrow k hk ↦ ?_
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hrow
            exact hrows x hx k hk
    · exact hzero₂ m hm

/-- In characteristic two, the lane disclosed for the mask lane `γ* F` is zero. -/
private theorem baseAnswer_map_eq_zero (gammaStar : E) (F : Array E) :
    ∀ c ∈ baseAnswer gammaStar (F.toList.map (gammaStar * ·)) F, c = 0 := by
  intro c hc
  rw [baseAnswer, List.zipWith_map_left, List.zipWith_self, List.mem_map] at hc
  obtain ⟨x, -, rfl⟩ := hc
  exact CharTwo.add_self_eq_zero _

private theorem getD_eq_zero_of_forall (l : List E) (h : ∀ c ∈ l, c = 0) (i : ℕ) :
    l.getD i 0 = 0 := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem _)
  · exact List.getD_eq_default _ _ (by omega)

/-- **Every level after the first absorbs a message of zero weight** (`LevelsAbsorb`), for levels
in a chain. -/
theorem levelsAbsorb : ∀ (levels : List Level) (level : Level), Chained (level :: levels) →
    level.maskLen = 2 → LevelsAbsorb level levels
  | [], level, hchain, hmask => by
    intro message W challenges words hW hdot _
    have hok : LevelOK level := hchain
    obtain ⟨rc, hrc⟩ : ∃ rc, rc = roundChallenges level challenges := ⟨_, rfl⟩
    obtain ⟨bc, hbc⟩ : ∃ bc, bc = baseChallenges level rc.rest := ⟨_, rfl⟩
    have halphas : rc.alphas.length = level.fold := by rw [hrc]; exact List.takeD_length _ _ _
    have hq := queryPositions_spec level.logDomain level.queries rc.rest.tail
    obtain ⟨randomness, hwf, hl, hlanesDot, hsum, hrounds, hleaf⟩ := exists_level_coins level hok
      hmask message W rc.epsilon rc.alphas halphas bc.queries (by rw [hbc]; exact hq.1)
      (by rw [hbc]; exact hq.2) hW hdot
    obtain ⟨lanes, hlanes⟩ : ∃ lanes, lanes = Prover.levelLanes level message randomness :=
      ⟨_, rfl⟩
    rw [← hlanes] at hl hlanesDot hsum hrounds hleaf
    obtain ⟨hs₁, hs₂, hWF, hFleaf⟩ := fold_step level hok.mask lanes _ hl
      (lanesShape_laneWeights level W) rc.epsilon rc.alphas halphas hlanesDot hsum hrounds
    obtain ⟨folded, hfolded⟩ : ∃ folded, folded =
        foldTables (roundTables level lanes (Prover.laneWeights level W) rc.epsilon) rc.alphas :=
      ⟨_, rfl⟩
    rw [← hfolded] at hs₁ hs₂ hWF hFleaf
    have hFlen : folded.2.toList.length = level.laneLen := by simp [hs₂]
    refine ⟨randomness, folded.2.toList.map (bc.gammaStar * ·), [], hwf, by simp [hFlen], trivial,
      fun messages ↦ ?_⟩
    rw [← hlanes]
    have hanswer := baseAnswer_map_eq_zero bc.gammaStar folded.2
    refine ⟨.scalar (maskSum level lanes) ::
      ((roundCoefficients (roundTables level lanes (Prover.laneWeights level W) rc.epsilon)
          rc.alphas).map .scalar ++
        .scalar (dot folded.1.toList (folded.2.toList.map (bc.gammaStar * ·))) ::
          ((baseAnswer bc.gammaStar (folded.2.toList.map (bc.gammaStar * ·)) folded.2).map
              .scalar ++
            (roundCoefficients (folded.1.extract 0 (2 ^ level.mainVars),
              ((baseAnswer bc.gammaStar (folded.2.toList.map (bc.gammaStar * ·)) folded.2).take
                (2 ^ level.mainVars)).toArray) bc.tail).map .scalar ++
            [.rows (bc.queries.map (Prover.encodeNext level lanes
              (folded.2.toList.map (bc.gammaStar * ·))))])), ?_, fun m hm ↦ ?_⟩
    · rw [iopRun_whirLevels_last, iopRun_sumcheckRounds]
      dsimp only
      rw [iopRun_baseCase]
      dsimp only
      rw [← hrc, ← hbc, ← hfolded, whirOpenings_last, ← hrc, ← hbc, nextRows_eq_last,
        List.append_assoc messages, List.cons_append]
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact Message.entry_scalar_eq_zero.mpr hsum
      · rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
          exact Message.entry_scalar_eq_zero.mpr (hrounds c hc)
        · rcases List.mem_cons.mp hm with rfl | hm
          · rw [Message.entry_scalar_eq_zero, dot_map_mul_right, hWF, mul_zero]
          · rcases List.mem_append.mp hm with hm | hm
            · rcases List.mem_append.mp hm with hm | hm
              · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
                exact Message.entry_scalar_eq_zero.mpr (hanswer c hc)
              · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
                refine Message.entry_scalar_eq_zero.mpr (roundCoefficients_zero _ _ _ (fun i ↦ ?_)
                  c hc)
                rw [LeanVM.Prover.getD_toList]
                exact getD_eq_zero_of_forall _
                  (fun c hc ↦ hanswer c (List.mem_of_mem_take hc)) i
            · obtain rfl := List.mem_singleton.mp hm
              refine Message.entry_rows_eq_zero.mpr fun row hrow k hk ↦ ?_
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hrow
              have hxdom : x < 2 ^ level.logDomain := by
                rw [hbc] at hx
                exact hq.2 x hx
              refine encodeNext_row_eq_zero level lanes _ x (fun lane hlane ↦ ?_) k hk
              rw [← leafEval_eq_getD_encode level lane hxdom]
              rcases List.mem_append.mp hlane with hlane | hlane
              · exact hleaf lane hlane x hx
              · split_ifs at hlane with hg
                · simp at hlane
                · obtain rfl := List.mem_singleton.mp hlane
                  rw [leafEval_map_mul level _ hFlen,
                    hFleaf x fun lane hlane ↦ hleaf lane hlane x hx, mul_zero]
  | next :: rest, level, hchain, hmask => by
    intro message W challenges words hW hdot hbeta
    obtain ⟨hok, hnextMask, hmain, hcarry, hrest⟩ := hchain
    have ih := levelsAbsorb rest next hrest hnextMask
    obtain ⟨rc, hrc⟩ : ∃ rc, rc = roundChallenges level challenges := ⟨_, rfl⟩
    obtain ⟨sw, hsw⟩ : ∃ sw, sw = switchChallenges level rc.rest := ⟨_, rfl⟩
    have halphas : rc.alphas.length = level.fold := by rw [hrc]; exact List.takeD_length _ _ _
    have hq := queryPositions_spec level.logDomain level.queries
      (rc.rest.drop (level.logLaneLen + level.padLen))
    obtain ⟨randomness, hwf, hl, hlanesDot, hsum, hrounds, hleaf⟩ := exists_level_coins level hok
      hmask message W rc.epsilon rc.alphas halphas sw.queries (by rw [hsw]; exact hq.1)
      (by rw [hsw]; exact hq.2) hW hdot
    subst hsw hrc
    obtain ⟨sr, coins, hsr, hcoins, hrun⟩ := cons_step level next rest hok hmain hcarry ih
      (Prover.levelLanes level message randomness) (fun _ ↦ Prover.laneWeights level W)
      (Prover.encodeNext level (Prover.levelLanes level message randomness) []) challenges words
      hl (lanesShape_laneWeights level W) hlanesDot hsum hrounds hleaf
      (by
        intro x hx
        have hxdom : x < 2 ^ level.logDomain := hq.2 x hx
        refine encodeNext_row_eq_zero level _ [] x fun lane hlane ↦ ?_
        rw [← leafEval_eq_getD_encode level lane hxdom]
        exact hleaf lane (by simpa using hlane) x hx)
      hbeta
    exact ⟨randomness, [], sr :: coins, hwf, by simp, ⟨hsr, hcoins⟩, fun messages ↦ hrun [] messages⟩

/-! ## The shift lemma -/

/-- **The shift lemma on levels in a chain**, the first with six mask cells and no aux cell and
not the last: against the answers of a stream of challenges in which every code switch has a
nonzero pad weight, words that vanish at the claims' points are sent with coins of the levels'
lengths that make every message zero. -/
theorem shift_of_chained {n : ℕ} (first next : Level) (rest : List Level)
    (hchain : Chained (first :: next :: rest)) (hmask : first.maskLen = 6)
    (haux : first.auxLen = 0) (hvars : first.fold + first.mainVars = n)
    (claims : List (List E × E)) (hpoints : ∀ claim ∈ claims, claim.1.length = n)
    (challenges : List E) (hbeta : NonzeroBetas (first :: next :: rest) challenges)
    (delta : Vector K (2 ^ n))
    (hdelta : ∀ claim ∈ claims, multilinearEval (delta.toList.map ofK) claim.1 = 0) :
    ∃ (randomness : Prover.LaneRandomness K) (coins : List Prover.SwitchRandomness),
      (⟨delta, randomness, coins⟩ : ProverInput n).WellFormed (first :: next :: rest) ∧
        iopTranscript (first :: next :: rest) claims
          (whirAnswers (first :: next :: rest) challenges) ⟨delta, randomness, coins⟩ = 0 := by
  obtain ⟨hok, hnextMask, hmain, hcarry, hrest⟩ := hchain
  have ih := levelsAbsorb rest next hrest hnextMask
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = roundChallenges first challenges := ⟨_, rfl⟩
  obtain ⟨sw, hsw⟩ : ∃ sw, sw = switchChallenges first rc.rest := ⟨_, rfl⟩
  have halphas : rc.alphas.length = first.fold := by rw [hrc]; exact List.takeD_length _ _ _
  have hq := queryPositions_spec first.logDomain first.queries
    (rc.rest.drop (first.logLaneLen + first.padLen))
  -- The weights of level `0` are the lane weights of the batch of `eq(point_j, ·)`.
  have hweights : Prover.inputWeights first claims = fun e ↦ Prover.laneWeights first
      ((List.range (2 ^ n)).map ((inputState claims e).denote first)) :=
    funext fun e ↦ Prover.inputWeights_eq claims e hpoints hvars
  obtain ⟨sigma, hsigma, hrounds⟩ := exists_sigma_rounds_zero_first first hmask delta.toArray
    (fun e ↦ (List.range (2 ^ n)).map ((inputState claims e).denote first)) rc.epsilon rc.alphas
    halphas
  obtain ⟨seeds, hlen, hseed, hleaf⟩ := exists_seeds_leaf_zero_first first hok.logLaneLen_le
    hok.logDomain_le delta.toArray sigma hsigma sw.queries
    ((by rw [hsw]; exact hq.1 : sw.queries.length ≤ first.queries).trans (Nat.le_succ _))
    (by rw [hsw]; exact hq.2)
  have hseeds : Mask.SeedShape first seeds := fun u hu ↦ by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hu)]
    exact hseed _ (List.getElem_mem _)
  obtain ⟨lanesK, hlanesK⟩ : ∃ lanesK, lanesK =
      Prover.levelLanes first delta.toArray ⟨seeds, sigma⟩ := ⟨_, rfl⟩
  have hlanesE : lanesK.map (·.map ofK) = Prover.levelLanes first (delta.toArray.map ofK)
      ⟨seeds.map (·.map ofK), sigma.map (·.map ofK)⟩ := by
    rw [hlanesK, Mask.levelLanes_map_ofK]
  have hl : LanesShape first (lanesK.map (·.map ofK)) := by
    rw [hlanesE]
    exact lanesShape_levelLanes first _ _ _ (seedShape_map_ofK hseeds) (sigmaShape_map_ofK hsigma)
  have hwords : (delta.toArray.map ofK).toList = delta.toList.map ofK := by
    rw [Array.toList_map]
    rfl
  have hdot : lanesDot first (Prover.inputWeights first claims rc.epsilon)
      (lanesK.map (·.map ofK)) = 0 := by
    rw [hweights, hlanesE, lanesDot_laneWeights first _ _ _ _ (seedShape_map_ofK hseeds)
        (sigmaShape_map_ofK hsigma) (by
          rw [List.length_map, List.length_range, haux, add_zero, ← pow_add, ← hvars,
            Nat.add_comm]),
      dot_eq_sum_range _ _ (2 ^ n) (Or.inl (by simp)), hwords]
    have hterm : ∀ t ∈ range (2 ^ n),
        ((List.range (2 ^ n)).map ((inputState claims rc.epsilon).denote first)).getD t 0 *
          (delta.toList.map ofK).getD t 0 =
        (inputState claims rc.epsilon).denote first t * (delta.toList.map ofK).getD t 0 :=
      fun t ht ↦ by rw [getD_map_range _ (mem_range.mp ht)]
    rw [sum_congr rfl hterm, sum_denote_inputState claims rc.epsilon hpoints hvars _ (by simp),
      weightedSum_congr _ _ (g := fun _ ↦ 0) fun claim hclaim ↦ hdelta claim hclaim,
      weightedSum_zero]
  subst hsw hrc
  obtain ⟨sr, coins, hsr, hcoins, hrun⟩ := cons_step first next rest hok hmain hcarry ih
    (lanesK.map (·.map ofK)) (Prover.inputWeights first claims)
    (Prover.encodeFirst first lanesK) challenges [] hl
    (by rw [hweights]; exact lanesShape_laneWeights first _) hdot
    (by rw [hlanesK]; exact (hrounds seeds hseeds).1)
    (by rw [hweights, hlanesK]; exact (hrounds seeds hseeds).2)
    (by
      intro lane hlane x hx
      obtain ⟨laneK, hlaneK, rfl⟩ := List.mem_map.mp hlane
      exact hleaf laneK (hlanesK ▸ hlaneK) x hx)
    (by
      intro x hx k hk
      have hxdom : x < 2 ^ first.logDomain := hq.2 x hx
      rw [encodeFirst_apply first lanesK hxdom, List.mem_map] at hk
      obtain ⟨laneK, hlaneK, rfl⟩ := hk
      have h0 := hleaf laneK (hlanesK ▸ hlaneK) x hx
      rw [leafEval] at h0
      rw [h0, E.c0_zero])
    hbeta
  refine ⟨⟨seeds, sigma⟩, sr :: coins, ⟨⟨hlen, hseed, hsigma.1, hsigma.2⟩, hsr, hcoins⟩, ?_⟩
  rw [iopTranscript_eq_zero_iff, iopMessages, iopRun_cons]
  obtain ⟨new, hnew, hzero⟩ := hrun [] []
  rw [← hlanesK, show (whirAnswers (first :: next :: rest) challenges).challenges = challenges
      from rfl, show (whirAnswers (first :: next :: rest) challenges).openings =
        whirOpenings ([] : List Word).length (first :: next :: rest) challenges from rfl,
    show [Prover.encodeFirst first lanesK] = [] ++ [Prover.encodeFirst first lanesK] from rfl,
    hnew]
  exact hzero

/-- **The shift lemma** (ZOOK Lemma 6.2 and Construction 11.1, the form the hybrids use,
`shift` of `Hybrids.lean`). At a valid shape, against the answers of a stream of challenges in
which every code switch has a nonzero pad weight, words that vanish at the three claimed points
are sent with coins of the levels' lengths that make every message zero. -/
theorem shift_proved {shape : Shape} (hvalid : shape.Valid) {levels : List Level}
    (hlevels : ladder shape.n shape.logInvRate = some levels) (claims : List (List E × E))
    (_hclaims : claims.length = 3) (hpoints : ∀ claim ∈ claims, claim.1.length = shape.n)
    (challenges : List E) (hbeta : NonzeroBetas levels challenges)
    (delta : Vector K (2 ^ shape.n))
    (hdelta : ∀ claim ∈ claims, multilinearEval (delta.toList.map ofK) claim.1 = 0) :
    ∃ (randomness : Prover.LaneRandomness K) (coins : List Prover.SwitchRandomness),
      (⟨delta, randomness, coins⟩ : ProverInput shape.n).WellFormed levels ∧
        iopTranscript levels claims (whirAnswers levels challenges) ⟨delta, randomness, coins⟩ =
          0 := by
  obtain ⟨levels', hlevels', hfacts⟩ := ladder_facts hvalid
  obtain rfl : levels' = levels := Option.some.inj (hlevels'.symm.trans hlevels)
  obtain ⟨first, next, rest, rfl⟩ : ∃ first next rest, levels' = first :: next :: rest := by
    have h3 := hfacts.three_le_length
    match levels', h3 with
    | first :: next :: rest, _ => exact ⟨first, next, rest, rfl⟩
  obtain ⟨-, -, hmask, haux, hvars⟩ := hfacts.first first (by simp)
  exact shift_of_chained first next rest hfacts.chained hmask haux
    (by rw [← hvars]; exact Nat.add_comm _ _) claims hpoints challenges hbeta delta hdelta

end LeanPcs.Zk

end
