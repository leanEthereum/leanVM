module

public import LeanVM.Pcs.Zk.Steps.History
import LeanVM.Pcs.Zk.Mask
import LeanVM.Prover.Mle

/-!
# The moves of the honest prover, in the order the levels fix

Against fixed answers, the honest prover of leanPCS asks its moves in an order that the levels
alone fix, for coins of the levels' lengths.

* `whirKinds`, `kinds_whirLevels`: the kinds of the moves of `whirLevels`, level by level
  (`roundKinds`, `switchKinds`, `baseKinds`). The only length that the lanes fix is that of the
  lane disclosed in the base case.
* `getD_whirOpenings_congr`: the opening that the verifier's program asks at a query move
  (`whirOpenings`) is read from the challenges of the sample moves before it.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open LeanPcs.Prover

/-! ## The kinds of the steps of a level -/

/-- The kinds of `k` fold rounds: two coefficients sent, then a challenge. -/
def foldKinds : Nat → List Kind
  | 0 => []
  | k + 1 => .send :: .send :: .sample :: foldKinds k

private theorem kinds_sumcheckBy (k : Nat) : ∀ (tables : Array E × Array E) (s : RunState),
    (sumcheckBy prodRound prodFold (List.replicate k none) tables).kinds s = foldKinds k := by
  induction k with
  | zero => intro tables s; rfl
  | succ k ih =>
    intro tables s
    have hw : (wire none (prodRound tables)).length = 2 := by simp [wire, length_prodRound]
    simp only [List.replicate_succ, sumcheckBy, kinds_bind', kinds_sendList, kinds_sampleE, ih,
      kinds_ret, List.append_nil, hw]
    rfl

/-- `k` fold rounds ask the moves `foldKinds k`. -/
theorem kinds_foldRoundsA (k : Nat) (w p : Array E) (s : RunState) :
    (foldRoundsA k w p).kinds s = foldKinds k := by
  rw [foldRoundsA, kinds_bind', kinds_sumcheckBy]
  exact List.append_nil _

/-- The kinds of steps 1 to 3 of a level: the mask sum, `ε`, and the fold rounds. -/
def roundKinds (level : Level) : List Kind := .send :: .sample :: foldKinds level.fold

/-- Steps 1 to 3 of a level ask the moves `roundKinds`. -/
theorem kinds_sumcheckRounds (level : Level) (lanes : List (List E))
    (weightsOf : E → List (List E)) (s : RunState) :
    (Prover.sumcheckRounds level lanes weightsOf).kinds s = roundKinds level := by
  simp only [Prover.sumcheckRounds, kinds_bind, kinds_sendE, kinds_sampleE, kinds_foldRoundsA]
  rfl

/-- The kinds of a code switch before its opening: the commitment, `oodPoint`, `β`, the
out-of-domain value, the proof of work, the query challenges and `λ`. -/
def switchKinds (level : Level) : List Kind :=
  .commit :: (List.replicate level.logLaneLen .sample ++ (List.replicate level.padLen .sample ++
    (.send :: (grindKinds Whir.queryGrindingBits ++
      (List.replicate (queryChunks level.logDomain level.queries level.queries) .sample ++
        [.sample])))))

/-- A code switch asks the moves `switchKinds`, then its opening. -/
theorem kinds_codeSwitch (level next : Level) (folded : Array E × Array E)
    (randomness : SwitchRandomness) (s : RunState) :
    (Prover.codeSwitch level next folded randomness).kinds s =
      switchKinds level ++ [.query, .rows] := by
  obtain ⟨weight, foldedLane⟩ := folded
  simp only [Prover.codeSwitch, kinds_bind, kinds_commitS, kinds_sampleN, kinds_sendE,
    kinds_grindBits, kinds_follow_sampleQueries, kinds_sampleE, kinds_queryS, kinds_pure,
    switchKinds, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]

/-- The kinds of the base case before its opening, with `n` cells in the disclosed lane: `μ*`,
`γ*`, the lane, the proof of work, the query challenges and the last rounds. -/
def baseKinds (level : Level) (n : Nat) : List Kind :=
  .send :: .sample :: (List.replicate n .send ++ (grindKinds Whir.queryGrindingBits ++
    (List.replicate (queryChunks level.logDomain level.queries level.queries) .sample ++
      foldKinds level.mainVars)))

/-- The base case asks the moves `baseKinds`, the disclosed lane as long as the shorter of the
mask lane and the folded lane, then its opening. -/
theorem kinds_baseCase (level : Level) (folded : Array E × Array E) (g : List E) (s : RunState) :
    (Prover.baseCase level folded g).kinds s =
      baseKinds level (min g.length folded.2.size) ++ [.query, .rows] := by
  obtain ⟨weight, foldedLane⟩ := folded
  simp only [Prover.baseCase, kinds_bind, kinds_sendE, kinds_sampleE, kinds_sendList,
    kinds_grindBits, kinds_follow_sampleQueries, kinds_foldRoundsA, kinds_discard, kinds_queryS,
    baseKinds, List.length_zipWith, Array.length_toList, List.append_assoc, List.cons_append,
    List.nil_append]

/-! ## The kinds of the levels -/

/-- **The kinds of the moves of the levels**, with `n` cells in the lane disclosed if the first
level is the last: each level's rounds, then its code switch and the next levels, or its base
case. The lane disclosed at a later last level has its `laneLen` cells. -/
def whirKinds : List Level → Nat → List Kind
  | [], _ => []
  | [level], n => (roundKinds level ++ baseKinds level n) ++ [.query, .rows]
  | level :: next :: rest, _ =>
    (roundKinds level ++ switchKinds level) ++
      .query :: .rows :: whirKinds (next :: rest) next.laneLen

/-- The folded lane after the folds at `alphas` has the size of the lane table over
`2^|alphas|`. -/
theorem size_foldTables_snd : ∀ (alphas : List E) (tables : Array E × Array E),
    (foldTables tables alphas).2.size = tables.2.size / 2 ^ alphas.length
  | [], tables => by simp [foldTables]
  | alpha :: alphas, tables => by
    rw [show foldTables tables (alpha :: alphas) = foldTables (prodFold tables alpha) alphas
      from rfl, size_foldTables_snd alphas (prodFold tables alpha)]
    simp only [prodFold, Mask.size_foldPairsA, List.length_cons, Nat.div_div_eq_div_mul,
      pow_succ']

/-- The lane table of the lanes of a level, for coins of its lengths, has `laneLen 2^(ℓ_i)`
cells. -/
private theorem size_cellMajor_switchLanes {level next : Level} {last : Bool}
    {randomness : SwitchRandomness} (h : randomness.WellFormed level next last)
    (foldedLane : Array E) :
    (cellMajor (switchLanes next foldedLane randomness)).size = next.laneLen * 2 ^ next.fold := by
  obtain ⟨-, ⟨hlen, hseed, hsigma, hcells⟩, -⟩ := h
  have hseeds : Mask.SeedShape next randomness.nextRandomness.seeds := fun u hu ↦ by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hu)]
    exact hseed _ (List.getElem_mem _)
  exact (Mask.cellMajor_spec next.fold next.laneLen _
    (Mask.length_levelLanes next _ randomness.nextRandomness.seeds
      randomness.nextRandomness.sigma)
    (Mask.levelLanes_lane_length next _ _ _ hseeds ⟨hsigma, hcells⟩)).1

/-- **The honest prover asks its moves in an order that the levels fix**: against fixed answers
and from any state, the moves of the levels on coins of their lengths have the kinds `whirKinds`,
with `n` the cells of the lane disclosed if the first level is the last. -/
theorem kinds_whirLevels : ∀ (levels : List Level) (coins : List SwitchRandomness)
    (lanes : List (List E)) (g : List E) (weightsOf : E → List (List E)) (n : Nat) (s : RunState),
    CoinsWellFormed levels coins →
      (∀ level, levels = [level] →
        min g.length ((cellMajor lanes).size / 2 ^ level.fold) = n) →
        (Prover.whirLevels levels coins lanes g weightsOf).kinds s = whirKinds levels n
  | [], _, _, _, _, _, s, _, _ => by rw [Prover.whirLevels, whirKinds, kinds_pure]
  | [level], coins, lanes, g, weightsOf, n, s, _, hn => by
    rw [Prover.whirLevels, kinds_bind, kinds_sumcheckRounds, kinds_baseCase, iopRun_sumcheckRounds]
    simp only [size_foldTables_snd, roundTables, roundChallenges, List.takeD_length]
    rw [hn level rfl, whirKinds, List.append_assoc]
  | _ :: _ :: _, [], _, _, _, _, _, hwf, _ => hwf.elim
  | level :: next :: rest, randomness :: coins, lanes, g, weightsOf, n, s, hwf, _ => by
    obtain ⟨hr, hcoins⟩ := hwf
    rw [Prover.whirLevels, kinds_bind, kinds_bind, kinds_sumcheckRounds, kinds_codeSwitch]
    simp only [iopRun_codeSwitch]
    rw [kinds_whirLevels (next :: rest) coins _ _ _ next.laneLen _ hcoins, whirKinds]
    · simp only [List.append_assoc, List.cons_append, List.nil_append]
    · intro lvl hl
      obtain ⟨rfl, rfl⟩ := List.cons.inj hl
      have hmask : randomness.baseCaseMask.length = next.laneLen := hr.2.2
      rw [hmask, size_cellMajor_switchLanes hr, Nat.mul_div_cancel _ (Nat.two_pow_pos _),
        Nat.min_self]

/-! ## The challenges an opening is read from -/

/-- `k` fold rounds sample `k` challenges. -/
theorem count_sample_foldKinds (k : Nat) : (foldKinds k).count .sample = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [foldKinds, ih]

/-- Fold rounds ask no opening. -/
theorem count_query_foldKinds (k : Nat) : (foldKinds k).count .query = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [foldKinds, ih]

/-- A proof of work samples no challenge. -/
theorem count_sample_grindKinds (bits : Nat) : (grindKinds bits).count .sample = 0 := by
  unfold grindKinds
  split <;> decide

/-- A proof of work asks no opening. -/
theorem count_query_grindKinds (bits : Nat) : (grindKinds bits).count .query = 0 := by
  unfold grindKinds
  split <;> decide

/-- The number of challenges of a level before the last, up to its opening. -/
theorem count_sample_switch (level : Level) :
    (roundKinds level ++ switchKinds level).count .sample =
      level.fold + 1 + (level.logLaneLen + level.padLen) +
        (queryChunks level.logDomain level.queries level.queries + 1) := by
  simp [roundKinds, switchKinds, List.count_append, count_sample_foldKinds,
    count_sample_grindKinds]
  omega

/-- A level before the last asks no opening before that of its code switch. -/
theorem query_notMem_switch (level : Level) :
    Kind.query ∉ roundKinds level ++ switchKinds level := by
  refine List.count_eq_zero.mp ?_
  simp [roundKinds, switchKinds, List.count_append, List.count_replicate,
    count_query_foldKinds, count_query_grindKinds]

/-- The number of challenges of the last level, up to its opening. -/
theorem count_sample_base (level : Level) (n : Nat) :
    (roundKinds level ++ baseKinds level n).count .sample =
      level.fold + 2 + queryChunks level.logDomain level.queries level.queries +
        level.mainVars := by
  simp [roundKinds, baseKinds, List.count_append, List.count_replicate,
    count_sample_foldKinds, count_sample_grindKinds]
  omega

/-- The last level asks no opening before that of its base case. -/
theorem query_notMem_base (level : Level) (n : Nat) :
    Kind.query ∉ roundKinds level ++ baseKinds level n := by
  refine List.count_eq_zero.mp ?_
  simp [roundKinds, baseKinds, List.count_append, List.count_replicate,
    count_query_foldKinds, count_query_grindKinds]

/-- The loop of `queryPositions` leaves the challenges after those it reads. -/
theorem queryPositionsAux_snd (depth : Nat) : ∀ (fuel remaining : Nat) (cs : List E),
    (queryPositionsAux depth fuel remaining cs).2 = cs.drop (queryChunks depth fuel remaining)
  | 0, _, _ => rfl
  | fuel + 1, remaining, cs => by
    by_cases h : remaining = 0
    · simp [queryPositionsAux, queryChunks, h]
    · simp only [queryPositionsAux, queryChunks, h, ↓reduceIte]
      rw [queryPositionsAux_snd depth fuel _ cs.tail]
      cases cs <;> simp

/-- The positions of the loop of `queryPositions` are read from its first challenges. -/
theorem queryPositionsAux_fst_congr (depth : Nat) : ∀ (fuel remaining : Nat) {cs cs' : List E},
    cs.takeD (queryChunks depth fuel remaining) 0 =
        cs'.takeD (queryChunks depth fuel remaining) 0 →
      (queryPositionsAux depth fuel remaining cs).1 = (queryPositionsAux depth fuel remaining cs').1
  | 0, _, _, _, _ => rfl
  | fuel + 1, remaining, cs, cs', h => by
    by_cases hr : remaining = 0
    · simp [queryPositionsAux, hr]
    · simp only [queryChunks, hr, ↓reduceIte] at h
      have h' : cs.headD 0 ::
            cs.tail.takeD (queryChunks depth fuel (remaining - min (192 / depth) remaining)) 0 =
          cs'.headD 0 ::
            cs'.tail.takeD (queryChunks depth fuel (remaining - min (192 / depth) remaining)) 0 :=
        h
      simp only [queryPositionsAux, hr, ↓reduceIte]
      rw [(List.cons.inj h').1, queryPositionsAux_fst_congr depth fuel _ (List.cons.inj h').2]

/-- The challenges left after the code switch of a level are those after its sample moves. -/
theorem switchChallenges_rest_count (level : Level) (cs : List E) :
    (switchChallenges level (roundChallenges level cs).rest).rest =
      cs.drop ((roundKinds level ++ switchKinds level).count .sample) := by
  rw [count_sample_switch]
  simp only [switchChallenges, roundChallenges, queryPositions, queryPositionsAux_snd,
    ← List.drop_one, List.drop_drop]
  exact congrArg (fun k ↦ List.drop k cs) (by omega)

/-- The query positions of the code switch of a level are read from the challenges of its sample
moves. -/
theorem switchChallenges_queries_congr (level : Level) {cs cs' : List E}
    (h : cs.takeD ((roundKinds level ++ switchKinds level).count .sample) 0 =
      cs'.takeD ((roundKinds level ++ switchKinds level).count .sample) 0) :
    (switchChallenges level (roundChallenges level cs).rest).queries =
      (switchChallenges level (roundChallenges level cs').rest).queries := by
  rw [count_sample_switch] at h
  have h' := takeD_drop_congr (level.fold + 1 + (level.logLaneLen + level.padLen))
    (k := queryChunks level.logDomain level.queries level.queries)
    (takeD_congr_of_le (by omega) h)
  have e : ∀ t : List E, (t.tail.drop level.fold).drop (level.logLaneLen + level.padLen) =
      t.drop (level.fold + 1 + (level.logLaneLen + level.padLen)) := fun t ↦ by
    simp only [← List.drop_one, List.drop_drop]
    exact congrArg (fun k ↦ List.drop k t) (by omega)
  simp only [switchChallenges, roundChallenges, queryPositions, e]
  exact queryPositionsAux_fst_congr _ _ _ h'

/-- The query positions of the base case of a level are read from the challenges of its sample
moves. -/
theorem baseChallenges_queries_congr (level : Level) (n : Nat) {cs cs' : List E}
    (h : cs.takeD ((roundKinds level ++ baseKinds level n).count .sample) 0 =
      cs'.takeD ((roundKinds level ++ baseKinds level n).count .sample) 0) :
    (baseChallenges level (roundChallenges level cs).rest).queries =
      (baseChallenges level (roundChallenges level cs').rest).queries := by
  rw [count_sample_base] at h
  have h' := takeD_drop_congr (level.fold + 2)
    (k := queryChunks level.logDomain level.queries level.queries)
    (takeD_congr_of_le (by omega) h)
  have e : ∀ t : List E, (t.tail.drop level.fold).tail = t.drop (level.fold + 2) := fun t ↦ by
    simp only [← List.drop_one, List.drop_drop]
    exact congrArg (fun k ↦ List.drop k t) (by omega)
  simp only [baseChallenges, roundChallenges, queryPositions, e]
  exact queryPositionsAux_fst_congr _ _ _ h'

/-- A list cut at a query move, with no query move before the cut `A`, is cut there or later. -/
theorem split_query {A B p q : List Kind} (hA : Kind.query ∉ A)
    (h : A ++ .query :: B = p ++ .query :: q) :
    (p = A ∧ q = B) ∨ ∃ p', p = A ++ .query :: p' ∧ B = p' ++ .query :: q := by
  induction A generalizing p with
  | nil =>
    cases p with
    | nil => exact .inl ⟨rfl, (List.cons.inj h).2.symm⟩
    | cons x p =>
      obtain ⟨rfl, hB⟩ := List.cons.inj h
      exact .inr ⟨p, rfl, hB⟩
  | cons a A ih =>
    cases p with
    | nil => exact absurd (List.cons.inj h).1 (fun e ↦ hA (e ▸ List.mem_cons_self))
    | cons x p =>
      obtain ⟨rfl, ht⟩ := List.cons.inj h
      rcases ih (fun hm ↦ hA (List.mem_cons_of_mem _ hm)) ht with
        ⟨rfl, rfl⟩ | ⟨p', rfl, hB⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨p', rfl, hB⟩

/-- **The opening at a query move is read from the challenges before it.** Cut the moves of the
levels at a query move: the opening that the verifier's program asks there (`whirOpenings`) is
the same on two streams of challenges with the same challenges at the sample moves before the
cut. -/
theorem getD_whirOpenings_congr : ∀ (levels : List Level) (n index : Nat) (p q : List Kind),
    whirKinds levels n = p ++ .query :: q → ∀ cs cs' : List E,
      cs.takeD (p.count .sample) 0 = cs'.takeD (p.count .sample) 0 →
        (whirOpenings index levels cs).getD (p.count .query) (0, []) =
          (whirOpenings index levels cs').getD (p.count .query) (0, [])
  | [], _, _, p, _, h, _, _, _ => by cases p <;> simp [whirKinds] at h
  | [level], n, index, p, q, h, cs, cs', hcs => by
    rw [whirKinds] at h
    rcases split_query (query_notMem_base level n) h with ⟨rfl, -⟩ | ⟨p', -, h'⟩
    · rw [List.count_eq_zero.mpr (query_notMem_base level n), whirOpenings_last,
        whirOpenings_last, baseChallenges_queries_congr level n hcs]
    · cases p' <;> simp at h'
  | level :: next :: rest, n, index, p, q, h, cs, cs', hcs => by
    rw [whirKinds] at h
    rcases split_query (query_notMem_switch level) h with ⟨rfl, -⟩ | ⟨p', rfl, h'⟩
    · rw [List.count_eq_zero.mpr (query_notMem_switch level), whirOpenings_cons,
        whirOpenings_cons, List.getD_cons_zero, List.getD_cons_zero,
        switchChallenges_queries_congr level hcs]
    · cases p' with
      | nil => simp at h'
      | cons x p'' =>
        obtain ⟨rfl, h''⟩ := List.cons.inj h'
        have hq : ∀ A : List Kind, A.count .query = 0 →
            (A ++ .query :: .rows :: p'').count .query = p''.count .query + 1 := fun A hA ↦ by
          simp [List.count_append, hA]
        have hs : ∀ A : List Kind, (A ++ .query :: .rows :: p'').count .sample =
            A.count .sample + p''.count .sample := fun A ↦ by
          simp [List.count_append]
        rw [hs] at hcs
        rw [hq _ (List.count_eq_zero.mpr (query_notMem_switch level)), whirOpenings_cons,
          whirOpenings_cons, List.getD_cons_succ, List.getD_cons_succ, switchChallenges_rest_count,
          switchChallenges_rest_count]
        exact getD_whirOpenings_congr (next :: rest) next.laneLen (index + 1) p'' q h'' _ _
          (takeD_drop_congr _ hcs)

end LeanPcs.Zk

end
