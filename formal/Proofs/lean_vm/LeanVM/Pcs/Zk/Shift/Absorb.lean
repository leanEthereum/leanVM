module

public import LeanVM.Pcs.Zk.Shift.Level
public import LeanVM.Pcs.Zk.Seeds
public import LeanVM.Pcs.Zk.Linear
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FieldSimp

/-!
# The coins of a level absorb a change of its message

For any message of a level of leanPCS and any challenges, some coins of the level make the level
silent (design of ZOOK Lemma 6.2 and Construction 11.1):

* **The masks absorb the rounds** (`exists_sigma_rounds_zero`, at level `0` with coefficients in
  `K`: `exists_sigma_rounds_zero_first`): some mask coefficients make the mask sum and every
  coefficient of the rounds zero, whatever the seeds. The rounds do not read the seeds, and the
  masks reach every value of the messages (`Mask.exists_mask_shift`).
* **The seeds absorb the opened rows** (`exists_seeds_leaf_zero`, `exists_seeds_leaf_zero_first`):
  some seeds make every lane polynomial zero at the opened leaves, at most `ω_i + 1` of them
  (`exists_seeds_encode_eq`).
* **The pad absorbs the out-of-domain value** (`exists_pad_ood_zero`), if a pad weight is not
  zero.

`sendsWith_sumcheckRounds_eq` reads the scalars of a level's rounds on fixed challenges
(`Mask.sendsWith`) as the messages of the run against fixed answers (`maskSum`,
`roundCoefficients`).
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Prover Finset

/-! ## The two readings of a level's rounds -/

private theorem sendsWith_sumcheckBy_eq : ∀ (alphas : List E) (tables : Array E × Array E),
    Mask.sendsWith (sumcheckBy prodRound prodFold (List.replicate alphas.length none) tables)
        alphas = roundCoefficients tables alphas
  | [], _ => rfl
  | alpha :: alphas, tables => by
    rw [List.length_cons, List.replicate_succ, Mask.sendsWith_sumcheckBy_cons,
      sendsWith_sumcheckBy_eq alphas]
    rfl

/-- **The scalars of a level's rounds on fixed challenges** `ε` and `α` are the mask sum and the
coefficients of the rounds. -/
theorem sendsWith_sumcheckRounds_eq (level : Level) (lanes : List (List E))
    (weightsOf : E → List (List E)) (epsilon : E) (alphas : List E)
    (halphas : alphas.length = level.fold) :
    Mask.sendsWith (Prover.sumcheckRounds level lanes weightsOf) (epsilon :: alphas) =
      maskSum level lanes ::
        roundCoefficients (roundTables level lanes (weightsOf epsilon) epsilon) alphas := by
  rw [Mask.sumcheckRounds_unfold, foldRoundsA, Mask.sendsWith_bind_ret, ← halphas,
    sendsWith_sumcheckBy_eq]
  rfl

/-! ## The masks absorb the rounds -/

/-- In characteristic two, a list added to itself is zero. -/
private theorem zipWith_add_self_eq_zero (T : List E) :
    ∀ c ∈ List.zipWith (· + ·) T T, c = 0 := by
  intro c hc
  rw [List.zipWith_self, List.mem_map] at hc
  obtain ⟨x, -, rfl⟩ := hc
  exact CharTwo.add_self_eq_zero x

/-- Zero seeds of a level's lengths. -/
private theorem seedShape_replicate {A : Type} [Zero A] (level : Level) :
    Mask.SeedShape level
      (List.replicate (2 ^ level.fold) (List.replicate level.seedLen (0 : A))) := fun u hu ↦ by
  rw [List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_replicate,
    List.length_replicate]

/-- **The masks of a level absorb its rounds.** For any message, claim weights and challenges
`ε`, `α` of a level with two mask cells, some mask coefficients in `E` make the mask sum and
every coefficient of the rounds zero, whatever the seeds. -/
theorem exists_sigma_rounds_zero (level : Level) (hmask : level.maskLen = 2) (message : Array E)
    (claimWeight : E → List E) (epsilon : E) (alphas : List E)
    (halphas : alphas.length = level.fold) :
    ∃ sigma : List (List E), Mask.SigmaShape level sigma ∧
      ∀ seeds : List (List E), Mask.SeedShape level seeds →
        maskSum level (Prover.levelLanes level message ⟨seeds, sigma⟩) = 0 ∧
        ∀ c ∈ roundCoefficients
            (roundTables level (Prover.levelLanes level message ⟨seeds, sigma⟩)
              (Prover.laneWeights level (claimWeight epsilon)) epsilon) alphas, c = 0 := by
  have hzero := Mask.zeroSigma_shape (A := E) level
  obtain ⟨delta, hdelta, hshift⟩ := Mask.exists_mask_shift level hmask alphas halphas
    (Mask.sendsWith (Prover.sumcheckRounds level
        (Prover.levelLanes level message ⟨List.replicate (2 ^ level.fold)
          (List.replicate level.seedLen 0), Mask.zeroSigma level⟩)
        fun e ↦ Prover.laneWeights level (claimWeight e)) (epsilon :: alphas))
    (by
      rw [sendsWith_sumcheckRounds_eq _ _ _ _ _ halphas, List.length_cons,
        length_roundCoefficients, halphas])
  refine ⟨Mask.addSigma (Mask.zeroSigma level) delta,
    Mask.addSigma_shape level _ _ hzero hdelta, fun seeds hseeds ↦ ?_⟩
  have h := hshift message seeds (Mask.zeroSigma level) hseeds hzero claimWeight epsilon
  rw [Mask.sendsWith_sumcheckRounds_seeds level (Or.inl hmask) message seeds
      (List.replicate (2 ^ level.fold) (List.replicate level.seedLen 0)) _ hseeds
      (seedShape_replicate level) hzero claimWeight epsilon alphas halphas,
    sendsWith_sumcheckRounds_eq _ _ _ _ _ halphas] at h
  have hall := zipWith_add_self_eq_zero (Mask.sendsWith (Prover.sumcheckRounds level
    (Prover.levelLanes level message ⟨List.replicate (2 ^ level.fold)
      (List.replicate level.seedLen 0), Mask.zeroSigma level⟩)
    fun e ↦ Prover.laneWeights level (claimWeight e)) (epsilon :: alphas))
  rw [← h] at hall
  exact ⟨hall _ List.mem_cons_self, fun c hc ↦ hall c (List.mem_cons_of_mem _ hc)⟩

/-- Seeds of `K` read in `E` keep the level's lengths. -/
theorem seedShape_map_ofK {level : Level} {seeds : List (List K)}
    (h : Mask.SeedShape level seeds) : Mask.SeedShape level (seeds.map (·.map ofK)) :=
  fun u hu ↦ by rw [Mask.getD_map_list, List.length_map, h u hu]

/-- Mask coefficients of `K` read in `E` keep the level's lengths. -/
theorem sigmaShape_map_ofK {level : Level} {sigma : List (List K)}
    (h : Mask.SigmaShape level sigma) : Mask.SigmaShape level (sigma.map (·.map ofK)) :=
  ⟨by rw [List.length_map, h.1], fun s hs ↦ by
    obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
    rw [List.length_map, h.2 _ hs']⟩

/-- **The masks of level `0` absorb its rounds**, with mask coefficients in `K`: as
`exists_sigma_rounds_zero`, on the lanes of a message in `K` read in `E`. -/
theorem exists_sigma_rounds_zero_first (level : Level) (hmask : level.maskLen = 6)
    (message : Array K) (claimWeight : E → List E) (epsilon : E) (alphas : List E)
    (halphas : alphas.length = level.fold) :
    ∃ sigma : List (List K), Mask.SigmaShape level sigma ∧
      ∀ seeds : List (List K), Mask.SeedShape level seeds →
        maskSum level ((Prover.levelLanes level message ⟨seeds, sigma⟩).map (·.map ofK)) = 0 ∧
        ∀ c ∈ roundCoefficients
            (roundTables level ((Prover.levelLanes level message ⟨seeds, sigma⟩).map (·.map ofK))
              (Prover.laneWeights level (claimWeight epsilon)) epsilon) alphas, c = 0 := by
  have hzero := Mask.zeroSigma_shape (A := K) level
  obtain ⟨delta, hdelta, hshift⟩ := Mask.exists_mask_shift_first level hmask alphas halphas
    (Mask.sendsWith (Prover.sumcheckRounds level
        ((Prover.levelLanes level message ⟨List.replicate (2 ^ level.fold)
          (List.replicate level.seedLen 0), Mask.zeroSigma level⟩).map (·.map ofK))
        fun e ↦ Prover.laneWeights level (claimWeight e)) (epsilon :: alphas))
    (by
      rw [sendsWith_sumcheckRounds_eq _ _ _ _ _ halphas, List.length_cons,
        length_roundCoefficients, halphas])
  refine ⟨Mask.addSigma (Mask.zeroSigma level) delta,
    Mask.addSigma_shape level _ _ hzero hdelta, fun seeds hseeds ↦ ?_⟩
  have h := hshift message seeds (Mask.zeroSigma level) hseeds hzero claimWeight epsilon
  have hseedsFree : Mask.sendsWith (Prover.sumcheckRounds level
        ((Prover.levelLanes level message ⟨seeds, Mask.zeroSigma level⟩).map (·.map ofK))
        fun e ↦ Prover.laneWeights level (claimWeight e)) (epsilon :: alphas) =
      Mask.sendsWith (Prover.sumcheckRounds level
        ((Prover.levelLanes level message ⟨List.replicate (2 ^ level.fold)
          (List.replicate level.seedLen 0), Mask.zeroSigma level⟩).map (·.map ofK))
        fun e ↦ Prover.laneWeights level (claimWeight e)) (epsilon :: alphas) := by
    rw [Mask.levelLanes_map_ofK, Mask.levelLanes_map_ofK]
    exact Mask.sendsWith_sumcheckRounds_seeds level (Or.inr hmask) _ _ _ _
      (seedShape_map_ofK hseeds) (seedShape_map_ofK (seedShape_replicate level))
      (sigmaShape_map_ofK hzero) claimWeight epsilon alphas halphas
  rw [hseedsFree, sendsWith_sumcheckRounds_eq _ _ _ _ _ halphas] at h
  have hall := zipWith_add_self_eq_zero (Mask.sendsWith (Prover.sumcheckRounds level
    ((Prover.levelLanes level message ⟨List.replicate (2 ^ level.fold)
      (List.replicate level.seedLen 0), Mask.zeroSigma level⟩).map (·.map ofK))
    fun e ↦ Prover.laneWeights level (claimWeight e)) (epsilon :: alphas))
  rw [← h] at hall
  exact ⟨hall _ List.mem_cons_self, fun c hc ↦ hall c (List.mem_cons_of_mem _ hc)⟩

/-! ## The seeds absorb the opened rows -/

/-- The cells of lane `u` of a level other than its seeds. -/
def laneRest {A : Type} [Zero A] [Add A] (level : Level) (message : Array A)
    (sigma : List (List A)) (u : ℕ) : LaneRest A :=
  ⟨(List.range (2 ^ level.mainVars)).map fun row ↦ message.getD (level.messageIndex u row) 0,
    Prover.laneMask level.fold u sigma,
    (List.range level.auxLen).map fun h ↦
      message.getD (level.messageIndex u (2 ^ level.mainVars + h)) 0⟩

/-- Lane `u` of a level whose seeds are given lane by lane. -/
private theorem getD_levelLanes_ofFn {A : Type} [Zero A] [Add A] (level : Level)
    (message : Array A) (sigma : List (List A)) (r : ℕ → Fin level.seedLen → A) {u : ℕ}
    (hu : u < 2 ^ level.fold) :
    (Prover.levelLanes level message
        ⟨(List.range (2 ^ level.fold)).map fun u ↦ List.ofFn (r u), sigma⟩).getD u [] =
      (laneRest level message sigma u).lane (r u) := by
  rw [Prover.levelLanes, Prover.messageLanes, List.getD_eq_getElem _ _ (by simpa using hu),
    List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ (by simpa using hu),
    List.getElem_map, List.getElem_range]
  simp only [laneRest, LaneRest.lane, List.append_assoc]

/-- A lane of a level is one of its `2^(ℓ_i)` lanes. -/
private theorem exists_getD_of_mem {A : Type} [Zero A] [Add A] (level : Level)
    (message : Array A) (randomness : Prover.LaneRandomness A) {lane : List A}
    (h : lane ∈ Prover.levelLanes level message randomness) :
    ∃ u < 2 ^ level.fold, (Prover.levelLanes level message randomness).getD u [] = lane := by
  obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem h
  have hlen : (Prover.levelLanes level message randomness).length = 2 ^ level.fold := by
    simp [Prover.levelLanes, Prover.messageLanes]
  exact ⟨u, hlen ▸ hu, List.getD_eq_getElem _ _ hu⟩

/-- The lane polynomial at a leaf of the domain is the codeword there. -/
theorem leafEval_eq_getD_encode (level : Level) (lane : List E) {x : ℕ}
    (hx : x < 2 ^ level.logDomain) :
    leafEval level lane x = (Prover.encode level lane).getD x 0 := by
  rw [getD_encode, ite_eq_left hx, leafEval]

/-- **The seeds of a level absorb its opened rows.** For any message and mask coefficients in
`E` and at most `ω_i + 1` leaves of the domain, some seeds make every lane polynomial zero at
those leaves. -/
theorem exists_seeds_leaf_zero (level : Level) (hlog : level.logLaneLen ≤ 64)
    (hdom : level.logDomain ≤ 64) (message : Array E) (sigma : List (List E))
    (hsigma : Mask.SigmaShape level sigma) (positions : List ℕ)
    (hcount : positions.length ≤ level.seedLen)
    (hpos : ∀ x ∈ positions, x < 2 ^ level.logDomain) :
    ∃ seeds : List (List E), seeds.length = 2 ^ level.fold ∧
      (∀ seed ∈ seeds, seed.length = level.seedLen) ∧
      ∀ lane ∈ Prover.levelLanes level message ⟨seeds, sigma⟩, ∀ x ∈ positions,
        leafEval level lane x = 0 := by
  classical
  have hex : ∀ u, ∃ r : Fin level.seedLen → E, u < 2 ^ level.fold → ∀ a ∈ positions.toFinset,
      (Prover.encode level ((laneRest level message sigma u).lane r)).getD a 0 = 0 := by
    intro u
    by_cases hu : u < 2 ^ level.fold
    · obtain ⟨r, hr⟩ := exists_seeds_encode_eq level hlog hdom
        (rest := laneRest level message sigma u)
        ⟨by simp [laneRest],
          (Mask.laneMask_spec level.fold u hu sigma level.maskLen hsigma.length_getD).1,
          by simp [laneRest]⟩
        (S := positions.toFinset) ((List.toFinset_card_le _).trans hcount)
        (fun a ha ↦ hpos a (List.mem_toFinset.mp ha)) fun _ ↦ 0
      exact ⟨r, fun _ ↦ hr⟩
    · exact ⟨fun _ ↦ 0, fun h ↦ absurd h hu⟩
  choose r hr using hex
  refine ⟨(List.range (2 ^ level.fold)).map fun u ↦ List.ofFn (r u), by simp, fun seed hs ↦ ?_,
    fun lane hlane x hx ↦ ?_⟩
  · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hs
    simp
  · obtain ⟨u, hu, rfl⟩ := exists_getD_of_mem level message _ hlane
    rw [getD_levelLanes_ofFn level message sigma r hu, leafEval_eq_getD_encode level _ (hpos x hx)]
    exact hr u hu x (List.mem_toFinset.mpr hx)

/-- **The seeds of level `0` absorb its opened rows**, with seeds in `K`: as
`exists_seeds_leaf_zero`, on the lanes of a message in `K` read in `E`. -/
theorem exists_seeds_leaf_zero_first (level : Level) (hlog : level.logLaneLen ≤ 64)
    (hdom : level.logDomain ≤ 64) (message : Array K) (sigma : List (List K))
    (hsigma : Mask.SigmaShape level sigma) (positions : List ℕ)
    (hcount : positions.length ≤ level.seedLen)
    (hpos : ∀ x ∈ positions, x < 2 ^ level.logDomain) :
    ∃ seeds : List (List K), seeds.length = 2 ^ level.fold ∧
      (∀ seed ∈ seeds, seed.length = level.seedLen) ∧
      ∀ lane ∈ Prover.levelLanes level message ⟨seeds, sigma⟩, ∀ x ∈ positions,
        leafEval level (lane.map ofK) x = 0 := by
  classical
  have hmaskLen : ∀ u < 2 ^ level.fold,
      (Prover.laneMask level.fold u sigma).length = level.maskLen := fun u hu ↦ by
    rw [← List.length_map (f := ofK), Mask.laneMask_map_ofK]
    exact (Mask.laneMask_spec level.fold u hu _ level.maskLen
      (sigmaShape_map_ofK hsigma).length_getD).1
  have hex : ∀ u, ∃ r : Fin level.seedLen → K, u < 2 ^ level.fold → ∀ a ∈ positions.toFinset,
      (Prover.encode level (((laneRest level message sigma u).lane r).map ofK)).getD a 0 =
        0 := by
    intro u
    by_cases hu : u < 2 ^ level.fold
    · obtain ⟨r, hr⟩ := exists_seeds_encode_eq_ofK level hlog hdom
        (rest := laneRest level message sigma u)
        ⟨by simp [laneRest], hmaskLen u hu, by simp [laneRest]⟩
        (S := positions.toFinset) ((List.toFinset_card_le _).trans hcount)
        (fun a ha ↦ hpos a (List.mem_toFinset.mp ha)) fun _ ↦ 0
      exact ⟨r, fun _ a ha ↦ (hr a ha).trans (map_zero ofKHom)⟩
    · exact ⟨fun _ ↦ 0, fun h ↦ absurd h hu⟩
  choose r hr using hex
  refine ⟨(List.range (2 ^ level.fold)).map fun u ↦ List.ofFn (r u), by simp, fun seed hs ↦ ?_,
    fun lane hlane x hx ↦ ?_⟩
  · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hs
    simp
  · obtain ⟨u, hu, rfl⟩ := exists_getD_of_mem level message _ hlane
    rw [getD_levelLanes_ofFn level message sigma r hu, leafEval_eq_getD_encode level _ (hpos x hx)]
    exact hr u hu x (List.mem_toFinset.mpr hx)

/-! ## The pad absorbs the out-of-domain value -/

/-- **The pad absorbs the out-of-domain value**: if a pad weight is not zero, some pad of the
length of the pad weights makes the out-of-domain value of a code switch zero. -/
theorem exists_pad_ood_zero (oodPoint betas : List E) (F : Array E)
    (hbeta : ∃ beta ∈ betas, beta ≠ 0) :
    ∃ pad : List E, pad.length = betas.length ∧ oodValue oodPoint betas F pad = 0 := by
  obtain ⟨beta, hmem, hne⟩ := hbeta
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
  refine ⟨(List.range betas.length).map fun i ↦
    if j = i then dot (eqKernel oodPoint) F.toList / betas[j] else 0, by simp, ?_⟩
  have hdot : dot betas ((List.range betas.length).map fun i ↦
      if j = i then dot (eqKernel oodPoint) F.toList / betas[j] else 0) =
      dot (eqKernel oodPoint) F.toList := by
    rw [dot_eq_sum_range _ _ betas.length (Or.inl le_rfl)]
    have hterm : ∀ i ∈ range betas.length, betas.getD i 0 *
        ((List.range betas.length).map fun i ↦
          if j = i then dot (eqKernel oodPoint) F.toList / betas[j] else 0).getD i 0 =
        if j = i then betas.getD i 0 * (dot (eqKernel oodPoint) F.toList / betas[j]) else 0 :=
      fun i hi ↦ by
        rw [getD_map_range _ (mem_range.mp hi)]
        split_ifs <;> simp
    rw [sum_congr rfl hterm, sum_ite_eq, ite_eq_left (mem_range.mpr hj),
      List.getD_eq_getElem _ _ hj]
    field_simp
  rw [oodValue, hdot]
  exact CharTwo.add_self_eq_zero _

end LeanPcs

end
