module

public import LeanVM.Pcs.Complete.Levels
public import LeanVM.Pcs.Calls
public import LeanVM.Pcs.Zk.Linear

/-!
# Perfect completeness of the leanPCS opening

`follows_verifyWhir`: on a valid shape, the honest prover's program of the opening
(`LeanPcs.Prover.proveWhir`) follows the verifier's (`verifyWhir`) from the commitment of level
`0`, for every set of claims that hold of the words and every coins of the shapes the honest
prover draws (`LaneRandomness.Fits`, `CoinsFit`). Every round polynomial, every out-of-domain value,
every opening (the completed leaves at the last level, `P_answer(x) = P_g(x) + γ* P_F(x)`) and the
terminal check pass, whatever the challenges.
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanPcs.Prover (LaneRandomness SwitchRandomness levelLanes encodeFirst proveWhir laneWeights
  inputWeights messageLanes laneMask)
open Finset

/-! ## Level `0` -/

theorem laneMask_map_ofK (fold u : Nat) (sigma : List (List K)) :
    (laneMask fold u sigma).map ofK =
      laneMask fold u (sigma.map (·.map ofK)) := by
  have hget : ∀ t, (sigma.map (·.map ofK)).getD t [] = (sigma.getD t []).map ofK := by
    intro t
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases sigma[t]? <;> simp
  have hzip : ∀ a b : List K, (List.zipWith (· + ·) a b).map ofK =
      List.zipWith (· + ·) (a.map ofK) (b.map ofK) := by
    intro a
    induction a with
    | nil => simp
    | cons x a ih => intro b; cases b <;> simp [ih, ofK_add']
  unfold laneMask
  have key : ∀ (l : List Nat) (init : List K),
      (l.foldl (fun mask t ↦ List.zipWith (· + ·) mask (sigma.getD t [])) init).map ofK =
        l.foldl (fun mask t ↦ List.zipWith (· + ·) mask ((sigma.map (·.map ofK)).getD t []))
          (init.map ofK) := by
    intro l
    induction l with
    | nil => intro init; rfl
    | cons t l ih => intro init; rw [List.foldl_cons, List.foldl_cons, ih, hzip, hget]
  rw [key, hget]

/-- The lanes over `K`, read in `E`, are the lanes of the message and the coins read in `E`. -/
theorem levelLanes_map_ofK (level : Level) (message : Array K) (rnd : LaneRandomness K) :
    (levelLanes level message rnd).map (·.map ofK) =
      levelLanes level (message.map ofK) ⟨rnd.seeds.map (·.map ofK), rnd.sigma.map (·.map ofK)⟩ := by
  have hmsg : ∀ i, (message.map ofK).getD i 0 = ofK (message.getD i 0) := by
    intro i
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases message[i]? <;> simp
  have hseed : ∀ u, (rnd.seeds.map (·.map ofK)).getD u [] = (rnd.seeds.getD u []).map ofK := by
    intro u
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases rnd.seeds[u]? <;> simp
  simp only [LeanPcs.Prover.levelLanes, messageLanes, List.map_map]
  refine List.map_congr_left fun u _ ↦ ?_
  simp only [Function.comp_apply, List.map_append, List.map_map, hmsg, hseed,
    laneMask_map_ofK]
  rfl

theorem novelEval_map_ofK (l : List K) (what : List K) :
    novelEval (l.map ofK) what = ofK (List.zipWith (· * ·) l (novelBasis what l.length)).sum := by
  unfold novelEval
  rw [List.length_map, Whir.Complete.sumE_eq]
  have hz : ∀ (l b : List K), List.zipWith (fun p b ↦ p * ofK b) (l.map ofK) b =
      (List.zipWith (· * ·) l b).map ofK := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih => intro b; cases b <;> simp [ih, ofK_mul']
  rw [hz]
  exact (map_list_sum ofKHom _).symm

/-- A lane polynomial over `K` at a leaf is in `K`: its limb `c_0` read in `E` is itself. -/
theorem ofK_c0_lanePoly (level : Level) (lane : List K) (x : Nat) :
    ofK (novelEval (toCoefficientOrder level (lane.map ofK)) (subspaceAtLeaf level x)).c0 =
      lanePoly level (lane.map ofK) x := by
  have h : toCoefficientOrder level (lane.map ofK) = (toCoefficientOrder level lane).map ofK := by
    simp [toCoefficientOrder, List.map_take, List.map_drop]
  unfold lanePoly
  rw [h, novelEval_map_ofK]
  rfl

theorem switchCoins_aux : ∀ (levels : List Level) (k : Nat) (coins : List SwitchRandomness),
    List.Forall₂ (fun (p : (Level × Level) × Nat) (c : SwitchRandomness) ↦
      c.pad.length = p.1.1.padLen ∧ c.nextRandomness.Fits p.1.2 ∧
        c.baseCaseMask.length = if p.2 + 2 = levels.length + k then p.1.2.laneLen else 0)
      ((levels.zip levels.tail).zipIdx k) coins → SwitchCoins levels coins
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | l :: n :: rest, k, coins, h => by
    simp only [List.tail_cons, List.zip_cons_cons, List.zipIdx_cons] at h
    cases coins with
    | nil => exact absurd h (by simp)
    | cons c cs =>
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := List.forall₂_cons.mp h
      refine ⟨h1, h2, ?_, switchCoins_aux (n :: rest) (k + 1) cs ?_⟩
      · rw [h3]
        refine if_congr ?_ rfl rfl
        simp only [List.length_cons]
        constructor
        · intro h
          exact List.length_eq_zero_iff.mp (by omega)
        · intro h; subst h; simp only [List.length_nil]; omega
      · refine h4.imp fun p c hpc ↦ ⟨hpc.1, hpc.2.1, ?_⟩
        rw [hpc.2.2]
        refine if_congr ?_ rfl rfl
        simp only [List.length_cons]
        omega

/-- The coins of the code switches of the levels have the shapes `SwitchCoins` asks. -/
theorem switchCoins_of_coinsFit {levels : List Level} {coins : List SwitchRandomness}
    (h : CoinsFit levels coins) : SwitchCoins levels coins :=
  switchCoins_aux levels 0 coins h

/-! ## Perfect completeness -/

/-- **Perfect completeness of the opening, as a simulation.** On a valid shape with the levels
`levels`, for words, coins of the honest prover's shapes and claims `(point, value)` on `n`
variables that hold of the words, the honest prover's program follows the verifier's from the
commitment of level `0` to the lanes of the words. -/
theorem follows_verifyWhir {shape : Shape} (hs : shape.Valid) {levels : List Level}
    {first : Level} (hl : ladder shape.n shape.logInvRate = some levels)
    (hfirst : levels.head? = some first) (words : Vector K (2 ^ shape.n))
    (rc : LaneRandomness K) (hrc : rc.Fits first) (claims : List (List E × E))
    (hcl : ∀ c ∈ claims, c.1.length = shape.n ∧
      multilinearEval (words.toList.map ofK) c.1 = c.2)
    (coins : List SwitchRandomness) (hco : CoinsFit levels coins) :
    Follows (fun _ _ _ ↦ True)
      (proveWhir levels (levelLanes first words.toArray rc) claims coins)
      (verifyWhir levels claims)
      [(first.logDomain, shape.lanes, shape.lanes,
        encodeFirst first (levelLanes first words.toArray rc))] := by
  obtain ⟨levels', hl', hfacts⟩ := ladder_facts hs
  have heq : levels' = levels := Option.some.inj (hl'.symm.trans hl)
  subst heq
  obtain ⟨levels, rfl⟩ : ∃ rest, levels' = first :: rest := by
    cases levels' with
    | nil => cases hfirst
    | cons a r =>
      simp only [List.head?_cons, Option.some.injEq] at hfirst
      exact ⟨r, by rw [hfirst]⟩
  obtain ⟨hfirstRate, hfirstFold, hfirstMask, hfirstAux, hfirstVars⟩ :=
    hfacts.first first (by simp)
  have hok : LevelsOK (first :: levels) := levelsOK_of_ladderFacts hfacts
  have hn : first.fold + first.mainVars = shape.n := by omega
  have hclaimsLen : ∀ c ∈ claims, c.1.length = shape.n := fun c hc ↦ (hcl c hc).1
  simp only [proveWhir, verifyWhir_eq]
  refine follows_whirLevels shape.n (first :: levels) 0 coins _ [] _ _ _ first rfl hok
    (switchCoins_of_coinsFit hco) ?_
  have hlast : decide ((first :: levels).length = 1) = false := by
    have := hfacts.three_le_length
    simp only [List.length_cons] at this ⊢
    simp only [decide_eq_false_iff_not]
    omega
  rw [hlast]
  set lanesK := levelLanes first words.toArray rc
  set rcE : LaneRandomness E := ⟨rc.seeds.map (·.map ofK), rc.sigma.map (·.map ofK)⟩
  have hfitsE : rcE.Fits first := by
    obtain ⟨h1, h2, h3, h4⟩ := hrc
    refine ⟨by simp [rcE, h1], fun x hx ↦ ?_, by simp [rcE, h3], fun x hx ↦ ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      simp [h2 y hy]
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      simp [h4 y hy]
  have hlanes : lanesK.map (·.map ofK) = levelLanes first (words.toArray.map ofK) rcE :=
    levelLanes_map_ofK first words.toArray rc
  have hN : (2 ^ first.mainVars + first.auxLen) * 2 ^ first.fold = 2 ^ shape.n := by
    rw [hfirstAux, add_zero, ← pow_add, hfirstVars]
  refine ⟨rfl, by rw [List.length_map, LeanPcs.Calls.levelLanes_length], fun lane hlane ↦ ?_,
    fun ε ↦ inputState_before claims ε hclaimsLen hn hfirstAux, fun ε ↦ ?_, fun ε ↦ ?_,
    ⟨shape.lanes, encodeFirst first lanesK, by simp, fun x hx ↦ ?_⟩, fun h ↦ by cases h⟩
  · obtain ⟨lane', hlane', rfl⟩ := List.mem_map.mp hlane
    rw [List.length_map]
    exact length_levelLanes_lane first _ rc hrc lane' hlane'
  · rw [Prover.inputWeights_eq claims ε hclaimsLen hn, hN]
  · rw [Prover.inputWeights_eq claims ε hclaimsLen hn, ← hN, hlanes,
      sum_dot_laneWeights first _ _ rcE hfitsE (by simp) (by simp [hN]), hN, claim_inputState]
    have hden : ∀ t ∈ range (2 ^ shape.n),
        ((List.range (2 ^ shape.n)).map ((inputState claims ε).denote first)).getD t 0 *
          (words.toArray.map ofK).getD t 0 =
        (inputState claims ε).denote first t * (words.toList.map ofK).getD t 0 := by
      intro t ht
      have ht' : t < 2 ^ shape.n := mem_range.mp ht
      simp [ht', List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]
    rw [sum_congr rfl hden, sum_denote_inputState claims ε hclaimsLen hn _ (by simp)]
    exact weightedSum_congr _ _ fun c hc ↦ (hcl c hc).2.symm
  · have hfold : shape.lanes = lanesK.length := by
      rw [LeanPcs.Calls.levelLanes_length, Shape.lanes, hfirstFold]
    rw [encodeFirst_apply first lanesK hx, hfold]
    refine ⟨by simp, ?_, by simp⟩
    rw [List.take_of_length_le (by simp)]
    simp only [leafLanes, ↓reduceIte, List.map_map]
    refine List.map_congr_left fun lane _ ↦ ?_
    exact ofK_c0_lanePoly first lane x

end LeanPcs.Complete

end
