module

public import LeanVM.Pcs.Complete.Base
public import LeanVM.Pcs.Complete.Shapes
public import LeanVM.Pcs.Zk.Linear
public import LeanVM.Pcs.Calls

/-!
# The levels, honestly

The invariant at the start of a level (`LevelInv`): the lanes of the level, the prover's claim
weights the cut of the weight the verifier's state denotes, the verifier's claim their pairing with
the lanes, and the level's commitment holding at each leaf the lanes' polynomials (then `P_g` at the
last level). From it the rounds, then the code switch or the base case, follow the verifier's, and
the code switch gives the invariant of the next level (`follows_whirLevels`).
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Complete
open LeanVM.Prover (Script)
open LeanPcs.Prover (SwitchRandomness levelLanes laneWeights roundWeights cellMajor encodeNext)
open Finset

/-- **The invariant at the start of a level**, `last` saying whether it is the last level, `g` the
mask lane of the base case. -/
structure LevelInv (n : Nat) (level : Level) (last : Bool) (index : Nat) (lanes : List (List E))
    (g : List E) (weightsOf : E → List (List E)) (stateOf : E → WhirState) (cs : Commits) :
    Prop where
  length_cs : cs.length = index + 1
  length_lanes : lanes.length = 2 ^ level.fold
  length_lane : ∀ lane ∈ lanes, lane.length = level.laneLen
  before : ∀ ε, (stateOf ε).Before n level
  weights : ∀ ε, weightsOf ε = laneWeights level
    ((List.range ((2 ^ level.mainVars + level.auxLen) * 2 ^ level.fold)).map
      ((stateOf ε).denote level))
  claim : ∀ ε, (stateOf ε).claim =
    ∑ u ∈ range (2 ^ level.fold), dot ((weightsOf ε).getD u []) (lanes.getD u [])
  commit : ∃ rowLen Wl, cs[index]? = some (level.logDomain, rowLen, rowLen, Wl) ∧
    ∀ x < 2 ^ level.logDomain, rowLen ≤ (Wl x).length ∧
      leafLanes index ((Wl x).take rowLen) = lanes.map (lanePoly level · x) ∧
      (Wl x).drop rowLen = if last then limbs (lanePoly level g x) else []
  mask : last = true → g.length = level.laneLen ∧ index ≠ 0

/-- **The code switches' coins of the remaining levels**: for each switch a pad of the level's pad
length, coins of the next level's shape, and a mask lane of a lane's length into the last level. -/
def SwitchCoins : List Level → List SwitchRandomness → Prop
  | level :: next :: rest, c :: cs => c.pad.length = level.padLen ∧ c.nextRandomness.Fits next ∧
    c.baseCaseMask.length = (if rest = [] then next.laneLen else 0) ∧ SwitchCoins (next :: rest) cs
  | _ :: _ :: _, [] => False
  | _, _ => True

/-- **The shapes of the remaining levels**: masks of an even length at most six, at least one query,
consecutive levels a code switch. -/
structure LevelsOK (levels : List Level) : Prop where
  mask : ∀ level ∈ levels, level.MaskOK
  queries : ∀ level ∈ levels, 1 ≤ level.queries
  chain : levels.IsChain Level.Switch

/-- **A leaf of a later level**: the limbs of the lanes' polynomials there, then those of the mask
lane's if there is one. -/
theorem encodeNext_apply (level : Level) (lanes : List (List E)) (g : List E) {x : Nat}
    (hx : x < 2 ^ level.logDomain) :
    encodeNext level lanes g x =
      (lanes ++ if g = [] then [] else [g]).flatMap fun lane ↦ limbs (lanePoly level lane x) := by
  simp only [encodeNext, encodeNext.leavesOf]
  generalize lanes ++ (if g = [] then [] else [g]) = all
  induction all with
  | nil => rfl
  | cons lane all ih =>
    simp only [List.flatMap_cons, List.map_cons, ih, getD_encode, hx, ↓reduceIte, limbs,
      lanePoly]

theorem extRow_flatMap_limbs : ∀ l : List E, extRow (l.flatMap limbs) = l
  | [] => rfl
  | e :: l => by
    show E.ofLimbs e.c0 e.c1 e.c2 :: extRow (l.flatMap limbs) = e :: l
    rw [extRow_flatMap_limbs l]

/-- The levels of a valid shape have the shapes `LevelsOK` asks. -/
theorem levelsOK_of_ladderFacts {shape : Shape} {levels : List Level}
    (h : LadderFacts shape levels) : LevelsOK levels :=
  ⟨fun _ hl ↦ h.maskOK hl, fun l hl ↦ (h.level_bounds l hl).2.2.1,
    List.isChain_iff_getElem.mpr fun i hi ↦
      h.switch (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hi)⟩

/-- **The next level's invariant after a code switch.** -/
theorem levelInv_next {n : Nat} {level next : Level} (hswitch : level.Switch next) (index : Nat)
    (F : List E) (hF : F.length = level.laneLen) (rnd : SwitchRandomness)
    (hpad : rnd.pad.length = level.padLen) (hfits : rnd.nextRandomness.Fits next) (last : Bool)
    (hg : last = true → rnd.baseCaseMask.length = next.laneLen)
    (hg0 : last = false → rnd.baseCaseMask = []) (s : WhirState) (hs : s.Before n next)
    (hclaim : s.claim = ∑ t ∈ range (level.laneLen + level.padLen),
      s.denote next t * (F ++ rnd.pad).getD t 0) (cs : Commits) (hcs : cs.length = index + 1) :
    LevelInv n next last (index + 1) (levelLanes next (F ++ rnd.pad).toArray rnd.nextRandomness)
      rnd.baseCaseMask
      (fun _ ↦ laneWeights next ((List.range (level.laneLen + level.padLen)).map (s.denote next)))
      (fun _ ↦ s)
      (cs ++ [(next.logDomain, 3 * 2 ^ next.fold, 3 * 2 ^ next.fold,
        encodeNext next (levelLanes next (F ++ rnd.pad).toArray rnd.nextRandomness)
          rnd.baseCaseMask)]) := by
  have hN : (2 ^ next.mainVars + next.auxLen) * 2 ^ next.fold = level.laneLen + level.padLen := by
    rw [add_mul, ← pow_add, ← hswitch.carried_eq, Nat.add_comm next.mainVars, hswitch.mainVars_eq]
    unfold Level.laneLen
    ring
  set lanes' := levelLanes next (F ++ rnd.pad).toArray rnd.nextRandomness
  refine ⟨by simp [hcs], LeanPcs.Calls.levelLanes_length _ _ _,
    length_levelLanes_lane next _ _ hfits, fun _ ↦ hs, fun _ ↦ by rw [hN], fun _ ↦ ?_,
    ⟨3 * 2 ^ next.fold, encodeNext next lanes' rnd.baseCaseMask, by simp [hcs], fun x hx ↦ ?_⟩,
    fun h ↦ ⟨hg h, by omega⟩⟩
  · rw [hclaim, ← hN, sum_dot_laneWeights next _ _ _ hfits (by simp) (by simp [hN, hF, hpad])]
    refine sum_congr rfl fun t ht ↦ ?_
    have ht3 : t < (2 ^ next.mainVars + next.auxLen) * 2 ^ next.fold := mem_range.mp ht
    have ht1 : t < level.laneLen + level.padLen := by rw [← hN]; exact ht3
    have ht2 : t < (F ++ rnd.pad).length := by simp [hF, hpad, ht1]
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, List.getElem?_range ht3,
      List.getElem?_eq_getElem ht2]
  · have hlen : (lanes'.flatMap fun lane ↦ limbs (lanePoly next lane x)).length =
        3 * 2 ^ next.fold := by
      simp [List.length_flatMap, limbs, lanes', LeanPcs.Calls.levelLanes_length, mul_comm]
    rw [encodeNext_apply next lanes' rnd.baseCaseMask hx, List.flatMap_append,
      List.take_left' hlen, List.drop_left' hlen]
    refine ⟨by simp [hlen], ?_, ?_⟩
    · simp only [leafLanes, Nat.add_one_ne_zero, ↓reduceIte]
      rw [← List.flatMap_map, extRow_flatMap_limbs]
    · cases last with
      | true =>
        have hne : rnd.baseCaseMask ≠ [] := by
          intro h0
          have := hg rfl
          rw [h0] at this
          simp at this
          have h1 := Level.two_pow_mainVars_lt_laneLen next
          have h2 := Nat.two_pow_pos next.mainVars
          omega
        simp [hne]
      | false => simp [hg0 rfl]

/-- **After the rounds of a level**, from its invariant: the state is after the rounds, the folded
weight is its weight on `F`, the folded lane `F` the combination of the lanes, and the claim the
pairing of the two. -/
theorem afterRounds {n : Nat} {level : Level} {last : Bool} {index : Nat}
    {lanes : List (List E)} {g : List E} {weightsOf : E → List (List E)}
    {stateOf : E → WhirState} {cs : Commits}
    (inv : LevelInv n level last index lanes g weightsOf stateOf cs) (hmask : level.MaskOK)
    (ε : E) {alphas : List E} (hl : alphas.length = level.fold) (claim : E)
    (hc : claim = dot (foldAllA alphas (cellMajor (Prover.roundWeights level (weightsOf ε) ε))).toList
      (foldAllA alphas (cellMajor lanes)).toList) :
    (roundsState level (stateOf ε) ε alphas claim).After n level ∧
    (foldAllA alphas (cellMajor (Prover.roundWeights level (weightsOf ε) ε))).toList =
      (List.range level.laneLen).map
        ((roundsState level (stateOf ε) ε alphas claim).denoteFolded level) ∧
    (foldAllA alphas (cellMajor lanes)).size = level.laneLen ∧
    (∀ c < level.laneLen, (foldAllA alphas (cellMajor lanes)).toList.getD c 0 =
      ∑ u ∈ range (2 ^ level.fold), (eqKernel alphas).getD u 0 * (lanes.getD u []).getD c 0) ∧
    (roundsState level (stateOf ε) ε alphas claim).claim =
      ∑ c ∈ range level.laneLen,
        (roundsState level (stateOf ε) ε alphas claim).denoteFolded level c *
          (foldAllA alphas (cellMajor lanes)).toList.getD c 0 := by
  set s := roundsState level (stateOf ε) ε alphas claim
  have hlenA : lanes.length = 2 ^ alphas.length := by rw [hl, inv.length_lanes]
  have hRWlen : (Prover.roundWeights level (weightsOf ε) ε).length = 2 ^ alphas.length := by
    rw [Prover.length_roundWeights, inv.weights ε, Prover.length_laneWeights, hl]
  have hRWlane : ∀ w ∈ (Prover.roundWeights level (weightsOf ε) ε), w.length = level.laneLen := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hw
    rw [← List.getD_eq_getElem _ [] hu]
    rw [inv.weights ε]
    refine Prover.length_getD_roundWeights level hmask _ ε ?_
    rw [Prover.length_roundWeights, inv.weights ε, Prover.length_laneWeights] at hu
    exact hu
  have hW'c : ∀ c < level.laneLen,
      (foldAllA alphas (cellMajor (Prover.roundWeights level (weightsOf ε) ε))).toList.getD c 0 = s.denoteFolded level c := by
    intro c hc
    rw [getD_foldAllA_cellMajor hRWlen hRWlane hc, hl]
    rw [inv.weights ε]
    exact Prover.sum_eqKernel_mul_roundWeights (inv.before ε) hmask ε hl claim
      (fun t ht ↦ by
        rw [List.getD_eq_getElem _ _ (by simpa using ht)]
        simp) hc
  have hW'size : (foldAllA alphas (cellMajor (Prover.roundWeights level (weightsOf ε) ε))).size = level.laneLen :=
    size_foldAllA_cellMajor hRWlen hRWlane
  have hW' : (foldAllA alphas (cellMajor (Prover.roundWeights level (weightsOf ε) ε))).toList =
      (List.range level.laneLen).map (s.denoteFolded level) := by
    refine List.ext_getElem (by simp [hW'size]) fun c h1 h2 ↦ ?_
    have hc : c < level.laneLen := by simpa using h2
    rw [← List.getD_eq_getElem _ 0 h1, hW'c c hc]
    simp
  have hFsize := size_foldAllA_cellMajor hlenA inv.length_lane
  refine ⟨roundsState_after (inv.before ε) hmask ε hl claim, hW', hFsize, fun c hc ↦ ?_, ?_⟩
  · rw [getD_foldAllA_cellMajor hlenA inv.length_lane hc, hl]
  · show claim = _
    rw [hc, dot_eq_sum (n := level.laneLen) (by simp [hW'size]) (by simp [hFsize])]
    refine sum_congr rfl fun c hcr ↦ ?_
    rw [hW'c c (mem_range.mp hcr)]

/-- **The levels follow the verifier's**: from the invariant of the first remaining level, with
coins for the remaining code switches, the prover's levels meet the verifier's. -/
theorem follows_whirLevels (n : Nat) : ∀ (levels : List Level) (index : Nat)
    (coins : List SwitchRandomness) (lanes : List (List E)) (g : List E)
    (weightsOf : E → List (List E)) (stateOf : E → WhirState) (cs : Commits) (level : Level),
    levels.head? = some level → LevelsOK levels → SwitchCoins levels coins →
    LevelInv n level (decide (levels.length = 1)) index lanes g weightsOf stateOf cs →
    Follows (fun _ _ _ ↦ True) (Prover.whirLevels levels coins lanes g weightsOf)
      (whirLevels index levels stateOf) cs := by
  intro levels
  induction levels with
  | nil => intro _ _ _ _ _ _ _ _ h; cases h
  | cons level rest ih =>
    intro index coins lanes g weightsOf stateOf cs level' hhead hok hcoins inv
    cases hhead
    have hmask := hok.mask level List.mem_cons_self
    have hq := hok.queries level List.mem_cons_self
    have hrounds := follows_sumcheckRounds level hmask lanes weightsOf stateOf cs
      inv.length_lanes inv.length_lane
      (fun ε ↦ by rw [inv.weights ε, Prover.length_laneWeights])
      (fun ε w hw ↦ by
        rw [inv.weights ε] at hw
        obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hw
        rw [← List.getD_eq_getElem _ [] hu]
        exact Prover.length_getD_laneWeights level _ (by simpa [Prover.length_laneWeights] using hu))
      inv.claim
    cases rest with
    | nil =>
      simp only [Prover.whirLevels, whirLevels, PcsProgram.bind_eq', Script.bind_eq,
        PcsProgram.pure_eq']
      refine Follows.bind (fun cs' a b h ↦ ?_) _ _ _ hrounds
      obtain ⟨hcs0, ε, alphas, claim, hl, rfl, rfl, hc⟩ := h
      rw [hcs0]
      obtain ⟨hs, hW', hF, hFfold, hclaim⟩ := afterRounds inv hmask ε hl claim hc
      obtain ⟨rowLen, Wl, hcs, hleaf⟩ := inv.commit
      obtain ⟨hg, hidx⟩ := inv.mask (by simp)
      rw [← Script.bind_ret (Prover.baseCase _ _ _)]
      refine Follows.bind (R' := fun _ _ _ ↦ True) (R := fun _ _ _ ↦ True) (F := Script.ret)
        (G := fun _ ↦ PcsProgram.ret []) (fun _ _ _ _ ↦ by simp only [Follows]) _ _ _ ?_
      exact follows_baseCase hq index hidx hs hl lanes inv.length_lanes inv.length_lane _ _ hW' hF
        hFfold hclaim g hg cs hcs fun x hx ↦ by
          obtain ⟨h1, h2, h3⟩ := hleaf x hx
          exact ⟨h1, h2, by simpa using h3⟩
    | cons next rest' =>
      cases coins with
      | nil => simp [SwitchCoins] at hcoins
      | cons rnd coins' =>
      obtain ⟨hpad, hfits, hgm, hcoins'⟩ := hcoins
      have hswitch : level.Switch next := (List.isChain_cons_cons.mp hok.chain).1
      simp only [Prover.whirLevels, whirLevels, PcsProgram.bind_eq', Script.bind_eq,
        PcsProgram.pure_eq']
      refine Follows.bind (fun cs' a b h ↦ ?_) _ _ _ hrounds
      obtain ⟨hcs0, ε, alphas, claim, hl, rfl, rfl, hc⟩ := h
      rw [hcs0]
      obtain ⟨hs, hW', hF, hFfold, hclaim⟩ := afterRounds inv hmask ε hl claim hc
      obtain ⟨rowLen, Wl, hcs, hleaf⟩ := inv.commit
      have hlast : decide ((level :: next :: rest').length = 1) = false := by simp
      refine Follows.bind (fun cs' a b h ↦ ?_) _ _ _
        (follows_codeSwitch hswitch hq index hs hl lanes inv.length_lanes inv.length_lane _ _ hW'
          hF hFfold hclaim rnd hpad cs hcs fun x hx ↦ by
            obtain ⟨h1, h2, h3⟩ := hleaf x hx
            rw [hlast] at h3
            simp only [Bool.false_eq_true, ↓reduceIte, List.drop_eq_nil_iff] at h3
            have hlen : (Wl x).length = rowLen := le_antisymm h3 h1
            rw [List.take_of_length_le h3] at h2
            exact ⟨hlen, h2⟩)
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      obtain ⟨rfl, rfl, hb2, hbefore, rfl, hbclaim⟩ := h
      dsimp only
      rw [← Script.bind_ret (Prover.whirLevels _ _ _ _ _)]
      refine Follows.bind (R' := fun _ _ _ ↦ True) (R := fun _ _ _ ↦ True) (F := Script.ret)
        (G := fun r ↦ PcsProgram.ret (b2 :: r)) (fun _ _ _ _ ↦ by simp only [Follows]) _ _ _ ?_
      have hokt : LevelsOK (next :: rest') :=
        ⟨fun l hl ↦ hok.mask l (List.mem_cons_of_mem _ hl),
          fun l hl ↦ hok.queries l (List.mem_cons_of_mem _ hl),
          (List.isChain_cons_cons.mp hok.chain).2⟩
      refine ih (index + 1) coins' _ _ _ _ _ next rfl hokt hcoins' ?_
      refine levelInv_next hswitch index _ (by simpa using hF) rnd hpad hfits _ (fun h ↦ ?_)
        (fun h ↦ ?_) b1 hbefore hbclaim cs inv.length_cs
      · have : rest' = [] := by simpa using h
        rw [hgm]
        simp [this]
      · have : rest' ≠ [] := by simpa using h
        simp only [this, ↓reduceIte] at hgm
        exact List.eq_nil_of_length_eq_zero hgm

end LeanPcs.Complete

end
