module

public import LeanVM.Pcs.Zk.Steps.Shift
public import LeanVM.Pcs.Zk.Seeds
import LeanVM.Prover.Mle
import Mathlib.Algebra.CharP.Two

/-!
# A change of a level's seeds that no message shows

The honest prover of leanPCS on zero words and zero coins but the seeds `d` of one level sends
zeros, against any answers, when

* the folded seeds are zero: `Σ_u eq(α, u) d_u = 0` for the fold challenges `α` of the level in
  the answers (`foldCoeff`), and
* the lanes that hold the seeds alone (`seedLanes`) have codewords that are zero at every leaf
  the answers open in the level's matrix.

The rounds of a level do not read its seeds (`Mask.sendsWith_sumcheckRounds_seeds`), the folded
lane is then zero, and every level after it runs on zeros (`Quiet`, `whirLevels_silent`). The
matrices of the run are zero but the level's, which is the oracle of the seed lanes.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Prover Finset
open LeanVM.Protocol.Compile (Word)

/-! ## Zero lists -/

/-- An entry of a list of zeros is zero. -/
theorem getD_eq_zero_of_all {A : Type} [Zero A] (l : List A) (h : ∀ c ∈ l, c = 0) (i : ℕ) :
    l.getD i 0 = 0 := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem _)
  · exact List.getD_eq_default _ _ (by omega)

/-- A list of zeros is its own sum with itself. -/
theorem listSum_self_of_zero (l : List E) (h : ∀ c ∈ l, c = 0) : ListSum l l l := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    refine .cons ?_ (ih fun c hc ↦ h c (List.mem_cons_of_mem _ hc))
    rw [h x List.mem_cons_self, add_zero]

/-- `dot` with a list of zeros on the right. -/
theorem dot_right_zero (a l : List E) (h : ∀ c ∈ l, c = 0) : dot a l = 0 := by
  rw [dot_eq_sum_range _ _ l.length (Or.inr le_rfl)]
  exact sum_eq_zero fun i _ ↦ by rw [getD_eq_zero_of_all l h, mul_zero]

/-- The sum of a list of zeros. -/
theorem sumE_zero (l : List E) (h : ∀ c ∈ l, c = 0) : sumE l = 0 := by
  have h2 := sumE_add (listSum_self_of_zero l h)
  exact add_eq_left.mp h2.symm

/-- The codeword of a lane of zeros is zero. -/
theorem getD_encode_zero (level : Level) (lane : List E) (h : ∀ c ∈ lane, c = 0) (x : ℕ) :
    (Prover.encode level lane).getD x 0 = 0 := by
  have h2 := getD_encode_add level (listSum_self_of_zero lane h) x
  exact add_eq_left.mp h2.symm

/-- **Lanes of zeros.** -/
def ZeroLanes (lanes : List (List E)) : Prop := ∀ lane ∈ lanes, ∀ c ∈ lane, c = 0

/-- The table of lanes of zeros is zero. -/
theorem getD_cellMajor_zero (lanes : List (List E)) (h : ZeroLanes lanes) (i : ℕ) :
    (Prover.cellMajor lanes).getD i 0 = 0 := by
  rw [LeanVM.Prover.getD_toList]
  refine getD_eq_zero_of_all _ (fun c hc ↦ ?_) i
  rw [toList_cellMajor] at hc
  obtain ⟨e, -, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨lane, hlane, rfl⟩ := List.mem_map.mp hc
  exact getD_eq_zero_of_all lane (h lane hlane) e

/-- A zero table folded is zero. -/
theorem getD_foldl_foldPairsA_zero : ∀ (alphas : List E) (p : Array E), (∀ i, p.getD i 0 = 0) →
    ∀ i, (alphas.foldl (fun table alpha ↦ foldPairsA alpha table) p).getD i 0 = 0
  | [], _, hp, i => hp i
  | alpha :: alphas, p, hp, i =>
    getD_foldl_foldPairsA_zero alphas _ (getD_foldPairsA_zero alpha p hp) i

/-- The mask sum of lanes of zeros is zero. -/
theorem maskSum_zero (level : Level) (lanes : List (List E)) (h : ZeroLanes lanes) :
    maskSum level lanes = 0 := by
  refine sumE_zero _ fun c hc ↦ ?_
  obtain ⟨⟨lane, u⟩, hmem, rfl⟩ := List.mem_map.mp hc
  have hlane : lane ∈ lanes := by
    have := (List.mem_zipIdx hmem).2.2
    rw [this]
    exact List.getElem_mem _
  exact dot_right_zero _ _ fun c hc ↦
    h lane hlane c (List.mem_of_mem_drop (List.mem_of_mem_take hc))

/-! ## A level that sends zeros -/

/-- **A level is quiet** on its lanes and weights at `ε` and `α`: its mask sum and the
coefficients of its rounds are zero, and so is its folded lane. -/
structure Quiet (level : Level) (lanes weights : List (List E)) (epsilon : E) (alphas : List E) :
    Prop where
  maskSum : maskSum level lanes = 0
  rounds : ∀ c ∈ roundCoefficients (roundTables level lanes weights epsilon) alphas, c = 0
  folded : ∀ i, (foldTables (roundTables level lanes weights epsilon) alphas).2.getD i 0 = 0

/-- A level is quiet on lanes of zeros. -/
theorem quiet_of_zero (level : Level) (lanes weights : List (List E)) (h : ZeroLanes lanes)
    (epsilon : E) (alphas : List E) : Quiet level lanes weights epsilon alphas where
  maskSum := maskSum_zero level lanes h
  rounds := roundCoefficients_zero alphas _ _ (getD_cellMajor_zero lanes h)
  folded i := by
    rw [roundTables, foldTables_snd]
    exact getD_foldl_foldPairsA_zero alphas _ (getD_cellMajor_zero lanes h) i

/-! ## The lanes that hold a level's seeds alone -/

/-- The zero seeds of a level. -/
def zeroSeeds (level : Level) : List (List E) :=
  List.replicate (2 ^ level.fold) (List.replicate level.seedLen 0)

/-- The zero seeds have the level's lengths. -/
theorem seedShape_zeroSeeds (level : Level) : Mask.SeedShape level (zeroSeeds level) :=
  fun u hu ↦ by
    rw [zeroSeeds, List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_replicate,
      List.length_replicate]

/-- **The lanes of a level that hold the seeds `d`**, zero elsewhere. -/
def seedLanes (level : Level) (d : List (List E)) : List (List E) :=
  Prover.levelLanes level (#[] : Array E) ⟨d, Mask.zeroSigma level⟩

/-- The lanes of a message of zeros are those of the empty message. -/
theorem levelLanes_of_zero (level : Level) (message : Array E) (h : ∀ i, message.getD i 0 = 0)
    (randomness : Prover.LaneRandomness E) :
    Prover.levelLanes level message randomness = Prover.levelLanes level #[] randomness := by
  have h0 : ∀ i, (#[] : Array E).getD i 0 = 0 := fun i ↦ by simp
  simp only [Prover.levelLanes, Prover.messageLanes, h, h0]

private theorem zeroSigma_getD (level : Level) (t i : ℕ) :
    ((Mask.zeroSigma (A := E) level).getD t []).getD i 0 = 0 := by
  refine getD_eq_zero_of_all _ (fun c hc ↦ ?_) i
  by_cases ht : t < (Mask.zeroSigma (A := E) level).length
  · rw [List.getD_eq_getElem _ _ ht] at hc
    simp only [Mask.zeroSigma, List.getElem_replicate] at hc
    exact (List.mem_replicate.mp hc).2
  · rw [List.getD_eq_default _ _ (by omega)] at hc
    simp at hc

/-- The masks of zero mask coefficients are zero. -/
theorem laneMask_zeroSigma (level : Level) (u : ℕ) (hu : u < 2 ^ level.fold) :
    (Prover.laneMask level.fold u (Mask.zeroSigma (A := E) level)).length = level.maskLen ∧
      ∀ c ∈ Prover.laneMask level.fold u (Mask.zeroSigma (A := E) level), c = 0 := by
  have hs := Mask.laneMask_spec level.fold u hu (Mask.zeroSigma level) level.maskLen
    (Mask.zeroSigma_shape level).length_getD
  refine ⟨hs.1, fun c hc ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  rw [← List.getD_eq_getElem _ 0 hi, hs.2, Mask.maskTable]
  exact sum_eq_zero fun t _ ↦ by rw [zeroSigma_getD, zero_mul]

/-- Lane `u` of the seed lanes: zeros, its seeds, zeros. -/
theorem getD_seedLanes (level : Level) (d : List (List E)) (u : ℕ) (hu : u < 2 ^ level.fold) :
    (seedLanes level d).getD u [] =
      List.replicate (2 ^ level.mainVars) 0 ++
        (d.getD u [] ++ Prover.laneMask level.fold u (Mask.zeroSigma level)) ++
          List.replicate level.auxLen 0 := by
  rw [seedLanes, Prover.levelLanes, Mask.messageLanes_getD _ _ _ _ hu]
  simp

/-- A seed cell of the seed lanes. -/
theorem seedLanes_seed (level : Level) (d : List (List E)) (u : ℕ) (hu : u < 2 ^ level.fold)
    (hd : (d.getD u []).length = level.seedLen) (t : ℕ) (ht : t < level.seedLen) :
    ((seedLanes level d).getD u []).getD (2 ^ level.mainVars + t) 0 = (d.getD u []).getD t 0 := by
  rw [getD_seedLanes level d u hu, Mask.getD_three]
  simp only [List.length_replicate, List.length_append, hd]
  rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ (by omega)]

/-- A cell of the seed lanes that is not a seed cell is zero. -/
theorem seedLanes_other (level : Level) (d : List (List E)) (u : ℕ) (hu : u < 2 ^ level.fold)
    (hd : (d.getD u []).length = level.seedLen) (c : ℕ)
    (hc : c < 2 ^ level.mainVars ∨ 2 ^ level.mainVars + level.seedLen ≤ c) :
    ((seedLanes level d).getD u []).getD c 0 = 0 := by
  obtain ⟨hlen, hzero⟩ := laneMask_zeroSigma level u hu
  rw [getD_seedLanes level d u hu, Mask.getD_three]
  simp only [List.length_replicate, List.length_append, hd, hlen]
  split_ifs with h1 h2
  · exact getD_eq_zero_of_all _ (fun x hx ↦ (List.mem_replicate.mp hx).2) _
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    exact getD_eq_zero_of_all _ hzero _
  · exact getD_eq_zero_of_all _ (fun x hx ↦ (List.mem_replicate.mp hx).2) _

/-- The seed lanes of the zero seeds are zero. -/
theorem zeroLanes_seedLanes (level : Level) : ZeroLanes (seedLanes level (zeroSeeds level)) := by
  intro lane hlane c hc
  obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hlane
  have hu' : u < 2 ^ level.fold := by
    rwa [seedLanes, Mask.length_levelLanes] at hu
  rw [← List.getD_eq_getElem _ [] hu, getD_seedLanes level _ u hu'] at hc
  simp only [List.mem_append, List.mem_replicate] at hc
  rcases hc with (hc | hc | hc) | hc
  · exact hc.2
  · rw [zeroSeeds, List.getD_eq_getElem _ _ (by simpa using hu'), List.getElem_replicate] at hc
    exact (List.mem_replicate.mp hc).2
  · exact (laneMask_zeroSigma level u hu').2 c hc
  · exact hc.2

/-- **A level is quiet on its seed lanes when the folded seeds are zero**: the rounds do not read
the seeds, and the folded lane holds `Σ_u eq(α, u) d_u` in its seed cells and zeros elsewhere. -/
theorem quiet_seedLanes (level : Level) (hmask : level.maskLen = 2 ∨ level.maskLen = 6)
    (d : List (List E)) (hd : Mask.SeedShape level d) (claimWeight : E → List E) (epsilon : E)
    (alphas : List E) (halphas : alphas.length = level.fold)
    (hfold : ∀ t < level.seedLen,
      ∑ u ∈ range (2 ^ level.fold), foldCoeff alphas u * (d.getD u []).getD t 0 = 0) :
    Quiet level (seedLanes level d) (Prover.laneWeights level (claimWeight epsilon)) epsilon
      alphas := by
  have hz := quiet_of_zero level (seedLanes level (zeroSeeds level))
    (Prover.laneWeights level (claimWeight epsilon)) (zeroLanes_seedLanes level) epsilon alphas
  have h := Mask.sendsWith_sumcheckRounds_seeds level hmask #[] d (zeroSeeds level)
    (Mask.zeroSigma level) hd (seedShape_zeroSeeds level) (Mask.zeroSigma_shape level) claimWeight
    epsilon alphas halphas
  rw [sendsWith_sumcheckRounds_eq _ _ _ _ _ halphas, sendsWith_sumcheckRounds_eq _ _ _ _ _ halphas]
    at h
  obtain ⟨h1, h2⟩ := List.cons.inj h
  have hl : LanesShape level (seedLanes level d) :=
    lanesShape_levelLanes level #[] d _ hd (Mask.zeroSigma_shape level)
  have hrw := lanesShape_roundWeights level hmask _
    (lanesShape_laneWeights level (claimWeight epsilon)) epsilon
  obtain ⟨hsw, -⟩ := Mask.cellMajor_spec level.fold level.laneLen _ hrw.1 hrw.2
  obtain ⟨hsl, hfl⟩ := Mask.cellMajor_spec level.fold level.laneLen _ hl.1 hl.2
  rw [← halphas] at hsw hsl
  refine ⟨h1.trans hz.maskSum, fun c hc ↦ hz.rounds c (h2 ▸ hc), fun i ↦ ?_⟩
  have htables : roundTables level (seedLanes level d)
      (Prover.laneWeights level (claimWeight epsilon)) epsilon =
      (Prover.cellMajor (roundWeights level (Prover.laneWeights level (claimWeight epsilon))
        epsilon), Prover.cellMajor (seedLanes level d)) := rfl
  rw [htables]
  obtain ⟨-, hs₂⟩ := size_foldTables alphas _ _ level.laneLen hsw hsl
  by_cases hi : i < level.laneLen
  · rw [foldTables_snd, getD_foldl_foldPairsA alphas _ level.laneLen hsl i hi, halphas]
    have hcell : ∀ u ∈ range (2 ^ level.fold),
        foldCoeff alphas u * (Prover.cellMajor (seedLanes level d)).getD
          (i * 2 ^ level.fold + u) 0 =
        foldCoeff alphas u * ((seedLanes level d).getD u []).getD i 0 := by
      intro u hu
      have hu' := mem_range.mp hu
      have hc : (Prover.cellMajor (seedLanes level d)).getD (i * 2 ^ level.fold + u) 0 =
          Mask.flat level.fold (fun e u ↦ ((seedLanes level d).getD u []).getD e 0)
            (i * 2 ^ level.fold + u) := congrFun hfl _
      rw [hc, Mask.flat, Nat.mul_comm i, Nat.mul_add_div (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hu', Nat.mul_add_mod, Nat.mod_eq_of_lt hu', add_zero]
    rw [sum_congr rfl hcell]
    by_cases hseed : 2 ^ level.mainVars ≤ i ∧ i < 2 ^ level.mainVars + level.seedLen
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hseed.1
      refine (sum_congr rfl fun u hu ↦ ?_).trans (hfold t (by omega))
      rw [seedLanes_seed level d u (mem_range.mp hu) (hd u (mem_range.mp hu)) t (by omega)]
    · exact sum_eq_zero fun u hu ↦ by
        rw [seedLanes_other level d u (mem_range.mp hu) (hd u (mem_range.mp hu)) i (by omega),
          mul_zero]
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (show
      (foldTables (Prover.cellMajor (roundWeights level
        (Prover.laneWeights level (claimWeight epsilon)) epsilon),
        Prover.cellMajor (seedLanes level d)) alphas).2.size ≤ i by rw [hs₂]; omega)]

/-! ## A run that sends zeros -/

/-- **A state of a run that has sent zeros**, and whose openings left open rows of zeros in the
matrices committed so far. -/
structure Silent (s : RunState) : Prop where
  messages : ∀ m ∈ s.messages, m.entry = 0
  rows : ∀ o ∈ s.openings, ∀ x ∈ o.2, ∀ k ∈ (s.words.getD o.1 fun _ ↦ []) x, k = 0

/-- The rows the next query opens are zero if the openings open rows of zeros. -/
theorem nextRows_zero (s : RunState)
    (h : ∀ o ∈ s.openings, ∀ x ∈ o.2, ∀ k ∈ (s.words.getD o.1 fun _ ↦ []) x, k = 0) :
    ∀ row ∈ s.nextRows, ∀ k ∈ row, k = 0 := by
  intro row hrow k hk
  rw [RunState.nextRows] at hrow
  cases ho : s.openings with
  | nil => simp [ho] at hrow
  | cons o os =>
    rw [ho, List.headD_cons] at hrow
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hrow
    exact h o (ho ▸ List.mem_cons_self) x hx k hk

/-- Openings that open rows of zeros still do after a matrix is committed whose rows are zero
where they open it. -/
theorem rows_append_word (words : List Word) (w : Word) (openings : List (ℕ × List ℕ))
    (h : ∀ o ∈ openings, ∀ x ∈ o.2, ∀ k ∈ (words.getD o.1 fun _ ↦ []) x, k = 0)
    (hw : ∀ o ∈ openings, o.1 = words.length → ∀ x ∈ o.2, ∀ k ∈ w x, k = 0) :
    ∀ o ∈ openings, ∀ x ∈ o.2, ∀ k ∈ ((words ++ [w]).getD o.1 fun _ ↦ []) x, k = 0 := by
  intro o ho x hx k hk
  rcases lt_trichotomy o.1 words.length with hlt | heq | hgt
  · rw [List.getD_append _ _ _ _ hlt] at hk
    exact h o ho x hx k hk
  · rw [heq, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero] at hk
    exact hw o ho heq x hx k hk
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hk
    simp at hk

/-- The cells of a zero table. -/
theorem toList_zero (F : Array E) (h : ∀ i, F.getD i 0 = 0) : ∀ c ∈ F.toList, c = 0 := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  rw [← List.getD_eq_getElem _ 0 hi, ← LeanVM.Prover.getD_toList]
  exact h i

/-- The lane disclosed for a zero mask lane and a zero folded lane is zero. -/
theorem baseAnswer_zero (gammaStar : E) (g : List E) (F : Array E) (hg : ∀ c ∈ g, c = 0)
    (hF : ∀ i, F.getD i 0 = 0) : ∀ c ∈ baseAnswer gammaStar g F, c = 0 := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  simp only [baseAnswer, List.getElem_zipWith]
  rw [hg _ (List.getElem_mem _), toList_zero F hF _ (List.getElem_mem _), mul_zero, add_zero]

/-- The oracle of lanes of zeros with a mask lane of zeros is zero. -/
theorem encodeNext_zero (level : Level) (lanes : List (List E)) (g : List E)
    (hl : ZeroLanes lanes) (hg : ∀ c ∈ g, c = 0) (x : ℕ) :
    ∀ k ∈ Prover.encodeNext level lanes g x, k = 0 := by
  refine encodeNext_row_eq_zero level lanes g x fun lane hlane ↦ ?_
  rcases List.mem_append.mp hlane with hlane | hlane
  · exact getD_encode_zero level lane (hl lane hlane) x
  · split_ifs at hlane with hgn
    · simp at hlane
    · obtain rfl := List.mem_singleton.mp hlane
      exact getD_encode_zero level _ hg x

/-! ## The coins that hold the seeds of one level -/

/-- **The coins of a code switch that hold seeds of the next level**: a zero pad, the seeds with
zero mask coefficients, and a zero mask lane. -/
def seedSwitch (level next : Level) (last : Bool) (seeds : List (List E)) :
    Prover.SwitchRandomness :=
  ⟨List.replicate level.padLen 0, ⟨seeds, Mask.zeroSigma next⟩,
    List.replicate (if last then next.laneLen else 0) 0⟩

/-- The place of a level among the levels after the first. -/
def prevPos : Option ℕ → Option ℕ
  | some (j + 1) => some j
  | _ => none

theorem prevPos_eq_some {pos : Option ℕ} {j : ℕ} : prevPos pos = some j ↔ pos = some (j + 1) := by
  rcases pos with _ | _ | k <;> simp [prevPos]

/-- **The coins of the code switches that hold the seeds `d` of the level at `pos`**, counted
from the first of the levels, and zeros elsewhere. With `pos` none or zero, all are zero. -/
def seedCoins : List Level → Option ℕ → List (List E) → List Prover.SwitchRandomness
  | level :: next :: rest, pos, d =>
    seedSwitch level next rest.isEmpty (if pos = some 1 then d else zeroSeeds next) ::
      seedCoins (next :: rest) (prevPos pos) d
  | _, _, _ => []

/-- **The fold challenges of the level at `j`**, counted from the first of the levels, in a stream
of challenges read as the honest prover's program reads it. -/
def seedAlphas : List Level → ℕ → List E → List E
  | level :: _, 0, challenges => (roundChallenges level challenges).alphas
  | level :: next :: rest, j + 1, challenges =>
    seedAlphas (next :: rest) j
      (switchChallenges level (roundChallenges level challenges).rest).rest
  | _, _, _ => []

/-! ## The levels on the seeds of one level -/

/-- A level before the last, then the levels after it, against fixed answers, unfolded. -/
theorem iopRun_whirLevels_step (level next : Level) (rest : List Level)
    (randomness : Prover.SwitchRandomness) (coins : List Prover.SwitchRandomness)
    (lanes : List (List E)) (g : List E) (weightsOf : E → List (List E)) (s : RunState)
    (rc : RoundChallenges) (hrc : rc = roundChallenges level s.challenges)
    (sw : SwitchChallenges) (hsw : sw = switchChallenges level rc.rest)
    (folded : Array E × Array E)
    (hfolded : folded = foldTables (roundTables level lanes (weightsOf rc.epsilon) rc.epsilon)
      rc.alphas)
    (w : Word)
    (hw : w = Prover.encodeNext next (switchLanes next folded.2 randomness)
      randomness.baseCaseMask) :
    (Prover.whirLevels (level :: next :: rest) (randomness :: coins) lanes g weightsOf).iopRun s =
      (Prover.whirLevels (next :: rest) coins (switchLanes next folded.2 randomness)
          randomness.baseCaseMask
          fun _ ↦ Prover.laneWeights next (Prover.messageWeight level folded.1.toList sw.oodPoint
            sw.betas sw.lam sw.queries)).iopRun
        ⟨s.words ++ [w], sw.rest, s.openings.tail,
          s.messages ++ .scalar (maskSum level lanes) ::
            ((roundCoefficients (roundTables level lanes (weightsOf rc.epsilon) rc.epsilon)
              rc.alphas).map .scalar ++
            [.scalar (oodValue sw.oodPoint sw.betas folded.2 randomness.pad),
              .rows (RunState.nextRows ⟨s.words ++ [w], sw.rest, s.openings, []⟩)])⟩ := by
  subst hrc hsw hfolded hw
  rw [iopRun_whirLevels_cons, iopRun_sumcheckRounds]
  dsimp only
  rw [iopRun_codeSwitch]
  dsimp only
  rw [List.append_assoc s.messages, List.cons_append]
  rfl

/-- **The levels on the seeds of one level send zeros.** Run the levels on coins that are zero
but the seeds `d` of the level `dl` at `pos` (`seedCoins`), from lanes that are the seed lanes of
`d` if that level is the first and zero otherwise, a zero mask lane, and a state that has sent
zeros (`Silent`). If the folded seeds of `d` are zero at the fold challenges of `dl`, and the
codewords of the seed lanes of `d` are zero at every leaf that an opening left opens in the matrix
of `dl`, then the run sends zeros, and it commits zero matrices but the oracle of the seed lanes
of `d` for `dl`. -/
theorem whirLevels_silent : ∀ (rest : List Level) (level : Level), Chained (level :: rest) →
    ∀ (pos : Option ℕ) (dl : Level) (d : List (List E)) (lanes : List (List E)) (g : List E)
      (weightsOf : E → List (List E)) (s : RunState) (index : ℕ),
    (∀ j, pos = some j → (level :: rest)[j]? = some dl) → Mask.SeedShape dl d →
    (pos = some 0 → lanes = seedLanes level d ∧
      ∃ cw : E → List E, weightsOf = fun e ↦ Prover.laneWeights level (cw e)) →
    (pos ≠ some 0 → ZeroLanes lanes) → (∀ c ∈ g, c = 0) → Silent s →
    s.words.length = index + 1 →
    (∀ j, pos = some j → ∀ t < dl.seedLen, ∑ u ∈ range (2 ^ dl.fold),
      foldCoeff (seedAlphas (level :: rest) j s.challenges) u * (d.getD u []).getD t 0 = 0) →
    (∀ j, pos = some j → ∀ o ∈ s.openings, o.1 = index + j → ∀ x ∈ o.2,
      ∀ lane ∈ seedLanes dl d, (Prover.encode dl lane).getD x 0 = 0) →
    Silent ((Prover.whirLevels (level :: rest) (seedCoins (level :: rest) pos d) lanes g
        weightsOf).iopRun s).2 ∧
      ∃ new : List Word,
        ((Prover.whirLevels (level :: rest) (seedCoins (level :: rest) pos d) lanes g
          weightsOf).iopRun s).2.words = s.words ++ new ∧ new.length = rest.length ∧
        ∀ k < rest.length,
          (pos = some (k + 1) → ∃ g' : List E, (∀ c ∈ g', c = 0) ∧
            new.getD k (fun _ ↦ []) = Prover.encodeNext dl (seedLanes dl d) g') ∧
          (pos ≠ some (k + 1) → ∀ x, ∀ c ∈ (new.getD k fun _ ↦ []) x, c = 0)
  | [], level, hchain, pos, dl, d, lanes, g, weightsOf, s, index, hdl, hd, hseed, hzero, hg, hs,
      _, hfold, _ => by
    have hok : LevelOK level := hchain
    obtain ⟨rc, hrc⟩ : ∃ rc, rc = roundChallenges level s.challenges := ⟨_, rfl⟩
    have halphas : rc.alphas.length = level.fold := by rw [hrc]; exact List.takeD_length _ _ _
    have hq : Quiet level lanes (weightsOf rc.epsilon) rc.epsilon rc.alphas := by
      by_cases hp : pos = some 0
      · obtain ⟨rfl, cw, rfl⟩ := hseed hp
        obtain rfl : level = dl := by simpa using hdl 0 hp
        refine quiet_seedLanes level hok.mask d hd cw rc.epsilon rc.alphas halphas ?_
        rw [hrc]
        exact hfold 0 hp
      · exact quiet_of_zero level lanes _ (hzero hp) _ _
    obtain ⟨folded, hfolded⟩ : ∃ folded, folded =
        foldTables (roundTables level lanes (weightsOf rc.epsilon) rc.epsilon) rc.alphas :=
      ⟨_, rfl⟩
    have hF : ∀ i, folded.2.getD i 0 = 0 := by rw [hfolded]; exact hq.folded
    have hanswer := baseAnswer_zero (baseChallenges level rc.rest).gammaStar g folded.2 hg hF
    rw [iopRun_whirLevels_last, iopRun_sumcheckRounds]
    dsimp only
    rw [iopRun_baseCase]
    dsimp only
    rw [← hrc, ← hfolded]
    refine ⟨⟨fun m hm ↦ ?_, fun o ho ↦ hs.rows o (List.mem_of_mem_tail ho)⟩, [], by simp, rfl,
      fun k hk ↦ absurd hk (by simp)⟩
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact hs.messages m hm
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact Message.entry_scalar_eq_zero.mpr hq.maskSum
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
          exact Message.entry_scalar_eq_zero.mpr (hq.rounds c hc)
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact Message.entry_scalar_eq_zero.mpr (dot_right_zero _ _ hg)
      · rcases List.mem_append.mp hm with hm | hm
        · rcases List.mem_append.mp hm with hm | hm
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
            exact Message.entry_scalar_eq_zero.mpr (hanswer c hc)
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
            refine Message.entry_scalar_eq_zero.mpr (roundCoefficients_zero _ _ _ (fun i ↦ ?_)
              c hc)
            rw [LeanVM.Prover.getD_toList]
            exact getD_eq_zero_of_all _ (fun c hc ↦ hanswer c (List.mem_of_mem_take hc)) i
        · obtain rfl := List.mem_singleton.mp hm
          exact Message.entry_rows_eq_zero.mpr (nextRows_zero _ hs.rows)
  | next :: rest, level, hchain, pos, dl, d, lanes, g, weightsOf, s, index, hdl, hd, hseed,
      hzero, hg, hs, hlen, hfold, hopen => by
    obtain ⟨hok, -, -, -, hrest⟩ := hchain
    obtain ⟨rc, hrc⟩ : ∃ rc, rc = roundChallenges level s.challenges := ⟨_, rfl⟩
    obtain ⟨sw, hsw⟩ : ∃ sw, sw = switchChallenges level rc.rest := ⟨_, rfl⟩
    have halphas : rc.alphas.length = level.fold := by rw [hrc]; exact List.takeD_length _ _ _
    have hq : Quiet level lanes (weightsOf rc.epsilon) rc.epsilon rc.alphas := by
      by_cases hp : pos = some 0
      · obtain ⟨rfl, cw, rfl⟩ := hseed hp
        obtain rfl : level = dl := by simpa using hdl 0 hp
        refine quiet_seedLanes level hok.mask d hd cw rc.epsilon rc.alphas halphas ?_
        rw [hrc]
        exact hfold 0 hp
      · exact quiet_of_zero level lanes _ (hzero hp) _ _
    obtain ⟨folded, hfolded⟩ : ∃ folded, folded =
        foldTables (roundTables level lanes (weightsOf rc.epsilon) rc.epsilon) rc.alphas :=
      ⟨_, rfl⟩
    have hF : ∀ i, folded.2.getD i 0 = 0 := by rw [hfolded]; exact hq.folded
    obtain ⟨seeds, hseeds⟩ : ∃ seeds, seeds = if pos = some 1 then d else zeroSeeds next :=
      ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = seedSwitch level next rest.isEmpty seeds := ⟨_, rfl⟩
    have hpad : ∀ c ∈ r.pad, c = 0 := fun c hc ↦ by
      rw [hr] at hc
      exact (List.mem_replicate.mp hc).2
    have hmask : ∀ c ∈ r.baseCaseMask, c = 0 := fun c hc ↦ by
      rw [hr] at hc
      exact (List.mem_replicate.mp hc).2
    have hlanes : switchLanes next folded.2 r = seedLanes next seeds := by
      rw [switchLanes, hr, seedSwitch, seedLanes]
      refine levelLanes_of_zero next _ (fun i ↦ ?_) _
      rw [LeanVM.Prover.getD_toList]
      refine getD_eq_zero_of_all _ (fun c hc ↦ ?_) i
      rcases List.mem_append.mp hc with hc | hc
      · exact toList_zero _ hF c hc
      · exact (List.mem_replicate.mp hc).2
    have hdl1 : pos = some 1 → next = dl := fun hp ↦ by simpa using hdl 1 hp
    obtain ⟨w, hw⟩ : ∃ w, w = Prover.encodeNext next (switchLanes next folded.2 r)
      r.baseCaseMask := ⟨_, rfl⟩
    have hwzero : pos ≠ some 1 → ∀ x, ∀ k ∈ w x, k = 0 := fun hp x ↦ by
      rw [hw, hlanes, hseeds, ite_eq_right hp]
      exact encodeNext_zero next _ _ (zeroLanes_seedLanes next) hmask x
    have hwopen : ∀ o ∈ s.openings, o.1 = s.words.length → ∀ x ∈ o.2, ∀ k ∈ w x, k = 0 := by
      intro o ho ho1 x hx
      by_cases hp : pos = some 1
      · obtain rfl := hdl1 hp
        rw [hw, hlanes, hseeds, ite_eq_left hp]
        refine encodeNext_row_eq_zero next _ _ x fun lane hlane ↦ ?_
        rcases List.mem_append.mp hlane with hlane | hlane
        · exact hopen 1 hp o ho (by omega) x hx lane hlane
        · split_ifs at hlane with hgn
          · simp at hlane
          · obtain rfl := List.mem_singleton.mp hlane
            exact getD_encode_zero next _ hmask x
      · exact hwzero hp x
    have hrows := rows_append_word s.words w s.openings hs.rows hwopen
    have hcoins : seedCoins (level :: next :: rest) pos d =
        r :: seedCoins (next :: rest) (prevPos pos) d := by
      rw [seedCoins, hr, hseeds]
    rw [hcoins, iopRun_whirLevels_step level next rest r _ lanes g weightsOf s rc hrc sw hsw folded
      hfolded w hw]
    obtain ⟨hS, new, hwords, hnew, hk⟩ := whirLevels_silent rest next hrest (prevPos pos) dl d
      (switchLanes next folded.2 r) r.baseCaseMask
      (fun _ ↦ Prover.laneWeights next (Prover.messageWeight level folded.1.toList sw.oodPoint
        sw.betas sw.lam sw.queries))
      ⟨s.words ++ [w], sw.rest, s.openings.tail,
        s.messages ++ .scalar (maskSum level lanes) ::
          ((roundCoefficients (roundTables level lanes (weightsOf rc.epsilon) rc.epsilon)
            rc.alphas).map .scalar ++
          [.scalar (oodValue sw.oodPoint sw.betas folded.2 r.pad),
            .rows (RunState.nextRows ⟨s.words ++ [w], sw.rest, s.openings, []⟩)])⟩
      (index + 1)
      (fun j hj ↦ by simpa using hdl (j + 1) (prevPos_eq_some.mp hj)) hd
      (fun hp ↦ by
        have hp1 := prevPos_eq_some.mp hp
        exact ⟨by rw [hlanes, hseeds, ite_eq_left hp1], _, rfl⟩)
      (fun hp ↦ by
        have hp1 : pos ≠ some 1 := fun h ↦ hp (prevPos_eq_some.mpr h)
        rw [hlanes, hseeds, ite_eq_right hp1]
        exact zeroLanes_seedLanes next)
      hmask
      ⟨fun m hm ↦ by
          rcases List.mem_append.mp hm with hm | hm
          · exact hs.messages m hm
          · rcases List.mem_cons.mp hm with rfl | hm
            · exact Message.entry_scalar_eq_zero.mpr hq.maskSum
            · rcases List.mem_append.mp hm with hm | hm
              · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
                exact Message.entry_scalar_eq_zero.mpr (hq.rounds c hc)
              · rcases List.mem_cons.mp hm with rfl | hm
                · rw [Message.entry_scalar_eq_zero, oodValue,
                    dot_right_zero _ _ (toList_zero _ hF), dot_right_zero _ _ hpad, add_zero]
                · obtain rfl := List.mem_singleton.mp hm
                  exact Message.entry_rows_eq_zero.mpr (nextRows_zero _ hrows),
        fun o ho ↦ hrows o (List.mem_of_mem_tail ho)⟩
      (by simp [hlen])
      (fun j hj ↦ by
        have h := hfold (j + 1) (prevPos_eq_some.mp hj)
        rwa [seedAlphas, ← hrc, ← hsw] at h)
      (fun j hj o ho ho1 ↦
        hopen (j + 1) (prevPos_eq_some.mp hj) o (List.mem_of_mem_tail ho) (by omega))
    refine ⟨hS, w :: new, by rw [hwords]; simp, by simp [hnew], fun k hk' ↦ ?_⟩
    cases k with
    | zero =>
      refine ⟨fun hp ↦ ⟨r.baseCaseMask, hmask, ?_⟩, fun hp ↦ hwzero hp⟩
      obtain rfl := hdl1 hp
      rw [List.getD_cons_zero, hw, hlanes, hseeds, ite_eq_left hp]
    | succ k =>
      have hk2 := hk k (by simpa using hk')
      rw [List.getD_cons_succ]
      exact ⟨fun hp ↦ hk2.1 (prevPos_eq_some.mpr hp),
        fun hp ↦ hk2.2 fun h ↦ hp (prevPos_eq_some.mp h)⟩

/-! ## The honest prover on the seeds of one level -/

/-- **The input that holds the seeds of one level**: zero words, the seeds `d0` of level `0` in
`K` with zero mask coefficients, and the coins of the code switches that hold the seeds `d` of
level `i` (`seedCoins`). For `i = 0` the seeds are `d0`, and `d` is `d0` read in `E`; for another
level `d0` is zero. -/
def seedInput (n : ℕ) (first : Level) (rest : List Level) (i : ℕ) (d0 : List (List K))
    (d : List (List E)) : ProverInput n :=
  ⟨Vector.replicate _ 0, ⟨d0, Mask.zeroSigma first⟩, seedCoins (first :: rest) (some i) d⟩

/-- The lanes of level `0` of `seedInput`, read in `E`: the seed lanes of `d0`. -/
theorem levelLanes_seedInput (n : ℕ) (first : Level) (d0 : List (List K)) :
    (Prover.levelLanes first (Vector.replicate (2 ^ n) (0 : K)).toArray
        ⟨d0, Mask.zeroSigma first⟩).map (·.map ofK) =
      seedLanes first (d0.map (·.map ofK)) := by
  rw [Mask.levelLanes_map_ofK, seedLanes,
    show (Mask.zeroSigma (A := K) first).map (·.map ofK) = Mask.zeroSigma first by
      simp [Mask.zeroSigma, List.map_replicate]]
  refine levelLanes_of_zero first _ (fun i ↦ ?_) _
  rw [LeanVM.Prover.getD_toList]
  exact getD_eq_zero_of_all _ (fun c hc ↦ by simpa using hc) i

/-- **The honest prover on the seeds of one level sends zeros.** For levels in a chain, take
seeds `d` of the level `dl` at `i` (`d0` at level `0`) whose folded seeds are zero at the fold
challenges of `dl` in the answers, and whose seed lanes have codewords that are zero at every
leaf the answers open in matrix `i`. Then the transcript of `seedInput` against the answers is
zero, and its matrices are zero but matrix `i`, the oracle of the seed lanes. -/
theorem iopRun_seedInput {n : ℕ} (first : Level) (rest : List Level)
    (hchain : Chained (first :: rest)) (claims : List (List E × E)) (answers : Answers) (i : ℕ)
    (dl : Level) (hi : (first :: rest)[i]? = some dl) (d0 : List (List K)) (d : List (List E))
    (hd : Mask.SeedShape dl d)
    (hd0 : d0.map (·.map ofK) = if i = 0 then d else zeroSeeds first)
    (hfold : ∀ t < dl.seedLen, ∑ u ∈ range (2 ^ dl.fold),
      foldCoeff (seedAlphas (first :: rest) i answers.challenges) u * (d.getD u []).getD t 0 = 0)
    (hopen : ∀ o ∈ answers.openings, o.1 = i → ∀ x ∈ o.2,
      ∀ lane ∈ seedLanes dl d, (Prover.encode dl lane).getD x 0 = 0) :
    iopTranscript (first :: rest) claims answers (seedInput n first rest i d0 d) = 0 ∧
      ∃ new : List Word,
        (iopRun (first :: rest) claims answers (seedInput n first rest i d0 d)).words =
          Prover.encodeFirst first (Prover.levelLanes first
            (Vector.replicate (2 ^ n) (0 : K)).toArray ⟨d0, Mask.zeroSigma first⟩) :: new ∧
        new.length = rest.length ∧
        ∀ k < rest.length,
          (i = k + 1 → ∃ g' : List E, (∀ c ∈ g', c = 0) ∧
            new.getD k (fun _ ↦ []) = Prover.encodeNext dl (seedLanes dl d) g') ∧
          (i ≠ k + 1 → ∀ x, ∀ c ∈ (new.getD k fun _ ↦ []) x, c = 0) := by
  have hL := levelLanes_seedInput n first d0
  rw [hd0] at hL
  have hstart : Silent ⟨[Prover.encodeFirst first (Prover.levelLanes first
      (Vector.replicate (2 ^ n) (0 : K)).toArray ⟨d0, Mask.zeroSigma first⟩)],
      answers.challenges, answers.openings, []⟩ := by
    refine ⟨fun m hm ↦ by simp at hm, fun o ho x hx k hk ↦ ?_⟩
    rcases Nat.eq_zero_or_pos o.1 with h0 | hpos
    · rw [h0, List.getD_cons_zero] at hk
      simp only [Prover.encodeFirst, Prover.encodeFirst.leavesOf, List.map_map,
        List.mem_map, Function.comp_apply] at hk
      obtain ⟨lane, hlane, rfl⟩ := hk
      have hmem : lane.map ofK ∈ seedLanes first (if i = 0 then d else zeroSeeds first) :=
        hL ▸ List.mem_map_of_mem hlane
      have hval : (Prover.encode first (lane.map ofK)).getD x 0 = 0 := by
        by_cases hi0 : i = 0
        · subst hi0
          obtain rfl : first = dl := by simpa using hi
          rw [ite_eq_left rfl] at hmem
          exact hopen o ho h0 x hx _ hmem
        · rw [ite_eq_right hi0] at hmem
          exact getD_encode_zero first _ (zeroLanes_seedLanes first _ hmem) x
      rw [hval]
      rfl
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hk
      simp at hk
  obtain ⟨hS, new, hwords, hnew, hk⟩ := whirLevels_silent rest first hchain (some i) dl d
    ((Prover.levelLanes first (Vector.replicate (2 ^ n) (0 : K)).toArray
      ⟨d0, Mask.zeroSigma first⟩).map (·.map ofK)) [] (Prover.inputWeights first claims)
    ⟨[Prover.encodeFirst first (Prover.levelLanes first
      (Vector.replicate (2 ^ n) (0 : K)).toArray ⟨d0, Mask.zeroSigma first⟩)],
      answers.challenges, answers.openings, []⟩ 0
    (fun j hj ↦ by obtain rfl := Option.some.inj hj; exact hi) hd
    (fun hp ↦ by
      obtain rfl := Option.some.inj hp
      exact ⟨by rw [hL, ite_eq_left rfl], _, rfl⟩)
    (fun hp ↦ by
      have hi0 : i ≠ 0 := fun h ↦ hp (by rw [h])
      rw [hL, ite_eq_right hi0]
      exact zeroLanes_seedLanes first)
    (fun c hc ↦ by simp at hc) hstart rfl
    (fun j hj ↦ by obtain rfl := Option.some.inj hj; exact hfold)
    (fun j hj o ho ho1 ↦ by
      obtain rfl := Option.some.inj hj
      exact hopen o ho (by omega))
  refine ⟨(iopTranscript_eq_zero_iff _ _ _ _).mpr hS.messages, new, hwords, hnew, fun k hk' ↦ ?_⟩
  exact ⟨fun h ↦ (hk k hk').1 (by rw [h]), fun h ↦ (hk k hk').2 fun h' ↦ h (Option.some.inj h')⟩

/-! ## Seeds along a direction -/

/-- **The seeds `y_u z` of a level**: lane `u` holds `y u` times the seed `z`. -/
def dirSeeds (level : Level) (y : ℕ → E) (z : Fin level.seedLen → E) : List (List E) :=
  (List.range (2 ^ level.fold)).map fun u ↦ List.ofFn fun t ↦ y u * z t

theorem length_dirSeeds (level : Level) (y : ℕ → E) (z : Fin level.seedLen → E) :
    (dirSeeds level y z).length = 2 ^ level.fold := by
  simp [dirSeeds]

theorem length_of_mem_dirSeeds (level : Level) (y : ℕ → E) (z : Fin level.seedLen → E) :
    ∀ seed ∈ dirSeeds level y z, seed.length = level.seedLen := by
  intro seed h
  obtain ⟨u, -, rfl⟩ := List.mem_map.mp h
  simp

theorem getD_dirSeeds (level : Level) (y : ℕ → E) (z : Fin level.seedLen → E) {u : ℕ}
    (hu : u < 2 ^ level.fold) :
    (dirSeeds level y z).getD u [] = List.ofFn fun t ↦ y u * z t := by
  rw [dirSeeds, List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_map,
    List.getElem_range]

theorem seedShape_dirSeeds (level : Level) (y : ℕ → E) (z : Fin level.seedLen → E) :
    Mask.SeedShape level (dirSeeds level y z) := fun u hu ↦ by
  rw [getD_dirSeeds level y z hu, List.length_ofFn]

/-- The folded seeds of `y_u z` are `(Σ_u eq(α, u) y_u) z`. -/
theorem dirSeeds_fold (level : Level) (y : ℕ → E) (z : Fin level.seedLen → E) (alphas : List E)
    (h : ∑ u ∈ range (2 ^ level.fold), foldCoeff alphas u * y u = 0) :
    ∀ t < level.seedLen, ∑ u ∈ range (2 ^ level.fold),
      foldCoeff alphas u * ((dirSeeds level y z).getD u []).getD t 0 = 0 := by
  intro t ht
  have hterm : ∀ u ∈ range (2 ^ level.fold),
      foldCoeff alphas u * ((dirSeeds level y z).getD u []).getD t 0 =
        foldCoeff alphas u * y u * z ⟨t, ht⟩ := by
    intro u hu
    rw [getD_dirSeeds level y z (mem_range.mp hu), List.getD_eq_getElem _ _ (by simpa using ht),
      List.getElem_ofFn, mul_assoc]
  rw [sum_congr rfl hterm, ← sum_mul, h, zero_mul]

/-- **A codeword of the seed lanes of `y_u z`**: at leaf `a`, lane `u` has `y u` times the value
of `z` at the leaf's point. -/
theorem encode_seedLanes_dirSeeds (level : Level) (hlog : level.logLaneLen ≤ 64) (y : ℕ → E)
    (z : Fin level.seedLen → E) {u : ℕ} (hu : u < 2 ^ level.fold) {a : ℕ}
    (ha : a < 2 ^ level.logDomain) :
    (Prover.encode level ((seedLanes level (dirSeeds level y z)).getD u [])).getD a 0 =
      y u * seedEval novelE z (ofK (K.ofBits a)) := by
  have hlane : (seedLanes level (dirSeeds level y z)).getD u [] =
      (laneRest level (#[] : Array E) (Mask.zeroSigma level) u).lane fun t ↦ y u * z t := by
    rw [seedLanes, Prover.levelLanes, Mask.messageLanes_getD _ _ _ _ hu]
    dsimp only
    rw [getD_dirSeeds level y z hu]
    simp only [laneRest, LaneRest.lane, List.append_assoc]
  have hfit : (laneRest level (#[] : Array E) (Mask.zeroSigma level) u).Fits level :=
    ⟨by simp [laneRest], (laneMask_zeroSigma level u hu).1, by simp [laneRest]⟩
  have hzero : ∀ c ∈ (laneRest level (#[] : Array E) (Mask.zeroSigma level) u).lane
      (0 : Fin level.seedLen → E), c = 0 := by
    intro c hc
    simp only [LaneRest.lane, laneRest, List.mem_append, List.mem_map, List.mem_ofFn] at hc
    rcases hc with ((⟨_, _, rfl⟩ | ⟨_, rfl⟩) | hc) | ⟨_, _, rfl⟩
    · simp
    · rfl
    · exact (laneMask_zeroSigma level u hu).2 c hc
    · simp
  rw [hlane, encode_getD_lane level hlog hfit _ ha, getD_encode_zero level _ hzero, add_zero]
  simp only [seedEval, Finset.mul_sum, mul_assoc]

/-! ## The lengths of the coins that hold seeds -/

/-- The coins that hold seeds of the level's lengths have the levels' lengths. -/
theorem coinsWellFormed_seedCoins : ∀ (levels : List Level) (pos : Option ℕ) (dl : Level)
    (d : List (List E)), (∀ j, pos = some (j + 1) → levels[j + 1]? = some dl) →
    d.length = 2 ^ dl.fold → (∀ seed ∈ d, seed.length = dl.seedLen) →
    CoinsWellFormed levels (seedCoins levels pos d)
  | [], _, _, _, _, _, _ => trivial
  | [_], _, _, _, _, _, _ => trivial
  | level :: next :: rest, pos, dl, d, hdl, hlen, hmem => by
    refine ⟨⟨by simp [seedSwitch], ?_, by simp [seedSwitch]⟩,
      coinsWellFormed_seedCoins (next :: rest) (prevPos pos) dl d
        (fun j hj ↦ by simpa using hdl (j + 1) (prevPos_eq_some.mp hj)) hlen hmem⟩
    have hsig := Mask.zeroSigma_shape (A := E) next
    by_cases hp : pos = some 1
    · obtain rfl : next = dl := by simpa using hdl 0 hp
      simp only [seedSwitch, ite_eq_left hp]
      exact ⟨hlen, hmem, hsig.1, hsig.2⟩
    · simp only [seedSwitch, ite_eq_right hp]
      exact ⟨by simp [zeroSeeds], fun seed hs ↦ by
        rw [zeroSeeds, List.mem_replicate] at hs
        rw [hs.2, List.length_replicate], hsig.1, hsig.2⟩

/-! ## The rows of an oracle -/

/-- Word `u` of a row of the oracle of level `0`: limb `0` of the codeword of lane `u`. -/
theorem getD_encodeFirst_row (level : Level) (lanes : List (List K)) (x u : ℕ)
    (hu : u < lanes.length) :
    (Prover.encodeFirst level lanes x).getD u 0 =
      ((Prover.encode level ((lanes.map (·.map ofK)).getD u [])).getD x 0).c0 := by
  simp only [Prover.encodeFirst, Prover.encodeFirst.leavesOf, List.map_map]
  rw [List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_map,
    List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_map]
  rfl

private theorem getD_flatMap_limbs (x : ℕ) : ∀ (L : List (Array E)) (u l : ℕ), u < L.length →
    l < 3 →
    (L.flatMap fun code ↦
      [(code.getD x 0).c0, (code.getD x 0).c1, (code.getD x 0).c2]).getD (3 * u + l) 0 =
      [((L.getD u #[]).getD x 0).c0, ((L.getD u #[]).getD x 0).c1,
        ((L.getD u #[]).getD x 0).c2].getD l 0
  | [], u, _, hu, _ => absurd hu (by simp)
  | code :: L, 0, l, _, hl => by
    rw [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getD_append _ _ _ _ (by simpa using hl),
      List.getD_cons_zero]
  | code :: L, u + 1, l, hu, hl => by
    rw [List.flatMap_cons, List.getD_append_right _ _ _ _ (by simp; omega), List.getD_cons_succ,
      show 3 * (u + 1) + l - [(code.getD x 0).c0, (code.getD x 0).c1, (code.getD x 0).c2].length =
        3 * u + l by simp; omega]
    exact getD_flatMap_limbs x L u l (by simpa using hu) hl

/-- Words `3 u`, `3 u + 1`, `3 u + 2` of a row of the oracle of a later level: the limbs of the
codeword of lane `u`. -/
theorem getD_encodeNext_row (level : Level) (lanes : List (List E)) (g : List E) (x u l : ℕ)
    (hu : u < lanes.length) (hl : l < 3) :
    (Prover.encodeNext level lanes g x).getD (3 * u + l) 0 =
      [((Prover.encode level (lanes.getD u [])).getD x 0).c0,
        ((Prover.encode level (lanes.getD u [])).getD x 0).c1,
        ((Prover.encode level (lanes.getD u [])).getD x 0).c2].getD l 0 := by
  have h := getD_flatMap_limbs x ((lanes ++ if g = [] then [] else [g]).map (Prover.encode level))
    u l (by simp; omega) hl
  have hget : ((lanes ++ if g = [] then [] else [g]).map (Prover.encode level)).getD u #[] =
      Prover.encode level (lanes.getD u []) := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map,
      List.getElem_append_left (by omega), ← List.getD_eq_getElem _ [] hu]
  rw [hget] at h
  exact h

end LeanPcs.Zk

end
