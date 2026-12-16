module

public import Spec.Schemes.LeanPcsProver
public import LeanVM.Pcs.Ladder
public import LeanVM.Pcs.Weights.Prover
public import LeanVM.Pcs.Complete.Rounds
public import Mathlib.Data.List.Forall2

/-!
# The shapes of the honest prover's coins

The coins the honest prover draws (`sampleCommitRandomness`, `sampleProveRandomness`) have the
shapes of the levels: `LaneRandomness.Fits`, `CoinsFit`, and their forms at a shape,
`CommitCoinsFit` and `ProveCoinsFit`.
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanPcs.Prover (LaneRandomness SwitchRandomness levelLanes laneWeights messageLanes laneMask)
open Finset

/-! ## The coins' shapes -/

/-- **Coins of a level of the honest prover's shape**: a seed of `ω_i + 1` cells for each of the
`2^(ℓ_i)` lanes, and `ℓ_i + 1` mask vectors of `p_i` cells (`sampleLaneRandomness`). -/
def _root_.LeanPcs.Prover.LaneRandomness.Fits {A : Type} (level : Level)
    (r : LaneRandomness A) : Prop :=
  r.seeds.length = 2 ^ level.fold ∧ (∀ s ∈ r.seeds, s.length = level.seedLen) ∧
    r.sigma.length = level.fold + 1 ∧ ∀ s ∈ r.sigma, s.length = level.maskLen

/-- **Coins of the code switches of the honest prover's shape** (`sampleProveRandomness`): for
the switch from level `i` to level `i + 1`, a pad of `level.padLen` cells, coins of the next level's
shape, and a mask lane `g` of a lane's length if the next level is the last, none otherwise. -/
def CoinsFit (levels : List Level) (coins : List SwitchRandomness) : Prop :=
  List.Forall₂ (fun (p : (Level × Level) × Nat) (c : SwitchRandomness) ↦
      c.pad.length = p.1.1.padLen ∧ c.nextRandomness.Fits p.1.2 ∧
        c.baseCaseMask.length = if p.2 + 2 = levels.length then p.1.2.laneLen else 0)
    (levels.zip levels.tail).zipIdx coins

/-- The coins of `commit` fit the first level of the shape. -/
def CommitCoinsFit (shape : Shape) (r : LaneRandomness K) : Prop :=
  ∀ levels first, ladder shape.n shape.logInvRate = some levels → levels.head? = some first →
    r.Fits first

/-- The coins of `prove` fit the code switches of the shape. -/
def ProveCoinsFit (shape : Shape) (coins : List SwitchRandomness) : Prop :=
  ∀ levels, ladder shape.n shape.logInvRate = some levels → CoinsFit levels coins

/-! ## The lanes of a level -/

theorem ofK_zero' : ofK (0 : K) = 0 := map_zero ofKHom

theorem ofK_add' (a b : K) : ofK (a + b) = ofK a + ofK b := map_add ofKHom a b

theorem ofK_mul' (a b : K) : ofK (a * b) = ofK a * ofK b := map_mul ofKHom a b

/-- A lane's mask has the length of the mask vectors. -/
theorem length_laneMask {A : Type} [Add A] (fold u p : Nat) (sigma : List (List A))
    (hs : ∀ t ≤ fold, (sigma.getD t []).length = p) : (laneMask fold u sigma).length = p := by
  unfold laneMask
  have key : ∀ (l : List Nat), (∀ t ∈ l, t ≤ fold) → ∀ init : List A, init.length = p →
      (l.foldl (fun mask t ↦ List.zipWith (· + ·) mask (sigma.getD t [])) init).length = p := by
    intro l
    induction l with
    | nil => intro _ init hi; simpa using hi
    | cons t l ih =>
      intro hl init hi
      rw [List.foldl_cons]
      refine ih (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)) _ ?_
      rw [List.length_zipWith, hi, hs t (hl t (by simp))]; simp
  refine key _ (fun t ht ↦ ?_) _ (hs fold le_rfl)
  rw [List.mem_filter, List.mem_range] at ht
  omega

theorem length_getD_seeds {A : Type} {level : Level} {rnd : LaneRandomness A} (hfits : rnd.Fits level)
    {u : Nat} (hu : u < 2 ^ level.fold) : (rnd.seeds.getD u []).length = level.seedLen := by
  rw [List.getD_eq_getElem _ _ (by rw [hfits.1]; exact hu)]
  exact hfits.2.1 _ (List.getElem_mem _)

theorem length_laneMask_fits {A : Type} [Add A] {level : Level} {rnd : LaneRandomness A}
    (hfits : rnd.Fits level) (u : Nat) :
    (laneMask level.fold u rnd.sigma).length = level.maskLen := by
  refine length_laneMask _ _ _ _ fun t ht ↦ ?_
  rw [List.getD_eq_getElem _ _ (by rw [hfits.2.2.1]; omega)]
  exact hfits.2.2.2 _ (List.getElem_mem _)

/-- The lanes of a level have a lane's length, for coins of its shape and a message of its
length. -/
theorem length_levelLanes_lane {A : Type} [Zero A] [Add A] (level : Level) (message : Array A)
    (rnd : LaneRandomness A) (hfits : rnd.Fits level) :
    ∀ lane ∈ levelLanes level message rnd, lane.length = level.laneLen := by
  intro lane hlane
  simp only [LeanPcs.Prover.levelLanes, messageLanes, List.mem_map, List.mem_range] at hlane
  obtain ⟨u, hu, rfl⟩ := hlane
  simp only [List.length_append, List.length_map, List.length_range,
    length_getD_seeds hfits hu, length_laneMask_fits hfits]
  simp only [Level.laneLen, Level.seedMaskAuxLen, Level.seedMaskLen]
  omega

theorem getD_messageLanes {A : Type} [Zero A] (level : Level) (message : Array A)
    (seedAndMask : Nat → List A) {u : Nat} (hu : u < 2 ^ level.fold) :
    (messageLanes level message seedAndMask).getD u [] =
      (List.range (2 ^ level.mainVars)).map (fun row ↦ message.getD (level.messageIndex u row) 0) ++
        seedAndMask u ++ (List.range level.auxLen).map fun h ↦
          message.getD (level.messageIndex u (2 ^ level.mainVars + h)) 0 := by
  simp [messageLanes, List.getD_eq_getElem?_getD, hu]

theorem dot_map_range (n : Nat) (f g : Nat → E) :
    dot ((List.range n).map f) ((List.range n).map g) = ∑ c ∈ range n, f c * g c := by
  rw [Whir.Complete.dot_eq_sum _ _ (by simp)]
  simp only [List.length_map, List.length_range]
  refine sum_congr rfl fun c hc ↦ ?_
  have hc' := mem_range.mp hc
  simp [List.getD_eq_getElem?_getD, hc']

theorem toArray_getD (M : List E) (i : Nat) : M.toArray.getD i 0 = M.getD i 0 := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- **The lanes of a message, paired with the lanes of a weight**: the sum over the lanes is the
pairing of the weight with the message, the seed and mask cells weighing nothing. -/
theorem sum_dot_laneWeights (level : Level) (M : List E) (message : Array E)
    (rnd : LaneRandomness E) (hfits : rnd.Fits level)
    (hM : M.length = (2 ^ level.mainVars + level.auxLen) * 2 ^ level.fold)
    (hmsg : message.size = (2 ^ level.mainVars + level.auxLen) * 2 ^ level.fold) :
    ∑ u ∈ range (2 ^ level.fold), dot ((laneWeights level M).getD u [])
        ((levelLanes level message rnd).getD u []) =
      ∑ t ∈ range ((2 ^ level.mainVars + level.auxLen) * 2 ^ level.fold),
        M.getD t 0 * message.getD t 0 := by
  have _hM := hM
  have _hmsg := hmsg
  have hu_each : ∀ u < 2 ^ level.fold, dot ((laneWeights level M).getD u [])
      ((levelLanes level message rnd).getD u []) =
      ∑ row ∈ range (2 ^ level.mainVars + level.auxLen),
        M.getD (level.messageIndex u row) 0 * message.getD (level.messageIndex u row) 0 := by
    intro u hu
    rw [LeanPcs.Prover.laneWeights, LeanPcs.Prover.levelLanes, getD_messageLanes _ _ _ hu,
      getD_messageLanes _ _ _ hu]
    simp only [toArray_getD]
    rw [dot_append (by
        simp only [List.length_append, List.length_map, List.length_replicate, List.length_range,
          length_getD_seeds hfits hu, length_laneMask_fits hfits, Level.seedMaskLen]),
      dot_append (by simp), dot_replicate_zero, dot_map_range, dot_map_range, add_zero,
      sum_range_add]
  rw [sum_congr rfl fun u hu ↦ hu_each u (mem_range.mp hu),
    sum_range_mul_split (fun t ↦ M.getD t 0 * message.getD t 0) (2 ^ level.fold)]
  refine Eq.trans sum_comm (sum_congr rfl fun e _ ↦ sum_congr rfl fun u _ ↦ ?_)
  simp only [Level.messageIndex]
  rw [show e * 2 ^ level.fold + u = u + 2 ^ level.fold * e by ring]

end LeanPcs.Complete

end
