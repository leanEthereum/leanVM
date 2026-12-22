/-
  LeanVM.Guest.B1.Pcs.ShakeComplete

  `shake_window` and `shake_part`, conversely: the honest valuation of a window's levels.
-/

module

public import LeanVM.Guest.B1.Pcs.Shake
import LeanVM.Guest.B1.Opening.QueriesLeaf
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.CoreLemmas
import Mathlib.Tactic.FinCases

/-!
# A window's levels, conversely

For a node `d` that lies at the argument and siblings `sibs`, one a level, `shakeVal k levels node p d
sibs` is the frame a call of `shake_window` or `shake_part` leaves: the node's cells, each level's
hinted sibling, the cells its `KECCAK` reads and the state it writes (`shVal`), and the run's
address `p`, the run's cells no statement writes zero.

* `keccakHolds_pairOdd`, `keccakHolds_pairEven`: a node's `KECCAK` holds on its block's cells and the
  state's.
* **`shakeLevelsA_honest`**: every atom of the body holds at `shakeVal`, where the run's address
  does: what is read behind `p` is the frame's run.
* `shakeSibs_shakeVal`: the frame's siblings are `sibs`, the entries its hints pop.
* **`shakeLevels_complete`**, `shakeLevels_rel`: so the body holds, returning `p`, and a function
  whose body is the template has the call `[node] ↦ [p]`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest
open LeanVM.Guest.B1 LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.Value.Keccak
open LeanPcs

@[expose] public section

variable {rd : Reader}

/-! ## A node's `KECCAK`, conversely -/

/-- **A node's `KECCAK` holds, the left child as it lies**: on the cells `pairOdd`, the zero value
slots, and outputs that are the cells of the block's permutation. -/
theorem keccakHolds_pairOdd {f : KeccakFlags} (hv : f.val = false) (hodd : f.odd = true)
    (hp : f.place = none) (ho : f.outOdd = true) {l r : Digest320} {outs : List E}
    (houts : ∀ c : Fin 13, outs.getD c.val 0 = cellsOfState (keccakF1600 (pairBlock l r)) true c) :
    KeccakHolds f (pairOdd l r ++ [0, 0, 0, 0]) outs := by
  have hI : ∀ c : Fin 13, cells13 (pairOdd l r ++ [0, 0, 0, 0]) c = (pairOdd l r).getD c 0 :=
    fun c ↦ by rw [cells13, List.getD_append _ _ _ _ (by rw [length_pairOdd]; exact c.isLt)]
  refine (keccakHolds_noVal hv).mpr ⟨fun c ↦ ?_, fun j ↦ ?_, ?_⟩
  · fin_cases c <;> first | rfl | exact (limb_add _ _ 2).trans (add_zero _)
  · fin_cases j <;> rfl
  · rw [hodd, stateOfCells_pairOdd hI]
    simp only [KeccakWrites, hp]
    intro c _
    rw [ho]
    exact houts c

/-- **A node's `KECCAK` holds, the right child beside its sibling**: on the cells `pairEven`, the
zero value slots, and outputs that are the cells of the block's permutation. -/
theorem keccakHolds_pairEven {f : KeccakFlags} (hv : f.val = false) (hodd : f.odd = false)
    (hp : f.place = none) (ho : f.outOdd = true) {l r : Digest320} {outs : List E}
    (houts : ∀ c : Fin 13, outs.getD c.val 0 = cellsOfState (keccakF1600 (pairBlock l r)) true c) :
    KeccakHolds f (pairEven l r ++ [0, 0, 0, 0]) outs := by
  have hI : ∀ c : Fin 13, cells13 (pairEven l r ++ [0, 0, 0, 0]) c = (pairEven l r).getD c 0 :=
    fun c ↦ by rw [cells13, List.getD_append _ _ _ _ (by rw [length_pairEven]; exact c.isLt)]
  refine (keccakHolds_noVal hv).mpr ⟨fun c ↦ ?_, fun j ↦ ?_, ?_⟩
  · fin_cases c <;> first | rfl | exact (limb_add _ _ 2).trans (add_zero _)
  · fin_cases j <;> rfl
  · rw [hodd, stateOfCells_pairEven hI]
    simp only [KeccakWrites, hp]
    intro c _
    rw [ho]
    exact houts c

/-- A sibling's digest read back off its cells. -/
theorem sibOf_digestSib (d : Digest320) :
    sibOf ((digestSib d).getD 0 0) ((digestSib d).getD 1 0) ((digestSib d).getD 2 0) = d := by
  refine Vector.ext fun i hi ↦ ?_
  rcases i with _ | _ | _ | _ | _ | i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

/-! ## The honest frame -/

/-- The state level `r`'s `KECCAK` leaves, the node `dr` entering it and its sibling `sr`. -/
def shState (k r : ℕ) (dr sr : Digest320) : KeccakState :=
  keccakF1600 (if k / 2 ^ r % 2 = 0 then pairBlock dr sr else pairBlock sr dr)

/-- A state's cell `c` in the odd layout, zero past its thirteen. -/
def stateCell (S : KeccakState) (c : ℕ) : E := if h : c < 13 then cellsOfState S true ⟨c, h⟩ else 0

/-- The words of level `r`'s values before its `KECCAK`'s: the sibling's cells, then the cells the
block reads beside the node's and the sibling's. -/
def shPrepW (k r : ℕ) (dr sr : Digest320) : List E :=
  if k / 2 ^ r % 2 = 0 then
    [(digestSib sr).getD 0 0, (digestSib sr).getD 1 0, (digestSib sr).getD 2 0, padHi,
      (digestSib sr).getD 1 0 + padHi, 0, 0, closeHi]
  else
    [(digestSib sr).getD 0 0, (digestSib sr).getD 1 0, (digestSib sr).getD 2 0,
      (digestOdd dr).getD 2 0, padLo, 0, 0, (digestSib sr).getD 1 0 + (digestOdd dr).getD 0 0,
      closeLo]

theorem shPrepW_left {k r : ℕ} {dr sr : Digest320} (h : k / 2 ^ r % 2 = 0) :
    shPrepW k r dr sr =
      [(digestSib sr).getD 0 0, (digestSib sr).getD 1 0, (digestSib sr).getD 2 0, padHi,
        (digestSib sr).getD 1 0 + padHi, 0, 0, closeHi] := by
  rw [shPrepW, ite_eq_left h]

theorem shPrepW_right {k r : ℕ} {dr sr : Digest320} (h : ¬ k / 2 ^ r % 2 = 0) :
    shPrepW k r dr sr =
      [(digestSib sr).getD 0 0, (digestSib sr).getD 1 0, (digestSib sr).getD 2 0,
        (digestOdd dr).getD 2 0, padLo, 0, 0, (digestSib sr).getD 1 0 + (digestOdd dr).getD 0 0,
        closeLo] := by
  rw [shPrepW, ite_eq_right h]

/-- The zero/padding run's words, which level `0` emits. -/
def shPadW (r : ℕ) : List E := if r = 0 then [1, 0, 0, 0, 0] else []

/-- **The frame after `r` levels**: the argument, the node's cells, then each level's values. -/
def shVal (k : ℕ) (node : E) (d : Digest320) (sibs : List Digest320) : ℕ → Val
  | 0 => setl (Val.ofArgs [node]) 1 (digestOdd d)
  | r + 1 =>
    setv (setl (setl (shVal k node d sibs r) (shC k r)
        (shPrepW k r (climbNode d k sibs r) (sibs.getD r default))) (shPr k) (shPadW r))
      (shO k r) 13 (stateCell (shState k r (climbNode d k sibs r) (sibs.getD r default)))

/-- **The honest frame of `levels` levels of order bits `k`**, from the node `d` at `node` along
`sibs`, its run's address `p`: the run's cells no statement writes are zero. -/
def shakeVal (k levels : ℕ) (node p : E) (d : Digest320) (sibs : List Digest320) : Val :=
  setv (shVal k node d sibs levels) (shA k levels) (shRet k levels - shA k levels + 1) fun i ↦
    if i = 0 ∨ i = shRet k levels - shA k levels then p else 0

/-! ### Counters -/

theorem shC_succ (k r : ℕ) :
    shC k (r + 1) = shC k r + 21 + k / 2 ^ r % 2 + (if r = 0 then 5 else 0) := rfl

theorem shC_zero (k : ℕ) : shC k 0 = 4 := rfl

theorem shO_eq (k r : ℕ) :
    shO k r = shC k r + 8 + k / 2 ^ r % 2 + (if r = 0 then 5 else 0) := by
  rw [shO, shC_succ]
  omega

theorem shC_mono (k : ℕ) {r r' : ℕ} (h : r ≤ r') : shC k r ≤ shC k r' := by
  induction r' with
  | zero => rw [Nat.le_zero.mp h]
  | succ r' ih =>
    rcases Nat.lt_or_eq_of_le h with h' | rfl
    · exact (ih (by omega)).trans (by rw [shC_succ]; omega)
    · exact le_rfl

theorem length_shPrepW (k r : ℕ) (dr sr : Digest320) :
    (shPrepW k r dr sr).length = 8 + k / 2 ^ r % 2 := by
  unfold shPrepW
  split
  · rename_i h
    rw [h]
    rfl
  · rename_i h
    rw [show k / 2 ^ r % 2 = 1 by omega]
    rfl

theorem setl_nil (σ : Val) (b : ℕ) : setl σ b [] = σ := by
  funext v
  show (if v.path = [] ∧ v.tag = 0 ∧ b ≤ v.idx ∧ v.idx < b + 0 then _ else σ v) = σ v
  rw [ite_eq_right fun h ↦ by have := h.2.2.1; have := h.2.2.2; omega]

theorem setl_lt {σ : Val} {b : ℕ} {l : List E} {i : ℕ} (h : i < b) :
    setl σ b l (.n i) = σ (.n i) := set_n_lt h

theorem setl_in {σ : Val} {b : ℕ} {l : List E} {i : ℕ} (h1 : b ≤ i) (h2 : i < b + l.length) :
    setl σ b l (.n i) = l.getD (i - b) 0 := set_n_in h1 h2

theorem stateCell_of_lt (S : KeccakState) {c : ℕ} (h : c < 13) :
    stateCell S c = cellsOfState S true ⟨c, h⟩ := by
  simp [stateCell, h]

/-! ### Reading the frame -/

section Lookups

variable (k : ℕ) (node : E) (d : Digest320) (sibs : List Digest320)

theorem shVal_keep {R i : ℕ} (hi : i < shC k R) :
    shVal k node d sibs (R + 1) (.n i) = shVal k node d sibs R (.n i) := by
  have hO := shO_eq k R
  rw [shVal, set_n_lt (b := shO k R) (by omega)]
  rcases R with _ | R
  · rw [shC_zero] at hi
    rw [show shPadW 0 = [1, 0, 0, 0, 0] from rfl, setl_lt (b := shPr k) (by rw [shPr]; omega),
      setl_lt (by rw [shC_zero]; exact hi)]
  · rw [show shPadW (R + 1) = [] from rfl, setl_nil, setl_lt hi]

theorem shVal_lower {R R' i : ℕ} (h : R ≤ R') (hi : i < shC k R) :
    shVal k node d sibs R' (.n i) = shVal k node d sibs R (.n i) := by
  induction R' with
  | zero => rw [Nat.le_zero.mp h]
  | succ R' ih =>
    rcases Nat.lt_or_eq_of_le h with h' | rfl
    · rw [shVal_keep k node d sibs (lt_of_lt_of_le hi (shC_mono k (by omega))), ih (by omega)]
    · rfl

theorem shVal_arg (R : ℕ) : shVal k node d sibs R (.n 0) = node := by
  rw [shVal_lower k node d sibs (Nat.zero_le R) (by rw [shC_zero]; omega), shVal,
    setl_lt (by omega)]
  rfl

theorem shVal_node (R : ℕ) {j : ℕ} (hj : j < 3) :
    shVal k node d sibs R (.n (1 + j)) = (digestOdd d).getD j 0 := by
  rw [shVal_lower k node d sibs (Nat.zero_le R) (by rw [shC_zero]; omega), shVal,
    setl_in (Nat.le_add_right _ _) (by show 1 + j < 1 + 3; omega), Nat.add_sub_cancel_left]

theorem shVal_prep {r R j : ℕ} (hr : r < R) (hj : j < 8 + k / 2 ^ r % 2) :
    shVal k node d sibs R (.n (shC k r + j)) =
      (shPrepW k r (climbNode d k sibs r) (sibs.getD r default)).getD j 0 := by
  have hO := shO_eq k r
  have hS := shC_succ k r
  rw [shVal_lower k node d sibs (show r + 1 ≤ R from hr) (by omega), shVal,
    set_n_lt (b := shO k r) (by omega)]
  rcases r with _ | r
  · have e : k / 2 ^ 0 % 2 = k % 2 := by rw [pow_zero, Nat.div_one]
    rw [show shPadW 0 = [1, 0, 0, 0, 0] from rfl,
      setl_lt (b := shPr k) (by rw [shPr, shC_zero]; omega),
      setl_in (Nat.le_add_right _ _) (by rw [length_shPrepW]; omega), Nat.add_sub_cancel_left]
  · rw [show shPadW (r + 1) = [] from rfl, setl_nil,
      setl_in (Nat.le_add_right _ _) (by rw [length_shPrepW]; omega), Nat.add_sub_cancel_left]

theorem shVal_pad {R i : ℕ} (hR : 1 ≤ R) (hi : i < 5) :
    shVal k node d sibs R (.n (shPr k + i)) = ([1, 0, 0, 0, 0] : List E).getD i 0 := by
  have e : k / 2 ^ 0 % 2 = k % 2 := by rw [pow_zero, Nat.div_one]
  have hO : shO k 0 = shPr k + 5 := by
    have h := shO_eq k 0
    rw [shC_zero, e, ite_eq_left rfl] at h
    have hp : shPr k = 12 + k % 2 := rfl
    omega
  have hS : shPr k + 5 < shC k 1 := by
    have h : shC k 1 = shC k 0 + 21 + k / 2 ^ 0 % 2 + (if (0 : ℕ) = 0 then 5 else 0) :=
          shC_succ k 0
    rw [shC_zero, e, ite_eq_left rfl] at h
    have hp : shPr k = 12 + k % 2 := rfl
    omega
  rw [shVal_lower k node d sibs hR (by omega), shVal, set_n_lt (b := shO k 0) (by omega),
    show shPadW 0 = [1, 0, 0, 0, 0] from rfl,
    setl_in (Nat.le_add_right _ _) (by show shPr k + i < shPr k + 5; omega),
    Nat.add_sub_cancel_left]

theorem shVal_out {r R j : ℕ} (hr : r < R) (hj : j < 13) :
    shVal k node d sibs R (.n (shO k r + j)) =
      stateCell (shState k r (climbNode d k sibs r) (sibs.getD r default)) j := by
  have hO := shO_eq k r
  have hS := shC_succ k r
  rw [shVal_lower k node d sibs (show r + 1 ≤ R from hr) (by omega), shVal,
    set_n_in (Nat.le_add_right _ _) (by omega), Nat.add_sub_cancel_left]

/-- The state a level leaves holds the path's node above it. -/
theorem digest320Of_shState {r : ℕ} (hr : r < sibs.length) :
    digest320Of (shState k r (climbNode d k sibs r) (sibs.getD r default)) =
      climbNode d k sibs (r + 1) := by
  rw [climbNode_succ d k hr, shState, List.getD_eq_getElem _ _ hr]
  split <;> rw [nodeOf_eq]

end Lookups

/-! ## The atoms at the honest frame -/

/-- **A level's atoms hold** at a valuation that is the honest frame below the run's address. -/
theorem shLevel_honest {k levels r : ℕ} (hr : r < levels) {node : E} {d : Digest320}
    {sibs : List Digest320} (hlen : sibs.length = levels) {σ : Val}
    (hσ : ∀ i < shC k levels, σ (.n i) = shVal k node d sibs levels (.n i)) :
    ∀ a, Stmt.atom a ∈ shLevelT k r → a.Holds rd σ := by
  have hS := shC_succ k r
  have hO := shO_eq k r
  have hle : shC k (r + 1) ≤ shC k levels := shC_mono k hr
  have e0 : k / 2 ^ 0 % 2 = k % 2 := by rw [pow_zero, Nat.div_one]
  have hP : ∀ j < 8 + k / 2 ^ r % 2, σ (.n (shC k r + j)) =
      (shPrepW k r (climbNode d k sibs r) (sibs.getD r default)).getD j 0 := fun j hj ↦
    (hσ _ (by omega)).trans (shVal_prep k node d sibs hr hj)
  have hZ : ∀ i < 5, σ (.n (shPr k + i)) = ([1, 0, 0, 0, 0] : List E).getD i 0 := fun i hi ↦
    (hσ _ (lt_of_lt_of_le (show shPr k + i < shC k 1 by
        have h : shC k 1 = shC k 0 + 21 + k / 2 ^ 0 % 2 + (if (0 : ℕ) = 0 then 5 else 0) :=
          shC_succ k 0
        rw [shC_zero, e0, ite_eq_left rfl] at h
        have hp : shPr k = 12 + k % 2 := rfl
        omega)
      (shC_mono k (by omega)))).trans (shVal_pad k node d sibs (by omega) hi)
  have hOut : ∀ c : Fin 13, ((shOuts k r).map σ).getD c.val 0 =
      cellsOfState (shState k r (climbNode d k sibs r) (sibs.getD r default)) true c := fun c ↦ by
    rw [shOuts, getD_map_range c.isLt, hσ _ (by have := c.isLt; omega),
      shVal_out k node d sibs hr c.isLt, stateCell_of_lt _ c.isLt]
  have hN : ∀ j < 3, σ (.n (shNode k r j)) = (digestOdd (climbNode d k sibs r)).getD j 0 := by
    intro j hj
    rcases r with _ | r
    · rw [shNode, ite_eq_left rfl, climbNode_zero,
        hσ _ (lt_of_lt_of_le (show 1 + j < shC k 0 by rw [shC_zero]; omega)
          (shC_mono k (by omega)))]
      exact shVal_node k node d sibs levels hj
    · have hO' := shO_eq k r
      have hS' := shC_succ k r
      rw [shNode, ite_eq_right (Nat.succ_ne_zero r), Nat.add_sub_cancel,
        hσ _ (lt_of_lt_of_le (show shO k r + j < shC k (r + 1) by omega) (shC_mono k (by omega))),
        shVal_out k node d sibs (by omega) (by omega), stateCell_of_lt _ (show j < 13 by omega),
        digestOdd_digest320Of _ ⟨j, by omega⟩ hj,
        digest320Of_shState k d sibs (by omega)]
  have z1 : σ (.n (shPr k + 1)) = 0 := hZ 1 (by omega)
  have z2 : σ (.n (shPr k + 2)) = 0 := hZ 2 (by omega)
  have z3 : σ (.n (shPr k + 3)) = 0 := hZ 3 (by omega)
  have z4 : σ (.n (shPr k + 4)) = 0 := hZ 4 (by omega)
  obtain ⟨sr, hsr⟩ : ∃ sr, sr = sibs.getD r default := ⟨_, rfl⟩
  obtain ⟨dr, hdr⟩ : ∃ dr, dr = climbNode d k sibs r := ⟨_, rfl⟩
  rw [← hsr, ← hdr] at hP hOut
  rw [← hdr] at hN
  have hv : ∀ j < 8 + k / 2 ^ r % 2, ∀ x : E, (shPrepW k r dr sr).getD j 0 = x →
      σ (.n (shC k r + j)) = x := fun j hj x hx ↦ (hP j hj).trans hx
  -- the level's cells, by the side its bit names
  have hL : k / 2 ^ r % 2 = 0 →
      σ (.n (shC k r)) = (digestSib sr).getD 0 0 ∧ σ (.n (shC k r + 1)) = (digestSib sr).getD 1 0 ∧
      σ (.n (shC k r + 2)) = (digestSib sr).getD 2 0 ∧ σ (.n (shC k r + 3)) = padHi ∧
      σ (.n (shC k r + 4)) = (digestSib sr).getD 1 0 + padHi ∧ σ (.n (shC k r + 5)) = 0 ∧
      σ (.n (shC k r + 6)) = 0 ∧ σ (.n (shC k r + 7)) = closeHi := fun h ↦ by
    have e := shPrepW_left (dr := dr) (sr := sr) h
    exact ⟨hv 0 (by omega) _ (by rw [e]; rfl), hv 1 (by omega) _ (by rw [e]; rfl),
      hv 2 (by omega) _ (by rw [e]; rfl), hv 3 (by omega) _ (by rw [e]; rfl),
      hv 4 (by omega) _ (by rw [e]; rfl), hv 5 (by omega) _ (by rw [e]; rfl),
      hv 6 (by omega) _ (by rw [e]; rfl), hv 7 (by omega) _ (by rw [e]; rfl)⟩
  have hR : ¬ k / 2 ^ r % 2 = 0 →
      σ (.n (shC k r)) = (digestSib sr).getD 0 0 ∧ σ (.n (shC k r + 1)) = (digestSib sr).getD 1 0 ∧
      σ (.n (shC k r + 2)) = (digestSib sr).getD 2 0 ∧
      σ (.n (shC k r + 3)) = (digestOdd dr).getD 2 0 ∧ σ (.n (shC k r + 4)) = padLo ∧
      σ (.n (shC k r + 5)) = 0 ∧ σ (.n (shC k r + 6)) = 0 ∧
      σ (.n (shC k r + 7)) = (digestSib sr).getD 1 0 + (digestOdd dr).getD 0 0 ∧
      σ (.n (shC k r + 8)) = closeLo := fun h ↦ by
    have e := shPrepW_right (dr := dr) (sr := sr) h
    have hb : k / 2 ^ r % 2 = 1 := by omega
    exact ⟨hv 0 (by omega) _ (by rw [e]; rfl), hv 1 (by omega) _ (by rw [e]; rfl),
      hv 2 (by omega) _ (by rw [e]; rfl), hv 3 (by omega) _ (by rw [e]; rfl),
      hv 4 (by omega) _ (by rw [e]; rfl), hv 5 (by omega) _ (by rw [e]; rfl),
      hv 6 (by omega) _ (by rw [e]; rfl), hv 7 (by omega) _ (by rw [e]; rfl),
      hv 8 (by omega) _ (by rw [e]; rfl)⟩
  intro a ha
  simp only [shLevelT, List.mem_append, List.mem_singleton, Stmt.atom.injEq] at ha
  rcases ha with (ha | ha) | rfl
  · -- the level's cells
    by_cases h : k / 2 ^ r % 2 = 0
    · obtain ⟨-, v1, -, v3, v4, v5, v6, v7⟩ := hL h
      simp only [shPrepT, h, ↓reduceIte, List.mem_append, List.mem_cons, Stmt.atom.injEq,
        List.not_mem_nil, or_false] at ha
      rcases ha with (rfl | rfl) | rfl | rfl | rfl | rfl | rfl
      · trivial
      · exact ⟨by rw [v1]; exact ⟨rfl, rfl⟩, by rw [v1]; exact ⟨rfl, rfl⟩⟩
      · exact v3.trans word_padHi.symm
      · exact v4.trans (by rw [v1, v3])
      · exact v5.trans word_zero.symm
      · exact v6.trans word_zero.symm
      · exact v7.trans word_closeHi.symm
    · obtain ⟨-, v1, -, v3, v4, v5, v6, v7, v8⟩ := hR h
      simp only [shPrepT, h, ↓reduceIte, List.mem_append, List.mem_cons, Stmt.atom.injEq,
        List.not_mem_nil, or_false] at ha
      rcases ha with (rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl
      · trivial
      · exact ⟨by rw [v1]; exact ⟨rfl, rfl⟩, by rw [v1]; exact ⟨rfl, rfl⟩⟩
      · exact v3.trans (hN 2 (by omega)).symm
      · exact v4.trans word_padLo.symm
      · exact v5.trans word_zero.symm
      · exact v6.trans word_zero.symm
      · exact v7.trans (by rw [v1, hN 0 (by omega)])
      · exact v8.trans word_closeLo.symm
  · -- the padding run
    by_cases h0 : r = 0
    · rw [ite_eq_left h0] at ha
      simp only [oqPadT, List.mem_cons, Stmt.atom.injEq, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · exact (hZ 0 (by omega)).trans word_one.symm
      · exact z1.trans word_zero.symm
      · exact z2.trans word_zero.symm
      · exact z3.trans word_zero.symm
      · exact z4.trans word_zero.symm
    · rw [ite_eq_right h0] at ha
      exact absurd ha List.not_mem_nil
  · -- the `KECCAK`
    refine ⟨by simp only [shIns]; split <;> rfl, by
      simp only [shOuts, List.length_map, List.length_range]; split <;> rfl, ?_⟩
    by_cases h : k / 2 ^ r % 2 = 0
    · obtain ⟨v0, -, v2, -, v4, v5, v6, v7⟩ := hL h
      have hins : (shIns k r).map σ = pairOdd dr sr ++ [0, 0, 0, 0] := by
        simp only [shIns, ite_eq_left h, oqZeroSlots, List.map_cons, List.map_nil,
          List.cons_append, List.nil_append]
        rw [hN 0 (by omega), hN 1 (by omega), hN 2 (by omega), v0, v2, v4, v5, v6, v7, z1, z2,
          z3, z4]
        rfl
      rw [ite_eq_left h, hins]
      refine keccakHolds_pairOdd rfl rfl rfl rfl fun c ↦ ?_
      rw [hOut c, shState, ite_eq_left h]
    · obtain ⟨v0, -, v2, v3, v4, v5, v6, v7, v8⟩ := hR h
      have hins : (shIns k r).map σ = pairEven sr dr ++ [0, 0, 0, 0] := by
        simp only [shIns, ite_eq_right h, oqZeroSlots, List.map_cons, List.map_nil,
          List.cons_append, List.nil_append]
        rw [hN 1 (by omega), v0, v2, v3, v4, v5, v6, v7, v8, z1, z2, z3, z4]
        rfl
      rw [ite_eq_right h, hins]
      refine keccakHolds_pairEven rfl rfl rfl rfl fun c ↦ ?_
      rw [hOut c, shState, ite_eq_right h]

variable {k levels : ℕ} {node p : E} {d : Digest320} {sibs : List Digest320}

theorem shRet_ge (k levels : ℕ) : shA k levels + 11 ≤ shRet k levels := by
  unfold shRet
  omega

theorem shakeVal_lt {i : ℕ} (hi : i < shA k levels) :
    shakeVal k levels node p d sibs (.n i) = shVal k node d sibs levels (.n i) :=
  set_n_lt hi

theorem shakeVal_addr : shakeVal k levels node p d sibs (.n (shA k levels)) = p := by
  rw [shakeVal, set_n_in le_rfl (by omega), Nat.sub_self, ite_eq_left (Or.inl rfl)]

theorem shakeVal_ret : shakeVal k levels node p d sibs (.n (shRet k levels)) = p := by
  have := shRet_ge k levels
  rw [shakeVal, set_n_in (by omega) (by omega), ite_eq_left (Or.inr rfl)]

theorem shakeVal_arg : shakeVal k levels node p d sibs (.n 0) = node := by
  rw [shakeVal_lt (lt_of_lt_of_le (show 0 < shC k 0 by rw [shC_zero]; omega)
    (shC_mono k (Nat.zero_le _)))]
  exact shVal_arg k node d sibs levels

/-- **The body's atoms hold at the honest frame**, where the run's address does: for a node `d`
that lies at `node` and a sibling a level. -/
theorem shakeLevelsA_honest (hlen : sibs.length = levels)
    (hnode : NodeAt rd node d)
    (hF : (Atom.frameAddr (.n (shA k levels)) (shRun k levels)).Holds rd
      (shakeVal k levels node p d sibs)) :
    ∀ a, Stmt.atom a ∈ shakeLevelsA k levels → a.Holds rd (shakeVal k levels node p d sibs) := by
  have hσ : ∀ i < shC k levels, shakeVal k levels node p d sibs (.n i) =
      shVal k node d sibs levels (.n i) := fun i hi ↦ shakeVal_lt hi
  have hld : ∀ j (hj : j < 3), LoadHolds rd (shakeVal k levels node p d sibs (.n 0)) j
      (shakeVal k levels node p d sibs (.n (1 + j))) := fun j hj ↦ by
    have hlen3 : j < (digestOdd d).length := hj
    rw [shakeVal_arg, hσ _ (lt_of_lt_of_le (show 1 + j < shC k 0 by rw [shC_zero]; omega)
      (shC_mono k (Nat.zero_le _))), shVal_node k node d sibs levels hj,
      List.getD_eq_getElem _ _ hlen3]
    exact hnode j hlen3
  intro a ha
  simp only [shakeLevelsA, List.mem_append, List.mem_cons, List.mem_flatten, List.mem_map,
    List.mem_range, Stmt.atom.injEq, List.not_mem_nil, or_false] at ha
  rcases ha with ((rfl | rfl | rfl) | ⟨_, ⟨r, hr, rfl⟩, ha⟩) | rfl | rfl
  · exact hld 0 (by omega)
  · exact hld 1 (by omega)
  · exact hld 2 (by omega)
  · exact shLevel_honest hr hlen hσ a ha
  · exact hF
  · exact shakeVal_ret.trans shakeVal_addr.symm

/-- The honest frame's hinted cells are the siblings' (`digestSib`). -/
theorem shakeVal_sib {r : ℕ} (hr : r < levels) {j : ℕ} (hj : j < 3) :
    shakeVal k levels node p d sibs (.n (shC k r + j)) =
      (digestSib (sibs.getD r default)).getD j 0 := by
  have hS := shC_succ k r
  have hle : shC k (r + 1) ≤ shC k levels := shC_mono k hr
  rw [shakeVal_lt (show shC k r + j < shA k levels by unfold shA; omega),
    shVal_prep k node d sibs hr (by omega), shPrepW]
  split <;> interval_cases j <;> rfl

/-- **The honest frame's siblings are the siblings given.** -/
theorem shakeSibs_shakeVal (hlen : sibs.length = levels) :
    shakeSibs k levels (shakeVal k levels node p d sibs) = sibs := by
  refine List.ext_getElem (by rw [length_shakeSibs, hlen]) fun r h1 h2 ↦ ?_
  have hr : r < levels := by simpa using h1
  have s0 := shakeVal_sib (k := k) (node := node) (p := p) (d := d) (sibs := sibs) hr (j := 0)
    (by omega)
  have s1 := shakeVal_sib (k := k) (node := node) (p := p) (d := d) (sibs := sibs) hr (j := 1)
    (by omega)
  have s2 := shakeVal_sib (k := k) (node := node) (p := p) (d := d) (sibs := sibs) hr (j := 2)
    (by omega)
  rw [Nat.add_zero] at s0
  rw [getElem_shakeSibs, s0, s1, s2, sibOf_digestSib, List.getD_eq_getElem _ _ h2]

/-! ## The functions -/

/-- **The body holds at the honest frame**, returning the run's address `p`. -/
theorem shakeLevels_complete {C : CallRel} (hlen : sibs.length = levels)
    (hnode : NodeAt rd node d)
    (hF : (Atom.frameAddr (.n (shA k levels)) (shRun k levels)).Holds rd
      (shakeVal k levels node p d sibs)) :
    Stmt.HoldsList C rd (shakeVal k levels node p d sibs) (shakeLevelsT k levels) False
      (fun rs ↦ rs = [p]) := by
  unfold shakeLevelsT
  rw [holdsList_append, holdsList_atoms (shakeLevelsA_atoms k levels)]
  refine ⟨shakeLevelsA_honest hlen hnode hF, ?_⟩
  simp only [Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil]
  rw [shakeVal_ret]

/-- **A function whose body is the template has the call `[node] ↦ [p]`**, for a node that lies at
`node`, a sibling a level, and an address `p` behind which the honest frame's run is read. -/
theorem shakeLevels_rel {f : FnId} {fn : Fn}
    (hf : coreProgram.find? f = some fn) (hp : fn.params = shakeParams)
    (hb : fn.body = shakeLevelsT k levels) (hlen : sibs.length = levels) (hnode : NodeAt rd node d)
    (hF : (Atom.frameAddr (.n (shA k levels)) (shRun k levels)).Holds rd
      (shakeVal k levels node p d sibs)) :
    coreProgram.Rel rd f [node] [p] := by
  refine (rel_iff_sem hf _ _).mpr ⟨shakeVal k levels node p d sibs, ?_, ?_⟩
  · rw [hp]
    show [shakeVal k levels node p d sibs (.n 0)] = [node]
    rw [shakeVal_arg]
  · rw [hb]
    exact shakeLevels_complete hlen hnode hF

end
end LeanVM.Guest.B1.Pcs
