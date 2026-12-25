/-
  LeanVM.Guest.CoreMode.Fam.SlotRun

  The residuals of a callee's reads in its caller's claim table (`cm`, `ml`), from the slots it reads.
-/

module

public import LeanVM.Guest.CoreMode.CoreRes
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Core.Value.Bits
import Mathlib.Tactic.Ring

/-!
# Reads in a claim table, slot by slot

The run `[ghost₀]·g^(S j+d)`, `j < e(hi)`, `S = slotStride`, holds a cell `d` of each slot of a table (`slotSub`). With
the caller's table and count of slots `g^N` as its ghost words, a callee's residuals hold (`cm_holds`) once each cell it
names is in a slot below `N`.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory
open LeanVM.Guest.CoreMode
open LeanVM.Core.Value (gen_pow_eq_ofK)
open LeanVM.Protocol.Verifier (gen)

public section

/-- **A cell in slot `o` of the table `M2` is a cell of its run**, `o` below the bound `N`. -/
theorem slotSub {w : ℕ → E} {o N : ℕ} {M2 : E} {hi : CIdx} (hg : w GB = M2) (hhi : rep ((idxC hi).valW w) = some N)
    (ho : o < N) {c : CCell} (hc : c.valW w = M2 * gen ^ (slotStride * o + c.off % slotStride)) :
    RunSet w ⟨[(GB, 1)], c.off % slotStride⟩ slotStride (idxC (.num 0)) (idxC hi) (c.addrW w) := by
  refine ⟨0, N, o, rep_const (by unfold capE; omega), hhi, Nat.zero_le _, ho, ?_⟩
  unfold CCell.addrW
  rw [hc]
  unfold CCell.valW
  rw [prodW, prodW, pow_one, mul_one, hg, ← gen_pow_eq_ofK, ← gen_pow_eq_ofK]
  refine congrArg (fun x : E ↦ x.limb 0) ?_
  rw [pow_add]; ring

theorem setG_ghost (σ : Val) (gw : List E) (j : ℕ) (hj : j < gw.length) :
    vw (setG σ gw) (GB + j) = gw.getD j 0 := by
  have h := congrArg (·[j]?) (ownG_setG (G := ({ ghosts := gw.length } : HSig)) (σ := σ) (gw := gw) rfl)
  simp only [ownG, List.getElem?_map, List.getElem?_range hj, Option.map_some] at h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using h

/-- **A callee's residuals over its caller's table** (`cmSub`), its ghost words the table `M2` and the count of slots
`g^N`: each cell it names (`cmCell`) is in a slot below `N`. -/
theorem cm_holds {fn : Fn} {σ : Val} {p : CmReads × List ℕ} (hk : cmK fn = some p) {M2 : E} {N : ℕ} (hN : N < 2 ^ 33)
    (h0 : 0 < N) (hrd : ∀ c, cmCell p.1 c = true → ∃ o < N, c.valW (vw (setG σ [M2, gen ^ N])) =
      M2 * gen ^ (slotStride * o + c.off % slotStride)) :
    ∀ x, cmSub fn x = true → x.Holds (setG σ [M2, gen ^ N]) := by
  have hg0 : vw (setG σ [M2, gen ^ N]) GB = M2 := setG_ghost σ [M2, gen ^ N] 0 (by simp)
  have hg1 : vw (setG σ [M2, gen ^ N]) (GB + 1) = gen ^ N := setG_ghost σ [M2, gen ^ N] 1 (by simp)
  have hlim : rep ((idxC (.val (GB + 1))).valW (vw (setG σ [M2, gen ^ N]))) = some N := by
    simp only [idxC, valW_baseC]
    rw [hg1, gen_pow_eq_ofK]
    exact rep_of (by unfold capE; omega)
  intro x hx
  match x, hx with
  | .sub c q, hx =>
    simp only [cmSub, hk, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨hc, rfl⟩ := hx
    obtain ⟨o, ho, he⟩ := hrd c hc
    exact slotSub hg0 hlim ho he
  | .lt a b, hx =>
    simp only [cmSub, hk, Option.isSome_some, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨0, N, rep_const (by unfold capE; omega), hlim, h0⟩
  | .nz _, hx | .subR _ _, hx | .under _ _, hx | .subP _ _, hx => simp [cmSub] at hx

theorem prodW_gaps (w : ℕ → E) (g0 s : ℕ) : ∀ n : ℕ,
    prodW w ((List.range n).map fun i ↦ (g0 + s * i, 1)) = ((List.range n).map fun i ↦ w (g0 + s * i)).prod
  | 0 => by simp [prodW]
  | n + 1 => by
    have happ : ∀ (a b : List (ℕ × ℕ)), prodW w (a ++ b) = prodW w a * prodW w b := by
      intro a b
      induction a with
      | nil => simp [prodW]
      | cons x l ih => simp only [List.cons_append, prodW, ih, mul_assoc]
    rw [List.range_succ, List.map_append, happ, prodW_gaps w g0 s n, List.map_append, List.prod_append]
    simp [prodW]

/-- **A cell past the slots before it** (`walkCell`) at a valuation agreeing with `σ` below `GB`, from the slots of
claims `jj < k`. -/
theorem walkCell_val {σ : Val} {w : ℕ → E} (hw : ∀ k < GB, w k = σ (V.n k)) {k slot g0 s N : ℕ} {M2 : E}
    (hslot : slot < GB) (hgb : g0 + s * k < GB)
    (hrd : ∀ jj < k, ∃ o < N, σ (.n slot) * ((List.range (jj + 1)).map fun i => σ (.n (g0 + s * i))).prod *
      gen ^ (slotStride * jj) = M2 * gen ^ (slotStride * o))
    {c : CCell} (hc : walkCell k slot g0 s c = true) :
    ∃ o < N, c.valW w = M2 * gen ^ (slotStride * o + c.off % slotStride) := by
  simp only [walkCell, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at hc
  obtain ⟨hjj, hcb⟩ := hc
  obtain ⟨o, hoL, ho⟩ := hrd (c.off / slotStride) hjj
  refine ⟨o, hoL, ?_⟩
  have hp : ((List.range (c.off / slotStride + 1)).map fun i => w (g0 + s * i)) =
      (List.range (c.off / slotStride + 1)).map fun i => σ (.n (g0 + s * i)) :=
    List.map_congr_left fun i hi ↦ hw _ (by
      have := Nat.mul_le_mul_left s (show i ≤ k by have := List.mem_range.mp hi; omega)
      omega)
  have hx : gen ^ c.off = gen ^ (slotStride * (c.off / slotStride)) * gen ^ (c.off % slotStride) := by
    rw [← pow_add, Nat.div_add_mod]
  unfold CCell.valW
  rw [hcb, prodW, prodW_gaps, pow_one, hp, hw _ hslot, ← gen_pow_eq_ofK, hx, ← mul_assoc, ho, pow_add, mul_assoc]

end

end LeanVM.Guest.EndExec
