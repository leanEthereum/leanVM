/-
  LeanVM.Guest.B1.Tables.VtC.SSortAll

  `verify_tables`' statements `0 ..< s16.u0.s0#0` hold on the honest valuation: `kappa_base` read, the
  groups' keys and sizes stored, both sides' ranks certified, every push and count block's offset its
  side's `stackOffsets` offset.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.SSort
import LeanVM.Guest.LitRef
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# The block certification's statements, honestly

`vtS_sort`: on a memory holding `dims_g`'s `g^log_mem` and heights, the exponent tables at
`g_squares` and the four group buffers' honest words (`vtGKeyW`, `vtGSizeW`, `vtGBaseW`, `vtGOrdW`),
defined below `2^14`, statements `0 ..< s16.u0.s0#0` hold; `kappa_base` is `dims_g`'s, the group buffers
the allocator's, and the blocks' offsets `g^stackOffsets`
(`vt_side_offsets`: the soundness's side argument, from the ranks' facts).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd
open Finset (range)

@[expose] public section

/-- **Consecutive slices hold**, so does the run they tile. -/
theorem forall_slices {P : Stmt → Prop} (A L : ℕ → ℕ) :
    ∀ n, (∀ k < n, k + 1 < n → A (k + 1) = A k + L k) →
      (∀ k < n, ∀ s ∈ (vtPre.drop (A k)).take (L k), P s) →
      ∀ s ∈ (vtPre.drop (A 0)).take (∑ k ∈ range n, L k), P s
  | 0, _, _ => by simp
  | n + 1, hA, h => by
    have hpos : ∀ k ≤ n, A k = A 0 + ∑ j ∈ range k, L j := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [hA k (by omega) (by omega), ih (by omega), Finset.sum_range_succ, Nat.add_assoc]
    rw [Finset.sum_range_succ]
    refine forall_slice_join (forall_slices A L n (fun k _ hk ↦ hA k (by omega) (by omega))
      (fun k hk ↦ h k (by omega))) ?_
    rw [← hpos n le_rfl]
    exact h n (by omega)

theorem gpow_inv_step {A a B b d : ℕ} (h : A + b = d + 1 + B + a) :
    gen ^ A * (gen ^ a)⁻¹ = gen ^ (d + 1) * (gen ^ B * (gen ^ b)⁻¹) := by
  have e : gen ^ A * gen ^ b = gen ^ (d + 1) * gen ^ B * gen ^ a := by
    rw [← pow_add, h, pow_add, pow_add]
  have ha := gen_pow_ne_zero a
  have hb := gen_pow_ne_zero b
  field_simp
  linear_combination e

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

local notation "σv" => vtσ rd w args

theorem vt_kbList_getD {lm : ℕ} {τ : ℕ → ℕ} {i : ℕ} (hi : i < 7) :
    (gen ^ lm :: (vtTauList τ).map (gen ^ ·)).getD i 0 = gen ^ ([lm] ++ vtTauList τ).getD i 0 := by
  rcases i with _ | i
  · rfl
  · simp only [List.getD_cons_succ, List.singleton_append, vtTauList]
    rw [List.getD_eq_getElem _ _ (by simp [nTables]; omega), List.getD_eq_getElem _ _ (by simp [nTables]; omega)]
    simp

set_option maxRecDepth 100000 in
/-- **`verify_tables`' statements `0 ..< s16.u0.s0#0`, honestly.** -/
theorem vtS_sort (hl : args.length = 16) (hlow : LowDefB 14 rd) {lm : ℕ} {τ : ℕ → ℕ}
    (hlm : lm ≤ 32) (hτ : ∀ t < 6, τ t < 33)
    (hdims : ReadsAt rd (σv (.n (val% «verify_tables» "dims_g"))) (gen ^ lm :: (vtTauList τ).map (gen ^ ·)))
    (hE : ExpTablesAt rd (σv (.n (val% «verify_tables» "g_squares"))))
    (hkeyW : ReadsAt rd (w (val% «verify_tables» "group_key")) (vtGKeyW lm τ))
    (hszW : ReadsAt rd (w (val% «verify_tables» "group_size")) (vtGSizeW lm τ))
    (hbaseW : ReadsAt rd (w (val% «verify_tables» "group_base")) (vtGBaseW lm τ))
    (hordW : ReadsAt rd (w (val% «verify_tables» "group_order")) (vtGOrdW lm τ)) :
    (∀ s ∈ (vtPre.drop 0).take (pos% «verify_tables» "s16.u0.s0#0"), VSH (coreProgram.Rel rd) rd σv s) ∧
      (∀ i < 8, σv (.n ((val% «verify_tables» "kb[0]") + i)) = gen ^ ([0, lm] ++ vtTauList τ).getD i 0) ∧
      (∀ i < 4, σv (.n ((val% «verify_tables» "group_key") + i)) = w ((val% «verify_tables» "group_key") + i)) ∧
      (∀ x < lit% nSideBlocks, σv (.n (vtBoffV x)) =
        gen ^ (stackOffsets ((List.range lit% nSideBlocks).map (vtKap lm τ))).1.getD x 0) ∧
      (∀ x < lit% nCountBlocks, σv (.n (vtBoffV (lit% countBlock0 + x))) =
        gen ^ (stackOffsets ((List.range lit% nCountBlocks).map fun c ↦ vtKap lm τ (lit% countBlock0 + c))).1.getD x 0) := by
  obtain ⟨hsq, hrk, hsd, -⟩ := hE
  -- the prologue
  have hgd : ∀ (n : ℕ) (s : Stmt), stmtsEqb [s] ((vtAt n).take 1) = true →
      GoodS rd vtSL w σv (fixNe s) := fun n s h ↦ vt_goodAt hl n s h
  have hal : ∀ i < 4, σv (.n ((val% «verify_tables» "group_key") + i)) = w ((val% «verify_tables» "group_key") + i) := by
    intro i hi
    interval_cases i
    · exact vt_allocAt hl 8 (k := 26) (by decide +kernel)
    · exact vt_allocAt hl 9 (k := 26) (by decide +kernel)
    · exact vt_allocAt hl 10 (k := 26) (by decide +kernel)
    · exact vt_allocAt hl 11 (k := 26) (by decide +kernel)
  -- `kappa_base`
  have hdimsL : ∀ i < 7, LoadHolds rd (σv (.n (val% «verify_tables» "dims_g"))) i (gen ^ ([lm] ++ vtTauList τ).getD i 0) := by
    intro i hi
    have := hdims i (by simp [vtTauList, nTables]; omega)
    rwa [← List.getD_eq_getElem _ 0, vt_kbList_getD hi] at this
  have hkbR : ∀ i < 7, σv (.n ((val% «verify_tables» "kb[1]") + i)) = gen ^ ([lm] ++ vtTauList τ).getD i 0 ∧
      VSH (coreProgram.Rel rd) rd σv (.atom (.load (.n ((val% «verify_tables» "kb[1]") + i)) (.n (val% «verify_tables» "dims_g")) i)) := by
    intro i hi
    interval_cases i
    · exact vt_readAt hl 1 (by decide +kernel) (by decide +kernel) (hdimsL 0 (by norm_num))
    · exact vt_readAt hl 2 (by decide +kernel) (by decide +kernel) (hdimsL 1 (by norm_num))
    · exact vt_readAt hl 3 (by decide +kernel) (by decide +kernel) (hdimsL 2 (by norm_num))
    · exact vt_readAt hl 4 (by decide +kernel) (by decide +kernel) (hdimsL 3 (by norm_num))
    · exact vt_readAt hl 5 (by decide +kernel) (by decide +kernel) (hdimsL 4 (by norm_num))
    · exact vt_readAt hl 6 (by decide +kernel) (by decide +kernel) (hdimsL 5 (by norm_num))
    · exact vt_readAt hl 7 (by decide +kernel) (by decide +kernel) (hdimsL 6 (by norm_num))
  have hkb : ∀ i < 8, σv (.n ((val% «verify_tables» "kb[0]") + i)) = gen ^ ([0, lm] ++ vtTauList τ).getD i 0 := by
    intro i hi
    rcases i with _ | i
    · rw [vt_constAt hl 0 (e := word 1 0) (by decide +kernel), word_one]; simp
    · have := (hkbR i (by omega)).1
      rw [show val% «verify_tables» "kb[0]" + (i + 1) = val% «verify_tables» "kb[1]" + i by
        show 16 + (i + 1) = 17 + i; omega, this]
      rfl
  have hpro : ∀ s ∈ (vtPre.drop 0).take (pos% «verify_tables» "s12.u0.s1.u0.s2#0"), VSH (coreProgram.Rel rd) rd σv s := by
    refine vt_blockR hl 0 13 [.atom (.load (.n (val% «verify_tables» "kb[1]")) (.n (val% «verify_tables» "dims_g")) 0), .atom (.load (.n (val% «verify_tables» "kb[2]")) (.n (val% «verify_tables» "dims_g")) 1),
      .atom (.load (.n (val% «verify_tables» "kb[3]")) (.n (val% «verify_tables» "dims_g")) 2), .atom (.load (.n (val% «verify_tables» "kb[4]")) (.n (val% «verify_tables» "dims_g")) 3),
      .atom (.load (.n (val% «verify_tables» "kb[5]")) (.n (val% «verify_tables» "dims_g")) 4), .atom (.load (.n (val% «verify_tables» "kb[6]")) (.n (val% «verify_tables» "dims_g")) 5),
      .atom (.load (.n (val% «verify_tables» "kb[7]")) (.n (val% «verify_tables» "dims_g")) 6)] (by decide +kernel) ?_
    intro s hs _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(hkbR 0 (by norm_num)).2, (hkbR 1 (by norm_num)).2, (hkbR 2 (by norm_num)).2,
      (hkbR 3 (by norm_num)).2, (hkbR 4 (by norm_num)).2, (hkbR 5 (by norm_num)).2,
      (hkbR 6 (by norm_num)).2]
  -- the groups
  have hsrc : ∀ k < 16, blockKappaSrc.getD (vtB0 k) 0 < 8 := by decide +kernel
  have hkx : ∀ k < 16, σv (.n (vtKv k)) * gen ^ vtAdj k = gen ^ vtKap lm τ (vtB0 k) := by
    intro k hk
    rw [vtKv, hkb _ (hsrc k hk), ← pow_add, vtKap, vtAdj]
  have hb167 : ∀ k < 16, vtB0 k < lit% nBlocks := by decide +kernel
  have hκ34 : ∀ k < 16, vtKap lm τ (vtB0 k) < 34 := fun k hk ↦ vt_kap_lt lm τ hlm hτ (hb167 k hk)
  have hrkK : ∀ κ < 34, LoadHolds rd (σv (.n (val% «verify_tables» "g_squares")) * gen ^ κ) 178 (gen ^ (κ * rankStride)) := by
    intro κ hκ
    have r1 := hrk κ (by simp [rankKeysList]; exact hκ)
    rw [loadHolds_mul_gen_pow] at r1 ⊢
    rw [Nat.add_comm]
    simpa [rankKeysList] using r1
  have hsqK : ∀ κ < 34, LoadHolds rd (σv (.n (val% «verify_tables» "g_squares")) * gen ^ κ) 0 (gen ^ 2 ^ κ) := by
    intro κ hκ
    have s1 := hsq κ (by simp [gSquaresList]; exact hκ)
    rw [loadHolds_mul_gen_pow, Nat.add_zero]
    simpa [gSquaresList] using s1
  have e36 : σv (.n (val% «verify_tables» "group_key")) = w (val% «verify_tables» "group_key") := hal 0 (by norm_num)
  have e37 : σv (.n (val% «verify_tables» "group_size")) = w (val% «verify_tables» "group_size") := hal 1 (by norm_num)
  have e38 : σv (.n (val% «verify_tables» "group_base")) = w (val% «verify_tables» "group_base") := hal 2 (by norm_num)
  have e39 : σv (.n (val% «verify_tables» "group_order")) = w (val% «verify_tables» "group_order") := hal 3 (by norm_num)
  rw [← e36] at hkeyW
  rw [← e37] at hszW
  rw [← e38] at hbaseW
  rw [← e39] at hordW
  have hgi24 : ∀ k < 16, vtGi k < 26 := by decide +kernel
  have hkeyG : ∀ k < 16, LoadHolds rd (σv (.n (val% «verify_tables» "group_key"))) (vtGi k)
      (gen ^ (vtKap lm τ (vtB0 k) * rankStride) * (gen ^ vtB0 k)⁻¹) := by
    intro k hk
    have := hkeyW (vtGi k) (by simp [vtGKeyW]; exact hgi24 k hk)
    simp only [vtGKeyW, List.getElem_map, List.getElem_range] at this
    exact this
  have hszG : ∀ k < 16, LoadHolds rd (σv (.n (val% «verify_tables» "group_size"))) (vtGi k)
      (gen ^ (vtLen k * 2 ^ vtKap lm τ (vtB0 k))) := by
    intro k hk
    have := hszW (vtGi k) (by simp [vtGSizeW]; exact hgi24 k hk)
    simp only [vtGSizeW, List.getElem_map, List.getElem_range] at this
    exact this
  have hgrp : ∀ k < 16, ∀ s ∈ (vtPre.drop (vtGrpA k)).take (vtGrpL k),
      VSH (coreProgram.Rel rd) rd σv s := fun k hk ↦
    vtc_grps hl hk (hkx k hk) (hrkK _ (hκ34 k hk)) (hsqK _ (hκ34 k hk)) (hkeyG k hk) (hszG k hk)
  have hgP : ∀ s ∈ (vtPre.drop (pos% «verify_tables» "s12.u0.s1.u0.s2#0")).take (span% «verify_tables» "s12.u0.s1.u0.s2#0" "gi@1"), VSH (coreProgram.Rel rd) rd σv s := by
    have := forall_slices vtGrpA vtGrpL 10 (by decide) (fun k hk ↦ hgrp k (by omega))
    rwa [show vtGrpA 0 = pos% «verify_tables» "s12.u0.s1.u0.s2#0" from rfl, show ∑ k ∈ range 10, vtGrpL k = (span% «verify_tables» "s12.u0.s1.u0.s2#0" "gi@1") by decide] at this
  have hgC : ∀ s ∈ (vtPre.drop (pos% «verify_tables» "s12.u1.s1.u18.s2#0")).take (span% «verify_tables» "s12.u1.s1.u18.s2#0" "gi@11"), VSH (coreProgram.Rel rd) rd σv s := by
    have := forall_slices (fun k ↦ vtGrpA (10 + k)) (fun k ↦ vtGrpL (10 + k)) 6 (by decide)
      (fun k hk ↦ hgrp (10 + k) (by omega))
    rwa [show vtGrpA (10 + 0) = pos% «verify_tables» "s12.u1.s1.u18.s2#0" from rfl,
      show ∑ k ∈ range 6, vtGrpL (10 + k) = (span% «verify_tables» "s12.u1.s1.u18.s2#0" "gi@11") by decide] at this
  -- the exponent tables' sides
  have hsideT : ∀ e < 26, LoadHolds rd (σv (.n (val% «verify_tables» "g_squares"))) (212 + e) (word (vtGroupSide e) 0) := by
    intro e he
    have := hsd e (by simp [sideTabList]; exact he)
    rw [loadHolds_mul_gen_pow] at this
    rw [← vt_sideTab_getD e he, List.getD_eq_getElem _ _ (by simp [sideTabList]; exact he)]
    exact this
  -- one side's ranks
  have hside : ∀ s0 ∈ [0, 2], ∀ r < vtGm s0,
      LoadHolds rd (σv (.n (val% «verify_tables» "g_squares")) * gen ^ (vtG0 s0 + vtPi lm τ s0 r)) 212 (word s0 0) := by
    intro s0 hs0 r hr
    have hp := vtPi_lt (lm := lm) (τ := τ) hr
    rw [loadHolds_mul_gen_pow, Nat.add_comm]
    have := hsideT (vtG0 s0 + vtPi lm τ s0 r) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0
      rcases hs0 with rfl | rfl <;> simp [vtG0, vtGm] at hp ⊢ <;> omega)
    convert this using 2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0
    rcases hs0 with rfl | rfl <;> simp [vtG0, vtGm, vtGroupSide] at hp ⊢ <;> omega
  have hkeyR : ∀ s0 ∈ [0, 2], ∀ r < vtGm s0, LoadHolds rd
      (σv (.n (val% «verify_tables» "group_key")) * gen ^ (vtG0 s0 + vtPi lm τ s0 r)) 0
      (gen ^ (vtKg lm τ (vtG0 s0 + vtPi lm τ s0 r) * rankStride) *
        (gen ^ blockGroupStart.getD (vtG0 s0 + vtPi lm τ s0 r) 0)⁻¹) := by
    intro s0 hs0 r hr
    have hp := vtPi_lt (lm := lm) (τ := τ) hr
    have hlt : vtG0 s0 + vtPi lm τ s0 r < 26 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0
      rcases hs0 with rfl | rfl <;> simp [vtG0, vtGm] at hp ⊢ <;> omega
    rw [loadHolds_mul_gen_pow, Nat.add_zero]
    have := hkeyW _ (by simp [vtGKeyW]; exact hlt)
    simp only [vtGKeyW, List.getElem_map, List.getElem_range] at this
    exact this
  have hszR : ∀ s0 ∈ [0, 2], ∀ r < vtGm s0, LoadHolds rd
      (σv (.n (val% «verify_tables» "group_size")) * gen ^ (vtG0 s0 + vtPi lm τ s0 r)) 0
      (gen ^ vtGsz lm τ (vtG0 s0 + vtPi lm τ s0 r)) := by
    intro s0 hs0 r hr
    have hp := vtPi_lt (lm := lm) (τ := τ) hr
    have hlt : vtG0 s0 + vtPi lm τ s0 r < 26 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0
      rcases hs0 with rfl | rfl <;> simp [vtG0, vtGm] at hp ⊢ <;> omega
    rw [loadHolds_mul_gen_pow, Nat.add_zero]
    have := hszW _ (by simp [vtGSizeW]; exact hlt)
    simp only [vtGSizeW, List.getElem_map, List.getElem_range] at this
    exact this
  have hbaseR : ∀ s0 ∈ [0, 2], ∀ r < vtGm s0, LoadHolds rd
      (σv (.n (val% «verify_tables» "group_base")) * gen ^ (vtG0 s0 + vtPi lm τ s0 r)) 0
      (gen ^ ∑ r' ∈ range r, vtGsz lm τ (vtG0 s0 + vtPi lm τ s0 r')) := by
    intro s0 hs0 r hr
    have hp := vtPi_lt (lm := lm) (τ := τ) hr
    have hrho := vtRho_pi (lm := lm) (τ := τ) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0
    rw [loadHolds_mul_gen_pow, Nat.add_zero]
    rcases hs0 with rfl | rfl
    · have hlt : vtPi lm τ 0 r < 10 := by simpa [vtGm] using hp
      have := hbaseW (vtG0 0 + vtPi lm τ 0 r) (by simp [vtGBaseW, vtG0]; omega)
      simp only [vtGBaseW, List.getElem_map, List.getElem_range, vtG0, ↓reduceIte, Nat.zero_add,
        hlt] at this
      simp only [vtG0, ↓reduceIte, Nat.zero_add] at hrho ⊢
      rw [hrho, vtGP] at this
      simpa only [vtG0, ↓reduceIte, Nat.zero_add] using this
    · have hlt : vtPi lm τ 2 r < 6 := by simpa [vtGm] using hp
      have := hbaseW (vtG0 2 + vtPi lm τ 2 r) (by simp [vtGBaseW, vtG0]; omega)
      simp only [vtGBaseW, List.getElem_map, List.getElem_range, vtG0,
        show (2 : ℕ) ≠ 0 by norm_num, ↓reduceIte, show ¬ (20 + vtPi lm τ 2 r < 10) by omega,
        show ¬ (20 + vtPi lm τ 2 r < 20) by omega, Nat.add_sub_cancel_left] at this
      simp only [vtG0, show (2 : ℕ) ≠ 0 by norm_num, ↓reduceIte] at hrho ⊢
      rw [hrho, vtGP] at this
      simpa only [vtG0, show (2 : ℕ) ≠ 0 by norm_num, ↓reduceIte] using this
  have hstepR : ∀ s0 ∈ [0, 2], ∀ r, r + 1 < vtGm s0 → ∃ d ≤ (rankKeyBound - 1),
      gen ^ (vtKg lm τ (vtG0 s0 + vtPi lm τ s0 r) * rankStride) *
        (gen ^ blockGroupStart.getD (vtG0 s0 + vtPi lm τ s0 r) 0)⁻¹ =
      gen ^ (d + 1) * (gen ^ (vtKg lm τ (vtG0 s0 + vtPi lm τ s0 (r + 1)) * rankStride) *
        (gen ^ blockGroupStart.getD (vtG0 s0 + vtPi lm τ s0 (r + 1)) 0)⁻¹) := by
    intro s0 hs0 r hr
    have hp1 := vtPi_lt (lm := lm) (τ := τ) (s := s0) (r := r) (by omega)
    have hp2 := vtPi_lt (lm := lm) (τ := τ) (s := s0) hr
    obtain ⟨hle, htie⟩ := vtPi_adj (lm := lm) (τ := τ) (s := s0) hr
    have hmono : ∀ s1 ∈ [0, 2], ∀ i < vtGm s1, ∀ j < vtGm s1, i < j →
        blockGroupStart.getD (vtG0 s1 + i) 0 < blockGroupStart.getD (vtG0 s1 + j) 0 := by
      decide +kernel
    have hbg : ∀ s1 ∈ [0, 2], ∀ i < vtGm s1, blockGroupStart.getD (vtG0 s1 + i) 0 < lit% nBlocks := by
      decide +kernel
    have hkg : ∀ i < 26, vtKg lm τ i < 34 := by
      intro i hi
      exact vt_kap_lt lm τ hlm hτ (by
        have : ∀ i < 26, blockGroupStart.getD i 0 < lit% nBlocks := by decide +kernel
        exact this i hi)
    have hlt1 : vtG0 s0 + vtPi lm τ s0 r < 26 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0
      rcases hs0 with rfl | rfl <;> simp [vtG0, vtGm] at hp1 ⊢ <;> omega
    have hk1 := hkg _ hlt1
    have hb1 := hbg s0 hs0 _ hp1
    have hb2 := hbg s0 hs0 _ hp2
    have hcase : blockGroupStart.getD (vtG0 s0 + vtPi lm τ s0 r) 0 <
          blockGroupStart.getD (vtG0 s0 + vtPi lm τ s0 (r + 1)) 0 ∨
        vtKg lm τ (vtG0 s0 + vtPi lm τ s0 (r + 1)) < vtKg lm τ (vtG0 s0 + vtPi lm τ s0 r) := by
      rcases Nat.lt_or_ge (vtKg lm τ (vtG0 s0 + vtPi lm τ s0 (r + 1)))
        (vtKg lm τ (vtG0 s0 + vtPi lm τ s0 r)) with h | h
      · exact Or.inr h
      · exact Or.inl (hmono s0 hs0 _ hp1 _ hp2 (htie (by omega)))
    generalize vtKg lm τ (vtG0 s0 + vtPi lm τ s0 r) = A at *
    generalize vtKg lm τ (vtG0 s0 + vtPi lm τ s0 (r + 1)) = B at *
    generalize blockGroupStart.getD (vtG0 s0 + vtPi lm τ s0 r) 0 = a at *
    generalize blockGroupStart.getD (vtG0 s0 + vtPi lm τ s0 (r + 1)) 0 = b at *
    refine ⟨A * rankStride + b - (B * rankStride + a) - 1, ?_, gpow_inv_step ?_⟩
    · rcases hcase with h | h
      · simp only [rankStride, rankKeyBound] at *; omega
      · have : (B + 1) * rankStride ≤ A * rankStride := Nat.mul_le_mul_right _ h
        simp only [rankStride, rankKeyBound] at *; omega
    · rcases hcase with h | h
      · simp only [rankStride] at *; omega
      · have : (B + 1) * rankStride ≤ A * rankStride := Nat.mul_le_mul_right _ h
        simp only [rankStride] at *; omega
  have hk0 : ∀ gi : ℕ, gen ^ (vtKg lm τ gi * rankStride) * (gen ^ blockGroupStart.getD gi 0)⁻¹ ≠ 0 :=
    fun gi ↦ mul_ne_zero (gen_pow_ne_zero _) (inv_ne_zero (gen_pow_ne_zero _))
  have hordP : ∀ r < 10, LoadHolds rd (σv (.n (val% «verify_tables» "group_order"))) (0 + r) (gen ^ (vtG0 0 + vtPi lm τ 0 r)) := by
    intro r hr
    have := hordW r (by simp [vtGOrdW]; omega)
    simp only [vtGOrdW, List.getElem_map, List.getElem_range, hr, ↓reduceIte] at this
    simpa [vtG0] using this
  have hordC : ∀ r < 6, LoadHolds rd (σv (.n (val% «verify_tables» "group_order"))) (20 + r) (gen ^ (vtG0 2 + vtPi lm τ 2 r)) := by
    intro r hr
    have := hordW (20 + r) (by simp [vtGOrdW]; omega)
    simp only [vtGOrdW, List.getElem_map, List.getElem_range,
      show ¬ (20 + r < 10) by omega, show ¬ (20 + r < 20) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left] at this
    simpa [vtG0] using this
  have hgiR : ∀ s0 ∈ [0, 2], ∀ r < vtGm s0, vtG0 s0 + vtPi lm τ s0 r ≤ 25 := by
    intro s0 hs0 r hr
    have hp := vtPi_lt (lm := lm) (τ := τ) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0
    rcases hs0 with rfl | rfl <;> simp [vtG0, vtGm] at hp ⊢ <;> omega
  have m0 : (0 : ℕ) ∈ [0, 2] := by simp
  have m2 : (2 : ℕ) ∈ [0, 2] := by simp
  obtain ⟨rP, fP⟩ := side_ok (m := 10) hl hlow (by norm_num) (by norm_num) vtPush0_check
    vtPush_check (by decide +kernel) (by decide +kernel)
    (fun r ↦ vtG0 0 + vtPi lm τ 0 r)
    (fun r ↦ gen ^ (vtKg lm τ (vtG0 0 + vtPi lm τ 0 r) * rankStride) *
      (gen ^ blockGroupStart.getD (vtG0 0 + vtPi lm τ 0 r) 0)⁻¹)
    (fun r ↦ vtGsz lm τ (vtG0 0 + vtPi lm τ 0 r)) hordP (hgiR 0 m0) (hside 0 m0) (hkeyR 0 m0)
    (hszR 0 m0) (hbaseR 0 m0) (hstepR 0 m0) (fun _ _ ↦ hk0 _)
  obtain ⟨rC, fC⟩ := side_ok (m := 6) hl hlow (by norm_num) (by norm_num) vtCount0_check
    vtCount_check (by decide +kernel) (by decide +kernel)
    (fun r ↦ vtG0 2 + vtPi lm τ 2 r)
    (fun r ↦ gen ^ (vtKg lm τ (vtG0 2 + vtPi lm τ 2 r) * rankStride) *
      (gen ^ blockGroupStart.getD (vtG0 2 + vtPi lm τ 2 r) 0)⁻¹)
    (fun r ↦ vtGsz lm τ (vtG0 2 + vtPi lm τ 2 r)) hordC (hgiR 2 m2) (hside 2 m2) (hkeyR 2 m2)
    (hszR 2 m2) (hbaseR 2 m2) (hstepR 2 m2) (fun _ _ ↦ hk0 _)
  -- the groups' block offsets
  have hsS : ∀ k < 16, Atom.load (.n ((vtBoffData.getD k default).2.2.2 - 1))
      (.n ((vtBoffData.getD k default).2.2.2 - 2)) (vtBoffData.getD k default).2.2.1 ∉ vtSL ∧
      Atom.load (.n (vtBoffData.getD k default).2.2.2) (.n (val% «verify_tables» "group_base")) (vtGi k) ∉ vtSL ∧
      (vtBoffData.getD k default).2.1 + 2 < (vtBoffData.getD k default).2.2.2 ∧
      14 < (vtBoffData.getD k default).2.2.2 := by decide +kernel
  have hbo : ∀ k < 16, (∀ st ∈ vtBoffT (vtBoffData.getD k default).2.1
        (vtBoffData.getD k default).2.2.1 (vtGi k) (vtBoffData.getD k default).2.2.2 (vtLen k),
        VSH (coreProgram.Rel rd) rd σv st) ∧
      LoadHolds rd (σv (.n (val% «verify_tables» "group_base"))) (vtGi k) (σv (.n (vtBoffData.getD k default).2.2.2)) ∧
      σv (.n ((vtBoffData.getD k default).2.2.2 - 1)) = gen ^ 2 ^ vtKap lm τ (vtB0 k) ∧
      ∀ i < vtLen k - 1, σv (.n ((vtBoffData.getD k default).2.2.2 + 1 + i)) =
        σv (.n ((vtBoffData.getD k default).2.2.2 + i)) *
          σv (.n ((vtBoffData.getD k default).2.2.2 - 1)) := by
    intro k hk
    obtain ⟨hkv, hoff, -⟩ := vtBoffData_kv k hk
    obtain ⟨s1, s2, h1, h2⟩ := hsS k hk
    have hg := vt_goodL (rd := rd) (w := w) hl _ _ (vtPre_drop _ ▸ vtBoff_check k hk)
    have hst : LoadHolds rd (σv (.n (val% «verify_tables» "g_squares")) * σv (.n (vtBoffData.getD k default).2.1))
        (vtBoffData.getD k default).2.2.1 (gen ^ 2 ^ vtKap lm τ (vtB0 k)) := by
      rw [hkv, hoff, vtKv, hkb _ (hsrc k hk), loadHolds_mul_gen_pow]
      have := hsq _ (by simp [gSquaresList]; exact hκ34 k hk)
      simpa [gSquaresList, vtKap, vtAdj] using this
    have hb := hbaseW (vtGi k) (by simp [vtGBaseW]; exact hgi24 k hk)
    obtain ⟨hall, e1, e2, hch⟩ := boff_ok (C := coreProgram.Rel rd) h1 h2 hg s1 s2 hst hb
    refine ⟨hall, by rw [e2]; exact hb, e1, fun i hi ↦ by rw [hch i hi, e1]⟩
  have hboS : ∀ k < 16, ∀ s ∈ (vtPre.drop (vtBoffData.getD k default).1).take (vtLen k + 2),
      VSH (coreProgram.Rel rd) rd σv s := by
    intro k hk s hs
    have e := stmtsEqb_sound (vtPre_drop _ ▸ vtBoff_check k hk)
    have hlen : (vtBoffT (vtBoffData.getD k default).2.1 (vtBoffData.getD k default).2.2.1
        (vtGi k) (vtBoffData.getD k default).2.2.2 (vtLen k)).length = vtLen k + 2 := by
      have : 1 ≤ vtLen k := by
        have : ∀ k < 16, 1 ≤ vtLen k := by decide +kernel
        exact this k hk
      simp [vtBoffT]; omega
    rw [hlen] at e
    exact (hbo k hk).1 s (by rw [e]; exact hs)
  have hbP : ∀ s ∈ (vtPre.drop (pos% «verify_tables» "step@1~0")).take (span% «verify_tables» "step@1~0" "s12.u1.s1.u18.s2#0"), VSH (coreProgram.Rel rd) rd σv s := by
    have := forall_slices (fun k ↦ (vtBoffData.getD k default).1) (fun k ↦ vtLen k + 2) 10
      (by decide +kernel) (fun k hk ↦ hboS k (by omega))
    rwa [show (vtBoffData.getD 0 default).1 = pos% «verify_tables» "step@1~0" from rfl,
      show ∑ k ∈ range 10, (vtLen k + 2) = (span% «verify_tables» "step@1~0" "s12.u1.s1.u18.s2#0") by decide +kernel] at this
  have hbC : ∀ s ∈ (vtPre.drop (pos% «verify_tables» "step@10~0")).take (span% «verify_tables» "step@10~0" "s16.u0.s0#0"), VSH (coreProgram.Rel rd) rd σv s := by
    have := forall_slices (fun k ↦ (vtBoffData.getD (10 + k) default).1) (fun k ↦ vtLen (10 + k) + 2) 6
      (by decide +kernel) (fun k hk ↦ hboS (10 + k) (by omega))
    rwa [show (vtBoffData.getD (10 + 0) default).1 = pos% «verify_tables» "step@10~0" from rfl,
      show ∑ k ∈ range 6, (vtLen (10 + k) + 2) = (span% «verify_tables» "step@10~0" "s16.u0.s0#0") by decide +kernel] at this
  -- the offsets
  have hG : ∀ k < 16, (∃ key, LoadHolds rd (σv (.n (val% «verify_tables» "group_key"))) (vtGi k) key ∧
      key * gen ^ vtB0 k = gen ^ (vtKap lm τ (vtB0 k) * rankStride)) ∧
      LoadHolds rd (σv (.n (val% «verify_tables» "group_size"))) (vtGi k) (gen ^ (vtLen k * 2 ^ vtKap lm τ (vtB0 k))) := fun k hk ↦
    ⟨⟨_, hkeyG k hk, by rw [mul_assoc, inv_mul_cancel₀ (gen_pow_ne_zero _), mul_one]⟩, hszG k hk⟩
  have hB : ∀ k < 16, LoadHolds rd (σv (.n (val% «verify_tables» "group_base"))) (vtGi k)
        (σv (.n (vtBoffData.getD k default).2.2.2)) ∧
      σv (.n ((vtBoffData.getD k default).2.2.2 - 1)) = gen ^ 2 ^ vtKap lm τ (vtB0 k) ∧
      ∀ i < vtLen k - 1, σv (.n ((vtBoffData.getD k default).2.2.2 + 1 + i)) =
        σv (.n ((vtBoffData.getD k default).2.2.2 + i)) *
          σv (.n ((vtBoffData.getD k default).2.2.2 - 1)) := fun k hk ↦ (hbo k hk).2
  have hP := vt_side_offsets hκ34 hG hB hsideT 0 0 0 10 lit% nSideBlocks (val% «verify_tables» "gi@1") 0 (by norm_num) (by norm_num)
    (fun r hr ↦ (fP r hr).1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have hC := vt_side_offsets hκ34 hG hB hsideT lit% countBlock0 20 10 6 lit% nCountBlocks (val% «verify_tables» "gi@11") 2 (by norm_num) (by norm_num)
    (fun r hr ↦ (fC r hr).1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  simp only [Nat.zero_add] at hP
  refine ⟨?_, hkb, hal, hP, hC⟩
  have j1 := forall_slice_join (a := 0) (l1 := pos% «verify_tables» "s12.u0.s1.u0.s2#0") (l2 := span% «verify_tables» "s12.u0.s1.u0.s2#0" "gi@1") hpro hgP
  have j2 := forall_slice_join (a := 0) (l1 := pos% «verify_tables» "gi@1") (l2 := 175) j1 rP
  have j3 := forall_slice_join (a := 0) (l1 := pos% «verify_tables» "step@1~0")
    (l2 := span% «verify_tables» "step@1~0" "s12.u1.s1.u18.s2#0") j2 hbP
  have j4 := forall_slice_join (a := 0) (l1 := pos% «verify_tables» "s12.u1.s1.u18.s2#0")
    (l2 := span% «verify_tables» "s12.u1.s1.u18.s2#0" "gi@11") j3 hgC
  have j5 := forall_slice_join (a := 0) (l1 := pos% «verify_tables» "gi@11") (l2 := 103) j4 rC
  exact forall_slice_join (a := 0) (l1 := pos% «verify_tables» "step@10~0")
    (l2 := span% «verify_tables» "step@10~0" "s16.u0.s0#0") j5 hbC

end

end
end LeanVM.Guest.B1.Tables
