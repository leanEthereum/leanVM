/-
  LeanVM.Guest.B1.Tables.Vt.SelsAll

  `verify_tables`' block selectors, all of them: the push side's framework and table blocks and
  the count side's blocks, each the specification's `blockSel` of its side's log-sizes, and the
  sides' selector sums.
-/

module

public import LeanVM.Guest.B1.Tables.Vt.Sels
import LeanVM.Guest.LitRef
import LeanVM.Guest.B1.Tables.Vt.SelFw
import LeanVM.Guest.B1.Tables.Vt.Shared
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
public import LeanVM.Guest.B1.Tables.Vt.SelBlock
import Clean.Circuit.Explicit

/-!
# All the block selectors

`vt_sels`: when `kappa_base` (frame variables `18 .. 25`) holds `1`, `g^log_mem` and the tables'
heights `g^τ`, the point fits the memory and bytecode blocks, the push side's four framework
selectors and the table block selectors are `blockSel (vtSizesP log_mem τ)`, the count side's are
`blockSel (vtSizesC τ)`, and `selector_sum` is each side's sum.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (blockSel)
open Finset

@[expose] public section

/-- A list's sum through its indices. -/
theorem vt_sum_map_range {α : Type} [Inhabited α] (g : α → E) :
    ∀ l : List α, (l.map g).sum = ∑ i ∈ range l.length, g (l.getD i default)
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.sum_cons, vt_sum_map_range g l, List.length_cons,
      sum_range_succ']
    simp [add_comm]

theorem vtSizesP_length (lm : ℕ) (τ : ℕ → ℕ) : (vtSizesP lm τ).length = lit% nSideBlocks := by
  simp [vtSizesP, vtPushPadData_length]

theorem vtSizesC_length (τ : ℕ → ℕ) : (vtSizesC τ).length = lit% nCountBlocks := by
  simp [vtSizesC, vtCountPadData_length]

/-- The push side's sizes, block by block. -/
theorem vt_sizesP_eq (lm : ℕ) (τ : ℕ → ℕ) : (List.range lit% nSideBlocks).map (vtKap lm τ) = vtSizesP lm τ := by
  apply List.ext_getElem (by rw [List.length_map, List.length_range, vtSizesP_length])
  intro c h1 h2
  simp only [List.length_map, List.length_range] at h1
  rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 h2, vt_kapP lm τ h1]

/-- The count side's sizes, block by block. -/
theorem vt_sizesC_eq (lm : ℕ) (τ : ℕ → ℕ) :
    (List.range lit% nCountBlocks).map (fun c ↦ vtKap lm τ (lit% countBlock0 + c)) = vtSizesC τ := by
  apply List.ext_getElem (by rw [List.length_map, List.length_range, vtSizesC_length])
  intro c h1 h2
  simp only [List.length_map, List.length_range] at h1
  rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 h2, vt_kapC lm τ h1]

theorem vtSizesP_le (lm : ℕ) (τ : ℕ → ℕ) (hlm : lm ≤ 32) (hτ : ∀ t < 6, τ t < 33) (b : ℕ) :
    (vtSizesP lm τ).getD b 0 ≤ 34 := by
  rcases Nat.lt_or_ge b lit% nSideBlocks with hb | hb
  · rw [← vt_kapP lm τ hb]; have := vt_kap_lt lm τ hlm hτ (b := b) (by omega); omega
  · rw [List.getD_eq_default _ _ (by rw [vtSizesP_length]; exact hb)]; omega

theorem vtSizesC_le (lm : ℕ) (τ : ℕ → ℕ) (hlm : lm ≤ 32) (hτ : ∀ t < 6, τ t < 33) (b : ℕ) :
    (vtSizesC τ).getD b 0 ≤ 34 := by
  rcases Nat.lt_or_ge b lit% nCountBlocks with hb | hb
  · rw [← vt_kapC lm τ hb]; have := vt_kap_lt lm τ hlm hτ (b := lit% countBlock0 + b) (by omega); omega
  · rw [List.getD_eq_default _ _ (by rw [vtSizesC_length]; exact hb)]; omega

/-- The push table blocks' data: block `4 + i`, its table, its copy, the running sum's chain. -/
theorem vt_pushSel_data : ∀ i < lit% nTableBlocks,
    (vtPushSel.getD i default).1 = 4 + i ∧
    (vtPushSel.getD i default).2.2.2.1 = (vtPushPadData.getD i default).2.1 ∧
    (vtPushPadData.getD i default).2.1 < 6 ∧
    vtSelCopy (vtPushSel.getD i default).2.2.1 (vtPushSel.getD i default).2.2.2.1
      (vtPushSel.getD i default).2.2.2.2 = (vtPushPadData.getD i default).2.2.1 ∧
    (vtPushSel.getD i default).2.2.2.2 = some (if i = 0 then val% «verify_tables» "selector_sum@2" else
      vtSelSum (vtPushSel.getD (i - 1) default).2.2.1 (vtPushSel.getD (i - 1) default).2.2.2.1
        (vtPushSel.getD (i - 1) default).2.2.2.2) := by decide +kernel

/-- The count blocks' data. -/
theorem vt_countSel_data : ∀ i < lit% nCountBlocks,
    (vtCountSel.getD i default).1 = lit% countBlock0 + i ∧
    (vtCountSel.getD i default).2.2.2.1 = (vtCountPadData.getD i default).2.1 ∧
    (vtCountPadData.getD i default).2.1 < 6 ∧
    vtSelCopy (vtCountSel.getD i default).2.2.1 (vtCountSel.getD i default).2.2.2.1
      (vtCountSel.getD i default).2.2.2.2 = (vtCountPadData.getD i default).2.2.1 ∧
    (vtCountSel.getD i default).2.2.2.2 = (if i = 0 then none else
      some (vtSelSum (vtCountSel.getD (i - 1) default).2.2.1
        (vtCountSel.getD (i - 1) default).2.2.2.1 (vtCountSel.getD (i - 1) default).2.2.2.2)) := by
  decide +kernel

theorem vt_pushSel_last : vtSelSum (vtPushSel.getD (lit% (nTableBlocks - 1)) default).2.2.1
    (vtPushSel.getD (lit% (nTableBlocks - 1)) default).2.2.2.1 (vtPushSel.getD (lit% (nTableBlocks - 1)) default).2.2.2.2 = val% «verify_tables» "selector_sum@58" := by decide

theorem vt_countSel_last : vtSelSum (vtCountSel.getD (lit% (nCountBlocks - 1)) default).2.2.1
    (vtCountSel.getD (lit% (nCountBlocks - 1)) default).2.2.2.1 (vtCountSel.getD (lit% (nCountBlocks - 1)) default).2.2.2.2 = val% «verify_tables» "selector_sum@164" := by
  decide

/-- A running sum: each step adds its term to the previous step's sum. -/
theorem vt_running_sum (S : ℕ → E) (prev : ℕ → E) (x : ℕ → E) (s0 : E) (n : ℕ)
    (hstep : ∀ i < n, S i = prev i + x i) (h0 : prev 0 = s0)
    (hchain : ∀ i, 0 < i → i < n → prev i = S (i - 1)) :
    ∀ k < n, S k = s0 + ∑ i ∈ range (k + 1), x i := by
  intro k hk
  induction k with
  | zero => rw [hstep 0 hk, h0]; simp
  | succ k ih =>
    rw [hstep (k + 1) hk, hchain (k + 1) (by omega) hk, Nat.add_sub_cancel, ih (by omega),
      sum_range_succ _ (k + 1)]
    ring

section
variable {μ : ℕ} (hμ : μ ≤ 32) (Lm : MemoryImage μ)
include hμ

/-- **All the block selectors.** -/
theorem vt_sels {rd : Reader} (hrd : rd = Lm.read) {σ : Val} (h : VtH rd σ)
    {point : List E}
    (hz : ReadsAt rd (σ (.n (val% «verify_tables» "zeta"))) point) (hmu : σ (.n (val% «verify_tables» "g_bus_mu")) = gen ^ point.length)
    (hml : point.length < 33) (hE : ExpTablesAt rd (σ (.n (val% «verify_tables» "g_squares"))))
    (hidxc : ReadsAt rd (σ (.n (val% «verify_tables» "idxc_tab"))) idxcList) {lm : ℕ}
    (hlm : lm ≤ 32) {τ : ℕ → ℕ} (hτ : ∀ t < 6, τ t < 33)
    (hkb : ∀ i < 8, σ (.n ((val% «verify_tables» "kb[0]") + i)) = gen ^ ([0, lm] ++ vtTauList τ).getD i 0) :
    1 ≤ point.length ∧ lm ≤ point.length ∧ 19 ≤ point.length ∧
      σ (.n (val% «verify_tables» "eq_hi@1")) = blockSel (vtSizesP lm τ) point.length 0 point ∧
      σ (.n (val% «verify_tables» "eq_hi@2")) = blockSel (vtSizesP lm τ) point.length 1 point ∧
      σ (.n (val% «verify_tables» "eq_mem")) = blockSel (vtSizesP lm τ) point.length 2 point ∧
      σ (.n (val% «verify_tables» "eq_hi@3")) = blockSel (vtSizesP lm τ) point.length 3 point ∧
      σ (.n (val% «verify_tables» "block_eq_hi[0]")) = σ (.n (val% «verify_tables» "eq_hi@1")) ∧ σ (.n (val% «verify_tables» "block_eq_hi[1]")) = σ (.n (val% «verify_tables» "eq_hi@2")) ∧ σ (.n (val% «verify_tables» "eq_mem_push")) = σ (.n (val% «verify_tables» "eq_mem")) ∧ σ (.n (val% «verify_tables» "block_eq_hi[2]")) = σ (.n (val% «verify_tables» "eq_hi@3")) ∧
      (∀ i < lit% nTableBlocks, σ (.n (vtPushPadData.getD i default).2.2.1) =
        blockSel (vtSizesP lm τ) point.length (4 + i) point) ∧
      σ (.n (val% «verify_tables» "selector_sum@58")) = σ (.n (val% «verify_tables» "eq_hi@1")) + σ (.n (val% «verify_tables» "eq_hi@2")) + σ (.n (val% «verify_tables» "eq_mem")) + σ (.n (val% «verify_tables» "eq_hi@3")) +
        (vtPushPadData.map fun x ↦ σ (.n x.2.2.1)).sum ∧
      (∀ i < lit% nCountBlocks, σ (.n (vtCountPadData.getD i default).2.2.1) =
        blockSel (vtSizesC τ) point.length i point) ∧
      σ (.n (val% «verify_tables» "selector_sum@164")) = (vtCountPadData.map fun x ↦ σ (.n x.2.2.1)).sum := by
  have hsq : ReadsAt rd (σ (.n (val% «verify_tables» "g_squares"))) gSquaresList := hE.1
  obtain ⟨hoP, hoC⟩ := vt_sort hμ Lm hrd h hlm hτ hkb hE
  rw [vt_sizesP_eq] at hoP
  rw [vt_sizesC_eq] at hoC
  have hobP : ∀ b, (stackOffsets (vtSizesP lm τ)).1.getD b 0 < 2 ^ 62 :=
    vt_stackOffsets_lt _ (by rw [vtSizesP_length]; norm_num) (vtSizesP_le lm τ hlm hτ)
  have hobC : ∀ b, (stackOffsets (vtSizesC τ)).1.getD b 0 < 2 ^ 62 :=
    vt_stackOffsets_lt _ (by rw [vtSizesC_length]; norm_num) (vtSizesC_le lm τ hlm hτ)
  have hz1 := vt_zeta1 h hz hmu (by omega)
  have hidxc : ∀ t < 34, LoadHolds rd (σ (.n (val% «verify_tables» "idxc_tab"))) t (1 + gen ^ 2 ^ t) :=
    fun t ht => by simpa [idxcList] using hidxc t (by simp [idxcList]; exact ht)
  have hkbt : ∀ t < 6, σ (.n ((val% «verify_tables» "kb[2]") + t)) = gen ^ τ t := fun t ht => by
    have := hkb (2 + t) (by omega)
    rwa [show val% «verify_tables» "kb[0]" + (2 + t) = val% «verify_tables» "kb[2]" + t by omega, Nat.add_comm 2 t, vt_tau_getD lm τ ht] at this
  -- the framework blocks
  have k0 : σ (.n (val% «verify_tables» "kb[0]")) = gen ^ (vtSizesP lm τ).getD 0 0 := hkb 0 (by norm_num)
  have e0 : σ (.n (val% «verify_tables» "kb[0]")) = 1 := by simpa using hkb 0 (by norm_num)
  have k1 : σ (.n (val% «verify_tables» "kappa_g@1")) = gen ^ (vtSizesP lm τ).getD 1 0 := by
    rw [vt_fw1_kappa h, e0, one_mul]; rfl
  have k2 : σ (.n (val% «verify_tables» "kb[1]")) = gen ^ (vtSizesP lm τ).getD 2 0 := hkb 1 (by norm_num)
  have k3 : σ (.n (val% «verify_tables» "kappa_g@2")) = gen ^ (vtSizesP lm τ).getD 3 0 := by
    rw [vt_fw3_kappa h, e0, one_mul]; rfl
  have f0 := vt_fwblock hμ Lm hrd h vtFw0_check hmu hml hz1 hidxc k0 (by simp [vtSizesP])
    (hoP 0 (by norm_num)) (hobP 0)
  have f1 := vt_fwblock hμ Lm hrd h vtFw1_check hmu hml hz1 hidxc k1 (by simp [vtSizesP])
    (hoP 1 (by norm_num)) (hobP 1)
  have f2 := vt_fwblock hμ Lm hrd h vtFw2_check hmu hml hz1 hidxc k2 (by simp [vtSizesP]; omega)
    (hoP 2 (by norm_num)) (hobP 2)
  have f3 := vt_fwblock hμ Lm hrd h vtFw3_check hmu hml hz1 hidxc k3 (by simp [vtSizesP])
    (hoP 3 (by norm_num)) (hobP 3)
  simp only [Option.isNone_none, Option.isNone_some, ↓reduceIte, Bool.false_eq_true,
    Nat.reduceAdd, vt_eqAbove_blockSel] at f0 f1 f2 f3
  obtain ⟨-, s0, c0, -⟩ := f0
  obtain ⟨l1, s1, c1, u1⟩ := f1
  obtain ⟨l2, s2, c2, u2⟩ := f2
  obtain ⟨l3, s3, c3, u3⟩ := f3
  simp only [vtSizesP, List.cons_append, List.getD_cons_succ, List.getD_cons_zero] at l1 l2 l3
  -- the shared tables
  have hsh : ∀ t < 6, ∃ d, σ (.n (vtShLen t)) = gen ^ d ∧ point.length = d + τ t ∧
      RunTables rd (σ (.n (vtEqV t))) (σ (.n (vtGV t))) d
        (point.drop (τ t)) ((point.map (1 + ·)).drop (τ t)) ((gSquaresList.drop (τ t)).take d) :=
    fun t ht => vt_shared hμ Lm hrd h hz hmu hml hz1 hsq ht (hτ t ht) (hkbt t ht)
  -- a table block's selector
  have hblk : ∀ {sizes : List ℕ} {b c w t : ℕ} {prev : Option ℕ} {pos : ℕ},
      stmtsEqb (vtSelT w b t prev)
        ((vtAt pos).take (vtSelT w b t prev).length) = true →
      t < 6 → sizes.getD c 0 = τ t → (∀ b, (stackOffsets sizes).1.getD b 0 < 2 ^ 62) →
      σ (.n (vtBoffV b)) = gen ^ (stackOffsets sizes).1.getD c 0 →
      σ (.n (vtSelE w t)) = blockSel sizes point.length c point ∧
        σ (.n (vtSelCopy w t prev)) = σ (.n (vtSelE w t)) ∧
        σ (.n (vtSelSum w t prev)) = (match prev with | none => 0 | some p => σ (.n p)) +
          σ (.n (vtSelE w t)) := by
    intro sizes b c w t prev pos hc ht hsz hob hoff
    obtain ⟨d, hdv, hpl, hrun⟩ := hsh t ht
    obtain ⟨e1, e2, e3⟩ := vt_selblock hμ Lm hrd h hc hpl (by have := hτ t ht; omega) hdv
      hrun hoff (hob c)
    rw [← hsz, vt_eqAbove_blockSel] at e1
    exact ⟨e1, e2, e3⟩
  -- the push table blocks
  have hP : ∀ i < lit% nTableBlocks,
      σ (.n (vtSelE (vtPushSel.getD i default).2.2.1 (vtPushSel.getD i default).2.2.2.1)) =
        blockSel (vtSizesP lm τ) point.length (4 + i) point ∧
      σ (.n (vtPushPadData.getD i default).2.2.1) = σ (.n (vtSelE (vtPushSel.getD i default).2.2.1
        (vtPushSel.getD i default).2.2.2.1)) ∧
      σ (.n (vtSelSum (vtPushSel.getD i default).2.2.1 (vtPushSel.getD i default).2.2.2.1
        (vtPushSel.getD i default).2.2.2.2)) =
        σ (.n (if i = 0 then val% «verify_tables» "selector_sum@2" else vtSelSum (vtPushSel.getD (i - 1) default).2.2.1
          (vtPushSel.getD (i - 1) default).2.2.2.1 (vtPushSel.getD (i - 1) default).2.2.2.2)) +
        σ (.n (vtSelE (vtPushSel.getD i default).2.2.1 (vtPushSel.getD i default).2.2.2.1)) := by
    intro i hi
    obtain ⟨d1, d2, d3, d4, d5⟩ := vt_pushSel_data i hi
    have hsz : (vtSizesP lm τ).getD (vtPushSel.getD i default).1 0 =
        τ (vtPushSel.getD i default).2.2.2.1 := by
      rw [d1, d2, ← vt_kapP lm τ (by omega)]
      obtain ⟨e1, e2, e3⟩ := vt_srcP i hi
      rw [vtKap, e1, e2, vt_tau_getD lm τ e3, Nat.add_zero]
    obtain ⟨e1, e2, e3⟩ := hblk (c := (vtPushSel.getD i default).1)
      (vtPushSel_check i (by rw [show vtPushSel.length = lit% nTableBlocks from rfl]; exact hi))
      (by rw [d2]; exact d3) hsz hobP (by rw [d1]; exact hoP _ (by omega))
    rw [d1] at e1
    rw [d4] at e2
    refine ⟨e1, e2, ?_⟩
    rw [e3, d5]
  -- the count blocks
  have hC : ∀ i < lit% nCountBlocks,
      σ (.n (vtSelE (vtCountSel.getD i default).2.2.1 (vtCountSel.getD i default).2.2.2.1)) =
        blockSel (vtSizesC τ) point.length i point ∧
      σ (.n (vtCountPadData.getD i default).2.2.1) = σ (.n (vtSelE (vtCountSel.getD i default).2.2.1
        (vtCountSel.getD i default).2.2.2.1)) ∧
      σ (.n (vtSelSum (vtCountSel.getD i default).2.2.1 (vtCountSel.getD i default).2.2.2.1
        (vtCountSel.getD i default).2.2.2.2)) =
        (if i = 0 then 0 else σ (.n (vtSelSum (vtCountSel.getD (i - 1) default).2.2.1
          (vtCountSel.getD (i - 1) default).2.2.2.1
          (vtCountSel.getD (i - 1) default).2.2.2.2))) +
        σ (.n (vtSelE (vtCountSel.getD i default).2.2.1 (vtCountSel.getD i default).2.2.2.1)) := by
    intro i hi
    obtain ⟨d1, d2, d3, d4, d5⟩ := vt_countSel_data i hi
    have hsz : (vtSizesC τ).getD i 0 = τ (vtCountSel.getD i default).2.2.2.1 := by
      rw [d2, ← vt_kapC lm τ hi]
      obtain ⟨e1, e2, e3⟩ := vt_srcC i hi
      rw [vtKap, e1, e2, vt_tau_getD lm τ e3, Nat.add_zero]
    obtain ⟨e1, e2, e3⟩ := hblk (c := i)
      (vtCountSel_check i (by rw [show vtCountSel.length = lit% nCountBlocks from rfl]; exact hi))
      (by rw [d2]; exact d3) hsz hobC (by rw [d1]; exact hoC i hi)
    rw [d4] at e2
    refine ⟨e1, e2, ?_⟩
    rw [e3, d5]
    split_ifs <;> rfl
  -- the sums
  have hsumP := vt_running_sum (fun i ↦ σ (.n (vtSelSum (vtPushSel.getD i default).2.2.1
      (vtPushSel.getD i default).2.2.2.1 (vtPushSel.getD i default).2.2.2.2)))
    (fun i ↦ σ (.n (if i = 0 then val% «verify_tables» "selector_sum@2" else vtSelSum (vtPushSel.getD (i - 1) default).2.2.1
      (vtPushSel.getD (i - 1) default).2.2.2.1 (vtPushSel.getD (i - 1) default).2.2.2.2)))
    (fun i ↦ σ (.n (vtPushPadData.getD i default).2.2.1)) (σ (.n (val% «verify_tables» "selector_sum@2"))) lit% nTableBlocks
    (fun i hi ↦ by rw [(hP i hi).2.2, (hP i hi).2.1]) (by simp)
    (fun i h0 _ ↦ by simp [show i ≠ 0 by omega]) lit% (nTableBlocks - 1) (by norm_num)
  have hsumC := vt_running_sum (fun i ↦ σ (.n (vtSelSum (vtCountSel.getD i default).2.2.1
      (vtCountSel.getD i default).2.2.2.1 (vtCountSel.getD i default).2.2.2.2)))
    (fun i ↦ if i = 0 then 0 else σ (.n (vtSelSum (vtCountSel.getD (i - 1) default).2.2.1
      (vtCountSel.getD (i - 1) default).2.2.2.1 (vtCountSel.getD (i - 1) default).2.2.2.2)))
    (fun i ↦ σ (.n (vtCountPadData.getD i default).2.2.1)) 0 lit% nCountBlocks
    (fun i hi ↦ by rw [(hC i hi).2.2, (hC i hi).2.1]) (by simp)
    (fun i h0 _ ↦ by simp [show i ≠ 0 by omega]) lit% (nCountBlocks - 1) (by norm_num)
  simp only [vt_pushSel_last] at hsumP
  simp only [vt_countSel_last] at hsumC
  refine ⟨l1, l2, l3, s0, s1, s2, s3, c0, c1, c2, c3,
    fun i hi ↦ (hP i hi).2.1.trans (hP i hi).1, ?_, fun i hi ↦ (hC i hi).2.1.trans (hC i hi).1, ?_⟩
  · rw [hsumP, u3, u2, u1, vt_sum_map_range, vtPushPadData_length]
  · rw [hsumC, vt_sum_map_range, vtCountPadData_length, zero_add]

end

end
end LeanVM.Guest.B1.Tables
