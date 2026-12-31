/-
  LeanVM.Guest.B1.Tables.Vt.Sels

  `verify_tables`' framework claims (the memory and bytecode index extensions, the four column
  values stored in the claim pool with their `g^|point|`, and the pull side's reloads of them), and
  what the block selectors' proofs read: each side's log-sizes, the cells holding them and an
  aligned block's `eqAbove` as its `blockSel`.
-/

module

public import LeanVM.Guest.B1.Tables.Vt.PushPad
public import LeanVM.Guest.B1.Tables.Vt.CountTotal
public import LeanVM.Guest.B1.Tables.Vt.Sort
import LeanVM.Guest.LitRef
import LeanVM.Protocol.EndToEnd.Complete.BusSide
public import LeanVM.Guest.B1.Tables.Vt.SelFw
import LeanVM.Guest.B1.Selectors.Glue
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
public import LeanVM.Protocol.EndToEnd.Complete.BusStack
import LeanVM.Guest.B1.Tables.Vt.Shared
import LeanVM.Guest.B1.Placement.Common

/-!
# The framework's claims

`vt_fw`: `index_mle` at `kb[0]·g` (the public input's block), at `kb[1] = g^log_mem` and at
`kb[0]·g^19` (the bytecode's log-size) give the index extensions of the point's prefixes; the memory's two values and the final memory and
bytecode counts are `claim_pool[0 .. 3]`; the pull side reloads the index values and the memory
values from where the push side left them.

`vtSizesP`, `vtSizesC`: the push and count sides' log-sizes; `vt_kapP`, `vt_kapC`: the cells holding
them; `vt_eqAbove_blockSel`: an aligned block's `eqAbove` is its `blockSel`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-- An `index_mle` arm, dispatched on `g^κ`, over the point at `σ (.n z)`. -/
theorem vt_index_arm {rd : Reader} {σ : Val} {z v r : ℕ} {point : List E} {κ : ℕ}
    (hz : ReadsAt rd (σ (.n z)) point) (hκ : κ ≤ point.length) (hκ34 : κ < 34)
    (hv : σ (.n v) = gen ^ κ)
    (hd : ∃ (j : ℕ) (h : j < vtImNames.length), σ (.n v) = ofK (Parameters.addressOfIndex j) ∧
      coreProgram.Rel rd vtImNames[j] ([V.n z].map σ) ([V.n r].map σ)) :
    σ (.n r) = indexMle (point.take κ) := by
  obtain ⟨j, hj, hjv, hrel⟩ := hd
  have hj34 : j < 34 := by simpa [vtImNames] using hj
  rw [hv, ← gen_pow_eq_ofK] at hjv
  obtain rfl := gen_pow_inj (by omega) (by omega) hjv
  simp only [vtImNames, List.getElem_map, List.getElem_range, List.map_cons, List.map_nil] at hrel
  obtain ⟨zs, hzl, hzr, hval⟩ := index_mle_holds κ hκ34 _ _ _ hrel
  rw [hval, tbReadsAt_unique hzr (tbReadsAt_take hz κ) (by simp; omega)]

/-- **The framework's claims.** -/
theorem vt_fw {rd : Reader} {σ : Val} (h : VtH rd σ) {point : List E}
    (hz : ReadsAt rd (σ (.n (val% «verify_tables» "zeta"))) point) (h1p : 1 ≤ point.length) {lm : ℕ} (hlm : lm ≤ point.length) (hlm34 : lm < 34)
    (h19 : 19 ≤ point.length) (hk0 : σ (.n (val% «verify_tables» "kappa_g@1")) = gen ^ 1) (hk1 : σ (.n (val% «verify_tables» "kb[1]")) = gen ^ lm) (hk2 : σ (.n (val% «verify_tables» "kappa_g@2")) = gen ^ 19) :
    σ (.n (val% «verify_tables» "coord_val@1")) = indexMle (point.take 1) ∧ σ (.n (val% «verify_tables» "coord_vals[368]")) = σ (.n (val% «verify_tables» "coord_val@1")) ∧
      σ (.n (val% «verify_tables» "coord_val@6")) = indexMle (point.take lm) ∧ σ (.n (val% «verify_tables» "coord_vals[373]")) = σ (.n (val% «verify_tables» "coord_val@6")) ∧
      σ (.n (val% «verify_tables» "coord_val@2")) = indexMle (point.take 19) ∧ σ (.n (val% «verify_tables» "coord_vals[374]")) = σ (.n (val% «verify_tables» "coord_val@2")) ∧
      σ (.n (val% «verify_tables» "coord_val@3")) = σ (.n (val% «verify_tables» "x@1")) ∧ σ (.n (val% «verify_tables» "coord_val@4")) = σ (.n (val% «verify_tables» "x@2")) ∧
      σ (.n (val% «verify_tables» "coord_val@5")) = σ (.n (val% «verify_tables» "x@3")) ∧
      LoadHolds rd (σ (.n (val% «verify_tables» "claim_pool"))) 0 (σ (.n (val% «verify_tables» "x@1"))) ∧ LoadHolds rd (σ (.n (val% «verify_tables» "claim_pool"))) 1 (σ (.n (val% «verify_tables» "x@2"))) ∧
      LoadHolds rd (σ (.n (val% «verify_tables» "claim_pool"))) 2 (σ (.n (val% «verify_tables» "x@3"))) ∧ LoadHolds rd (σ (.n (val% «verify_tables» "claim_pool"))) 3 (σ (.n (val% «verify_tables» "x@4"))) ∧
      LoadHolds rd (σ (.n (val% «verify_tables» "claim_pool"))) 4 (σ (.n (val% «verify_tables» "x@5"))) := by
  have d0 := h.dispatchAt (pos% «verify_tables» "coord_vals[4]" - 1) (.n (val% «verify_tables» "kappa_g@1")) vtImNames [.n (val% «verify_tables» "zeta")] [.n (val% «verify_tables» "coord_val@1")] (by decide +kernel)
  have d1 := h.dispatchAt (pos% «verify_tables» "coord_vals[5]" - 1) (.n (val% «verify_tables» "kb[1]")) vtImNames [.n (val% «verify_tables» "zeta")] [.n (val% «verify_tables» "coord_val@6")] (by decide +kernel)
  have d2 := h.dispatchAt (pos% «verify_tables» "coord_vals[10]" - 1) (.n (val% «verify_tables» "kappa_g@2")) vtImNames [.n (val% «verify_tables» "zeta")] [.n (val% «verify_tables» "coord_val@2")] (by decide +kernel)
  have s0 := h.atomAt (pos% «verify_tables» "coord_vals[4]" + 1) (.load (.n (val% «verify_tables» "coord_val@1")) (.n (val% «verify_tables» "block_index_mle")) 1) (by decide +kernel)
  have s1 := h.atomAt (pos% «verify_tables» "coord_vals[5]" + 1) (.load (.n (val% «verify_tables» "coord_val@6")) (.n (val% «verify_tables» "block_index_mle")) 2) (by decide +kernel)
  have s2 := h.atomAt (pos% «verify_tables» "coord_vals[10]" + 1) (.load (.n (val% «verify_tables» "coord_val@2")) (.n (val% «verify_tables» "block_index_mle")) 3) (by decide +kernel)
  have r0 := h.atomAt (pos% «verify_tables» "coord_vals[368]") (.load (.n (val% «verify_tables» "coord_vals[368]")) (.n (val% «verify_tables» "block_index_mle")) 1) (by decide +kernel)
  have r1 := h.atomAt (pos% «verify_tables» "coord_vals[373]") (.load (.n (val% «verify_tables» "coord_vals[373]")) (.n (val% «verify_tables» "block_index_mle")) 2) (by decide +kernel)
  have r2 := h.atomAt (pos% «verify_tables» "coord_vals[374]") (.load (.n (val% «verify_tables» "coord_vals[374]")) (.n (val% «verify_tables» "block_index_mle")) 3) (by decide +kernel)
  have p0 := h.atomAt (pos% «verify_tables» "coord_vals[6]" - 1) (.load (.n (val% «verify_tables» "x@1")) (.n (val% «verify_tables» "claim_pool")) 0) (by decide +kernel)
  have p1 := h.atomAt (pos% «verify_tables» "coord_vals[7]" - 1) (.load (.n (val% «verify_tables» "x@2")) (.n (val% «verify_tables» "claim_pool")) 1) (by decide +kernel)
  have p2 := h.atomAt (pos% «verify_tables» "coord_vals[8]" - 1) (.load (.n (val% «verify_tables» "x@3")) (.n (val% «verify_tables» "claim_pool")) 2) (by decide +kernel)
  have p3 := h.atomAt (pos% «verify_tables» "x@4" + 10) (.load (.n (val% «verify_tables» "x@4")) (.n (val% «verify_tables» "claim_pool")) 3) (by decide +kernel)
  have p4 := h.atomAt (pos% «verify_tables» "x@5" + 10) (.load (.n (val% «verify_tables» "x@5")) (.n (val% «verify_tables» "claim_pool")) 4) (by decide +kernel)
  have q0 := h.atomAt (pos% «verify_tables» "coord_val@3") (.load (.n (val% «verify_tables» "coord_val@3")) (.n (val% «verify_tables» "claim_pool")) 0) (by decide +kernel)
  have q1 := h.atomAt (pos% «verify_tables» "coord_val@4") (.load (.n (val% «verify_tables» "coord_val@4")) (.n (val% «verify_tables» "claim_pool")) 1) (by decide +kernel)
  have q2 := h.atomAt (pos% «verify_tables» "coord_val@5") (.load (.n (val% «verify_tables» "coord_val@5")) (.n (val% «verify_tables» "claim_pool")) 2) (by decide +kernel)
  simp only [Atom.Holds] at s0 s1 s2 r0 r1 r2 p0 p1 p2 p3 p4 q0 q1 q2
  exact ⟨vt_index_arm hz h1p (by norm_num) hk0 d0, loadHolds_unique r0 s0,
    vt_index_arm hz hlm hlm34 hk1 d1, loadHolds_unique r1 s1,
    vt_index_arm hz h19 (by norm_num) hk2 d2, loadHolds_unique r2 s2,
    loadHolds_unique q0 p0, loadHolds_unique q1 p1, loadHolds_unique q2 p2, p0, p1, p2, p3, p4⟩

end
end LeanVM.Guest.B1.Tables

/-!
# The block selectors

Block `b`'s log-size is `kappa_base[BLOCK_KAPPA_SRC[b]]·g^BLOCK_KAPPA_ADJ[b]` in the exponent,
`vtKap lm τ b` (`Sort`), the side's sizes `vtSizesP` (push: the framework's `0, 1, log_mem, 19`, then each
table block at its table's height) and `vtSizesC` (count). `vt_sels`: every push block's selector
(`block_eq_hi[b]`'s copy) is `blockSel (vtSizesP lm τ) |point| b point`, every count block's
`blockSel (vtSizesC τ) |point| b point`, and the running sums are their sums.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (blockSel blockOffset eqAbove_aligned)

@[expose] public section

/-! ## The sizes -/

/-- The push side's log-sizes: the framework's, then the table blocks'. -/
def vtSizesP (lm : ℕ) (τ : ℕ → ℕ) : List ℕ := [0, 1, lm, 19] ++ vtPushPadData.map fun x ↦ τ x.2.1

/-- The count side's log-sizes. -/
def vtSizesC (τ : ℕ → ℕ) : List ℕ := vtCountPadData.map fun x ↦ τ x.2.1

theorem vt_srcP : ∀ i < lit% nTableBlocks, blockKappaSrc.getD (4 + i) 0 = (vtPushPadData.getD i default).2.1 + 2 ∧
    blockKappaAdj (4 + i) = 0 ∧ (vtPushPadData.getD i default).2.1 < 6 := by decide +kernel

theorem vt_srcC : ∀ i < lit% nCountBlocks, blockKappaSrc.getD (lit% countBlock0 + i) 0 = (vtCountPadData.getD i default).2.1 + 2 ∧
    blockKappaAdj (lit% countBlock0 + i) = 0 ∧ (vtCountPadData.getD i default).2.1 < 6 := by decide +kernel

theorem vt_tau_getD (lm : ℕ) (τ : ℕ → ℕ) {t : ℕ} (ht : t < 6) :
    ([0, lm] ++ vtTauList τ).getD (t + 2) 0 = τ t := by
  simp only [List.cons_append, List.nil_append, List.getD_cons_succ]
  rw [List.getD_eq_getElem _ _ (by simp [vtTauList, nTables]; omega)]
  simp [vtTauList]

theorem vtPushPadData_length : vtPushPadData.length = lit% nTableBlocks := rfl

theorem vtCountPadData_length : vtCountPadData.length = lit% nCountBlocks := rfl

/-- The push side's cells hold its sizes. -/
theorem vt_kapP (lm : ℕ) (τ : ℕ → ℕ) {c : ℕ} (hc : c < lit% nSideBlocks) :
    vtKap lm τ c = (vtSizesP lm τ).getD c 0 := by
  rcases Nat.lt_or_ge c 4 with h4 | h4
  · have hs : ∀ c < 4, blockKappaSrc.getD c 0 = [0, 0, 1, 0].getD c 0 ∧
        blockKappaAdj c = [0, 1, 0, 19].getD c 0 := by decide +kernel
    obtain ⟨a0, b0⟩ := hs 0 (by norm_num)
    obtain ⟨a1, b1⟩ := hs 1 (by norm_num)
    obtain ⟨a2, b2⟩ := hs 2 (by norm_num)
    obtain ⟨a3, b3⟩ := hs 3 (by norm_num)
    interval_cases c <;> simp only [vtKap, a0, b0, a1, b1, a2, b2, a3, b3] <;> simp [vtSizesP]
  · obtain ⟨i, rfl⟩ : ∃ i, c = 4 + i := ⟨c - 4, by omega⟩
    obtain ⟨e1, e2, e3⟩ := vt_srcP i (by omega)
    have hi : i < vtPushPadData.length := by rw [vtPushPadData_length]; omega
    rw [vtKap, e1, e2, vt_tau_getD lm τ e3, vtSizesP, List.getD_append_right _ _ _ _ (by simp),
      show 4 + i - [0, 1, lm, 19].length = i by simp]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some, Nat.add_zero]

/-- The count side's cells hold its sizes. -/
theorem vt_kapC (lm : ℕ) (τ : ℕ → ℕ) {c : ℕ} (hc : c < lit% nCountBlocks) :
    vtKap lm τ (lit% countBlock0 + c) = (vtSizesC τ).getD c 0 := by
  obtain ⟨e1, e2, e3⟩ := vt_srcC c hc
  have hi : c < vtCountPadData.length := by rw [vtCountPadData_length]; omega
  rw [vtKap, e1, e2, vt_tau_getD lm τ e3, vtSizesC]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some, Nat.add_zero]

/-- `stackOffsets`' offsets of at most `64` blocks of at most `2^34` are below `2^62`. -/
theorem vt_stackOffsets_lt (sizes : List ℕ) (hl : sizes.length ≤ 64)
    (hs : ∀ b, sizes.getD b 0 ≤ 34) (b : ℕ) : (stackOffsets sizes).1.getD b 0 < 2 ^ 62 := by
  rcases Nat.lt_or_ge b sizes.length with hb | hb
  · set ord := (List.range sizes.length).mergeSort (stackLe (sizes.getD · 0))
    have hperm : ord.Perm (List.range sizes.length) := List.mergeSort_perm _ _
    have hmem : b ∈ ord := hperm.mem_iff.mpr (List.mem_range.mpr hb)
    obtain ⟨r, hr, hrb⟩ := List.getElem_of_mem hmem
    have hlen : ord.length = sizes.length := by rw [hperm.length_eq, List.length_range]
    have e := tb_stackOffsets_fst sizes r (by omega)
    rw [show ord.getD r 0 = b by rw [List.getD_eq_getElem _ _ hr, hrb]] at e
    rw [e, tbPrefixSize]
    have hle : ((ord.take r).map fun i ↦ 2 ^ sizes.getD i 0).sum ≤
        ((ord.take r).map fun i ↦ 2 ^ sizes.getD i 0).length * 2 ^ 34 := by
      apply List.sum_le_length_nsmul
      intro x hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      exact Nat.pow_le_pow_right (by norm_num) (hs i)
    simp only [List.length_map, List.length_take] at hle
    calc _ ≤ min r ord.length * 2 ^ 34 := hle
      _ ≤ 64 * 2 ^ 34 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 62 := by norm_num
  · rw [List.getD_eq_default _ _ (by rw [tb_stackOffsets_length]; exact hb)]
    norm_num

/-- An aligned block's `eqAbove` is its `blockSel`. -/
theorem vt_eqAbove_blockSel (sizes : List ℕ) (b : ℕ) (point : List E) :
    Placement.eqAbove ⟨sizes.getD b 0, (stackOffsets sizes).1.getD b 0⟩ point =
      blockSel sizes point.length b point := by
  rw [eqAbove_aligned]
  rfl

end
end LeanVM.Guest.B1.Tables
