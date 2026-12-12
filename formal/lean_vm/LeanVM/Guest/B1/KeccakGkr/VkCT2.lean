/-
  LeanVM.Guest.B1.KeccakGkr.VkCT2

  `verify_keccak`'s head and first claim's record on its layout.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCT1
public import LeanVM.Guest.B1.KeccakGkr.VkCE
public import LeanVM.Guest.B1.KeccakGkr.VkCF
import LeanVM.Guest.B1.KeccakGkr.VkCA
import LeanVM.Guest.B1.KeccakGkr.VkChecks
import LeanVM.Guest.B1.KeccakGkr.VkFirst
import LeanVM.Guest.B1.KeccakGkr.LayerCG
import LeanVM.Guest.B1.KeccakGkr.Lib
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import LeanVM.Protocol.Verifier.EqKernel

/-!
# The head and the first record, on the layout

`mem_vkT_*`: the body's sections are in it; `noPin_*`: past the head, no statement pins a bit.
`ct_hf`: on the layout, the honest valuation satisfies the head and the first claim's record, and
gives the values the rest reads: `pack_g`, the padding run, the segment's permutation's run and
challenge `r0`, the committed word, `rho·g^τ`, the segment's weights, the opening's records' size.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The sections -/

theorem mem_vkT_head {s : Stmt} (hs : s ∈ vkHeadT) : s ∈ vkT := by
  unfold vkT
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ hs)))))

theorem mem_vkT_first {s : Stmt} (hs : s ∈ vkFirstT) : s ∈ vkT := by
  unfold vkT
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ hs)))))

theorem mem_vkT_steps {s : Stmt} (hs : s ∈ vkStepsT) : s ∈ vkT := by
  unfold vkT
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ hs))))

theorem mem_vkT_open {s : Stmt} (hs : s ∈ vkOpenT) : s ∈ vkT := by
  unfold vkT
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs)))

theorem mem_vkT_sl {s : Stmt} (hs : s ∈ slSec) : s ∈ vkT := by
  unfold vkT
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs))

/-- The challenge of the slices' last permutation. -/
abbrev slChT : List Stmt := challengeT (.n (slP 726 15)) (.n (slP 726 15 + 1)) (slP 726 15 + 13)

theorem mem_vkT_ch {s : Stmt} (hs : s ∈ slChT) : s ∈ vkT := by
  unfold vkT
  exact List.mem_append_left _ (List.mem_append_right _ hs)

theorem noPin_ch {s : Stmt} (hs : s ∈ slChT) : pinB s = false := by
  simp only [slChT, challengeT, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> rfl

theorem mem_vkT_fin {s : Stmt} (hs : s ∈ vkFinT) : s ∈ vkT := by
  unfold vkT
  exact List.mem_append_right _ hs

theorem vk_noPins : (vkFirstT ⧺ vkStepsT ⧺ slSec ⧺ vkFinT).all (fun s ↦ !pinB s) = true := by
  decide +kernel

private theorem noPin_of {s : Stmt} (hs : s ∈ vkFirstT ⧺ vkStepsT ⧺ slSec ⧺ vkFinT) : pinB s = false := by
  simpa using List.all_eq_true.mp vk_noPins s hs

theorem noPin_first {s : Stmt} (hs : s ∈ vkFirstT) : pinB s = false :=
  noPin_of (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hs)))

theorem noPin_steps {s : Stmt} (hs : s ∈ vkStepsT) : pinB s = false :=
  noPin_of (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs)))

theorem noPin_sl {s : Stmt} (hs : s ∈ slSec) : pinB s = false :=
  noPin_of (List.mem_append_left _ (List.mem_append_right _ hs))

theorem noPin_fin {s : Stmt} (hs : s ∈ vkFinT) : pinB s = false :=
  noPin_of (List.mem_append_right _ hs)

namespace VkData

variable {D : VkData} {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {rd : Reader} {A : VkAt} {fp : ℕ}
  {fps : List ℕ} {outs : List (List E × Main.Layout)} {dems : List Main.Layout}

/-! ## Words of the buffers -/

theorem cw0_length (h : D.Ok) (rhoE wtsE : ℕ) : (D.cw0 rhoE wtsE).length = 22 := by
  simp [cw0, c0_mu h]

/-- The first claim's record, at the claims' buffer's start. -/
theorem ct_cw0 (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems) {j : ℕ} (hj : j < 22) :
    LoadHolds rd (ptr (D.b92 fs fp)) j ((D.cw0 A.rhoE A.wtsE).getD j 0) := by
  have hC := ct_b84 hc
  rw [List.take_of_length_le (by rw [claims_len h]), claims] at hC
  have := ClaimLay.getD_load hC (k := j) (by rw [List.length_append, cw0_length h]; omega)
  rwa [List.getD_append _ _ _ _ (by rw [cw0_length h]; exact hj)] at this

/-- The instance's equality table: level `t` at `2^t - 2`. -/
theorem vkEqTab_getD {rs : List E} (hrs : rs.length = 4) {t : ℕ} (ht1 : 1 ≤ t) (ht4 : t ≤ 4) {i : ℕ}
    (hi : i < 2 ^ t) : (vkEqTab rs 4).getD (2 ^ t - 2 + i) 0 = (eqKernel (rs.take t)).getD i 0 := by
  have hl : ∀ t ≤ 4, (eqKernel (rs.take t)).length = 2 ^ t := fun t ht ↦ by
    rw [eqKernel_length, List.length_take, hrs, Nat.min_eq_left ht]
  have eT : vkEqTab rs 4 =
      eqKernel (rs.take 1) ++ (eqKernel (rs.take 2) ++ (eqKernel (rs.take 3) ++ eqKernel (rs.take 4))) := by
    simp [vkEqTab, List.range_succ]
  have R : ∀ (a b : List E) (n : ℕ), (a ++ b).getD (a.length + n) 0 = b.getD n 0 := fun a b n ↦ by
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  rw [eT]
  interval_cases t
  · rw [List.getD_append _ _ _ _ (by rw [hl 1 (by norm_num)]; simpa using hi)]; simp
  · rw [show 2 ^ 2 - 2 + i = (eqKernel (rs.take 1)).length + i by rw [hl 1 (by norm_num)]; norm_num, R,
      List.getD_append _ _ _ _ (by rw [hl 2 (by norm_num)]; exact hi)]
  · rw [show 2 ^ 3 - 2 + i = (eqKernel (rs.take 1)).length + ((eqKernel (rs.take 2)).length + i) by
      rw [hl 1 (by norm_num), hl 2 (by norm_num)]; simp only [Nat.reducePow, Nat.reduceSub]; omega, R, R,
      List.getD_append _ _ _ _ (by rw [hl 3 (by norm_num)]; exact hi)]
  · rw [show 2 ^ 4 - 2 + i = (eqKernel (rs.take 1)).length + ((eqKernel (rs.take 2)).length +
      ((eqKernel (rs.take 3)).length + i)) by
      rw [hl 1 (by norm_num), hl 2 (by norm_num), hl 3 (by norm_num)]; simp only [Nat.reducePow, Nat.reduceSub]
      omega, R, R, R]

theorem c0_value : D.c0.value = D.committed + challengeOf D.s0.perm * D.outv := by
  have he1 := (eqKernel1 (challengeOf D.s0.perm)).2
  simp only [c0, keccakFirstClaim, keccakSegments_eq, Nat.reduceSub, output]
  rw [show D.q.1 = [challengeOf D.s0.perm] from rfl, he1]

/-! ## The head and the first record -/

/-- **The head and the first claim's record on the layout**, and the values they give. -/
theorem ct_hf (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    D.σA fs cert rd A fp outs (.n 11) = gen ^ (D.τ - 4) ∧ PadRunOk (D.σA fs cert rd A fp outs) 62 ∧
    RunOf (D.σA fs cert rd A fp outs) (vRun 67 13) D.s0.perm ∧
    D.σA fs cert rd A fp outs (.n 83) = D.committed ∧
    D.σA fs cert rd A fp outs (.n 56) = ptr (A.rhoE + D.τ) ∧
    D.σA fs cert rd A fp outs (.n 169) = 1 + challengeOf D.s0.perm ∧
    D.σA fs cert rd A fp outs (.n 170) = challengeOf D.s0.perm ∧
    D.σA fs cert rd A fp outs (.n 52) = gen ^ (5 * D.ny) ∧
    ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd (D.σA fs cert rd A fp outs) (vkHeadT ⧺ vkFirstT) next kret := by
  have hτ1 := h.1
  have hτ2 := h.2.1
  have hchL := h.2.2.1
  obtain ⟨p0, p1, p2, p3, p4, -, p6, -, -, -⟩ := σA_params (D := D) (fs := fs) (cert := cert) (rd := rd)
    (A := A) (fp := fp) (outs := outs)
  have gd : ∀ s ∈ vkT, pinB s = false →
      GoodS rd vkSt (D.w fs cert fp outs) (D.σA fs cert rd A fp outs) s := fun s hs hp ↦ σA_good hs hp
  have e92 := ct_σ84 (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A) (fp := fp) (outs := outs)
  have e96 := ct_σ88 (D := D) (fs := fs) (cert := cert) (rd := rd) (A := A) (fp := fp) (outs := outs)
  set σ := D.σA fs cert rd A fp outs with hσd
  -- the bits of `y`
  have hbits : ∀ j < 5, σ (.n (14 + j)) = bitE ((D.τ - 3).testBit j) := by
    intro j hj
    have hgb : GoodS rd vkSt (D.w fs cert fp outs) σ
        (.atom (.hint (.bitsExp (.n 13) 5 (.stack [.n 14, .n 15, .n 16, .n 17, .n 18])))) :=
      gd _ (mem_vkT_head (by simp [vkHeadT, vkBitsT])) rfl
    have e := hgb (.n (14 + j)) (by interval_cases j <;> simp)
    rw [e]
    exact w_bits hj
  -- the head
  have hcur : LoadHolds rd (σ (.n 1)) 0 D.committed := by
    rw [p1]; simpa [xs] using ct_cur hc 0 (by simp [xs])
  obtain ⟨h11, -, -, -, h56, hpad, hrun, h82, h83, -, H⟩ := vkHead_complete (C := fun _ _ _ ↦ True)
    (fun s hs hp ↦ gd s (mem_vkT_head hs) hp) hτ1 hτ2 p2 hbits (S0 := D.S)
    (by rw [p0]; exact ptrAt_of_readsAt (ct_fs hc)) hcur
  -- `rho` and the segment's challenge at `rho·g^τ`
  have hRl : (D.chis.take D.τ).length = D.τ := by simp; omega
  obtain ⟨hRA, hRB⟩ := readsAt_append.mp (ct_rho hc)
  have hseg : LoadHolds rd (ptr (A.rhoE + D.τ)) 0 (challengeOf D.s0.perm) := by
    have := hRB 0 (by simp [Fs.squeezeN])
    rw [hRl, ptr_mul_gen_pow] at this
    simpa [Fs.squeezeN, Fs.squeeze] using this
  have e56 : σ (.n 56) = ptr (A.rhoE + D.τ) := by rw [h56, p3, ptr_mul_gen_pow]
  have l82 : LoadHolds rd (σ (.n 56)) 0 (σ (.n 82)) := by rw [e56, h82]; exact hseg
  -- the first record
  have hrs4 : (D.inst.take 4).length = 4 := inst4 h
  have hrs : ∀ t < 4, LoadHolds rd (σ (.n 3)) t ((D.inst.take 4).getD t 0) := fun t ht ↦ by
    rw [p3, List.getD_eq_getElem _ _ (by omega)]
    have := hRA t (by omega)
    simpa [inst, List.getElem_take] using this
  have htab : ∀ t, 1 ≤ t → t ≤ 4 → ∀ i < 2 ^ t,
      LoadHolds rd (σ (.n 96)) (2 ^ t - 2 + i) ((eqKernel ((D.inst.take 4).take t)).getD i 0) := by
    intro t ht1 ht4 i hi
    have hT := ct_b88 hc
    rw [List.take_of_length_le (by rw [vkEqTab_len h])] at hT
    have hlt : 2 ^ t - 2 + i < 30 := by
      have : 2 ^ t ≤ 16 := by
        calc 2 ^ t ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) ht4
          _ = 16 := by norm_num
      have : 2 ≤ 2 ^ t := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht1
      omega
    rw [e96, ← vkEqTab_getD hrs4 ht1 ht4 hi]
    exact ClaimLay.getD_load hT (by rw [vkEqTab_len h]; exact hlt)
  have hmuL := c0_mu h
  obtain ⟨h169, h170, HF⟩ := vkFirst_complete (C := fun _ _ _ ↦ True)
    (fun s hs ↦ gd s (mem_vkT_first hs) (noPin_first hs)) hrs4 hrs (r0 := challengeOf D.s0.perm)
    (by rw [e56]; exact hseg) htab
    (by rw [e92, h83, p6]; simpa [cw0, ← c0_value] using ct_cw0 h hc (j := 0) (by norm_num))
    (by rw [e92]; simpa [cw0, c0, keccakFirstClaim, sumE_eqKernel] using ct_cw0 h hc (j := 1) (by norm_num))
    (by rw [e92, p3, ptr_mul_gen_pow]; simpa [cw0] using ct_cw0 h hc (j := 2) (by norm_num))
    (by rw [e92, p4]; simpa [cw0] using ct_cw0 h hc (j := 3) (by norm_num))
    (fun i hi ↦ by
      rw [e92]
      have := ct_cw0 h hc (j := 6 + i) (by omega)
      rwa [cw0, List.getD_append_right _ _ _ _ (by simp), show 6 + i - [D.c0.value, sumE D.c0.mu,
        ptr (A.rhoE + 4), ptr A.wtsE, 0, 0].length = i by simp] at this)
  -- the opening's records' size
  have g' : ∀ a, Stmt.atom a ∈ vkRoundsT → pinB (.atom a) = false → Good rd vkSt (D.w fs cert fp outs) σ a :=
    fun a ha hp ↦ gd _ (mem_vkT_head (List.mem_append_left _ (List.mem_append_right _ ha))) hp
  have c48 : σ (.n 48) = word 2 0 := g' (.const (.n 48) _) (by simp [vkRoundsT]) rfl
  have m49 := mulG (by norm_num) (by norm_num) (g' (.mul (.n 49) (.n 11) (.n 48)) (by simp [vkRoundsT]) rfl)
  have m50 := mulG (by norm_num) (by norm_num) (g' (.mul (.n 50) (.n 49) (.n 49)) (by simp [vkRoundsT]) rfl)
  have m51 := mulG (by norm_num) (by norm_num) (g' (.mul (.n 51) (.n 50) (.n 50)) (by simp [vkRoundsT]) rfl)
  have m52 := mulG (by norm_num) (by norm_num) (g' (.mul (.n 52) (.n 51) (.n 49)) (by simp [vkRoundsT]) rfl)
  have e49 : σ (.n 49) = gen ^ D.ny := by
    rw [m49, h11, c48, word_gen, ← pow_succ, show D.τ - 4 + 1 = D.ny by simp only [ny]; omega]
  have e52 : σ (.n 52) = gen ^ (5 * D.ny) := by
    rw [m52, m51, m50, e49]; ring
  refine ⟨h11, hpad, hrun, h83, e56, h169, h170, e52, fun hn ↦ ?_⟩
  rw [holdsList_append]
  exact H l82 (HF hn)

end VkData

end
end LeanVM.Guest.B1.VerifySub
