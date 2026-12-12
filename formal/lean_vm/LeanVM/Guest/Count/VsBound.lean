/-
  LeanVM.Guest.Count.VsBound

  **`verify_sub`'s words per child at the deployed instance**, at the child's opening arm:
  `vsFixed + osC (μ - 20)` (`vsBoundAt_eq`), its callees' bounds written out by the kernel
  (`kernel_lit`, through the lookups by index, `Count.Fast`), so that no number here changes
  with the guest; `open_stacked`'s per arm is `osC` (`Count/VsOsAll.lean`).
-/

module

public import LeanVM.Guest.Count.VsMax
public import LeanVM.Guest.Count.VsWordsOs
public import LeanVM.Guest.KernelLit
public import LeanVM.Guest.Data.NameStrings

namespace LeanVM.Guest.Count

open LeanVM.Guest.B1.Whir

@[expose] public section

/-- `g_power_of_word`'s words. -/
kernel_lit vsBg : ℕ := wSBFast fn_idx% «g_power_of_word»

theorem bg_eq : vsWords.Bg = vsBg := by
  show wSB fn_idx% «g_power_of_word» = _
  rw [← vsBg_eq, wSBFast_eq]

/-- The frames `verify_sub`'s bound names. -/
kernel_lit fsVs : ℕ := fsFast fn_idx% «verify_sub»
kernel_lit fsL0 : ℕ := fsFast fn_idx% «log2_ceil_in_the_exponent__L0_L34»
kernel_lit fsAsg : ℕ := fsFast fn_idx% «assert_small_g_power»
kernel_lit fsRst : ℕ := fsFast fn_idx% «ring_switch_target»
kernel_lit fsCp : ℕ := fsFast fn_idx% «certify_placement»
kernel_lit fsL16 : ℕ := fsFast fn_idx% «log2_ceil_in_the_exponent__L16_L34»
kernel_lit fsLp : ℕ := fsFast fn_idx% «verify_sub_loop0»

theorem vs_frames : B2C.fs fn_idx% «verify_sub» = fsVs ∧ B2C.fs fn_idx% «log2_ceil_in_the_exponent__L0_L34» = fsL0 ∧
    B2C.fs fn_idx% «assert_small_g_power» = fsAsg ∧ B2C.fs fn_idx% «ring_switch_target» = fsRst ∧
    B2C.fs fn_idx% «certify_placement» = fsCp ∧ B2C.fs fn_idx% «log2_ceil_in_the_exponent__L16_L34» = fsL16 ∧
    B2C.fs fn_idx% «verify_sub_loop0» = fsLp := by
  rw [← fsVs_eq, ← fsL0_eq, ← fsAsg_eq, ← fsRst_eq, ← fsCp_eq, ← fsL16_eq, ← fsLp_eq, fsFast_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The statically bounded callees' words: the opening message, the squeeze dispatch's largest
arm, `keccak_claims`. -/
kernel_lit wOm : ℕ := wSBFast fn_idx% «opening_message__L1_L1»
kernel_lit wSq : ℕ := B1.VerifySub.armMax wSBFast B1.VerifySub.squeezeNames
kernel_lit wKc : ℕ := wSBFast fn_idx% «keccak_claims»

theorem vs_static : wSB fn_idx% «opening_message__L1_L1» = wOm ∧
    B1.VerifySub.armMax wSB B1.VerifySub.squeezeNames = wSq ∧ wSB fn_idx% «keccak_claims» = wKc := by
  rw [← wOm_eq, ← wSq_eq, ← wKc_eq, wSBFast_eq]
  exact ⟨rfl, rfl, rfl⟩

/-- The bus grind dispatch's largest arm. -/
kernel_lit busGrindMaxV : ℕ := B1.VerifySub.busGrindMax fsFast

theorem busGrindMax_eq : B1.VerifySub.busGrindMax B2C.fs = busGrindMaxV := by
  rw [← busGrindMaxV_eq, fsFast_eq]

/-- **`verify_sub`'s words per child but `open_stacked`'s**: its frame and buffers, and its
callees' bounds in call order (`B1.VerifySub.vsBsWith`). -/
kernel_lit vsFixed : ℕ :=
  fsVs + B1.VerifySub.vsOwnBufs + (vsBg + vsBg + (fsL0 + 2 * fsAsg) + (fsCp + B1.Tables.cpSizes.sum) + (fsL16 + 2 * fsAsg) +
    wSq + wOm + busGrindMaxV + vbgMaxV + vtMaxV + (32 * vsWords.Krho + fsLp) + wKc + vkBoundV +
    (fsRst + B1.VerifySub.rstBufs + vsWords.B14) + termBoundV)

/-- The bound's sum regrouped, over variables: regrouped at the callees' literal bounds, the kernel
adds them in unary. -/
private theorem vsSum_eq (s0 s1 bg l0 asg cp c l16 sq om bus vbg vt lp kc vk rst rb b14 x tb : ℕ) :
    s0 + s1 + [bg, bg, l0 + 2 * asg, cp + c, l16 + 2 * asg, sq, om, bus, vbg, vt, lp, kc, vk, rst + rb + b14, x,
      tb].sum =
    s0 + s1 + (bg + bg + (l0 + 2 * asg) + (cp + c) + (l16 + 2 * asg) + sq + om + bus + vbg + vt + lp + kc + vk +
      (rst + rb + b14) + tb) + x := by
  simp only [List.sum_cons, List.sum_nil]
  omega

/-- **`verify_sub`'s words for a child of stack log `μ`** at the deployed instance: `vsFixed` and
`open_stacked` at the arm (`osC`), whatever the rate. -/
theorem vsBoundAt_eq (μ r : ℕ) :
    B1.VerifySub.vsBoundAt vsWordsOs B1.VerifySub.vkBound μ r = vsFixed + osC (μ - 20) := by
  rewrite [B1.VerifySub.vsBoundAt.eq_1, B1.VerifySub.vsBsAt.eq_1, B1.VerifySub.vsBsWith.eq_1,
    show vsWordsOs.Bnd = wSBos from rfl, osBosAt_eq,
    show vsWordsOs.toVsWords = vsWords from rfl, vbgMax_eq, vtMax_eq, bg_eq,
    vkBound_eq, termBound_eq, show vsWords.Kst = wSB from rfl, ← vsFixed_eq]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := vs_frames
  obtain ⟨k1, k2, k3⟩ := vs_static
  rewrite [h1, h2, h3, h4, h5, h6, h7, k1, k2, k3, busGrindMax_eq]
  exact vsSum_eq ..

end
end LeanVM.Guest.Count
