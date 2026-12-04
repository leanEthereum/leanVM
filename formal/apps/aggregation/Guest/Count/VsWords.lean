/-
  Guest.Count.VsWords

  `verify_sub`'s callees' words at the deployed frame sizes (`VsWords BytecodeLevel.fs`), from the words
  certificates (`wSB`, `wSK`), the function level's terminal words (`TermWordsFs`) and `verify_bus_gkr`'s and
  `verify_tables`' words interfaces (`Count/Fn/verify_bus_gkr`, `Count/Fn/verify_tables`), and the terminal's
  callees' weights (`Count/Fn/check_opening_terminal`).
-/

module

public import Guest.CoreRef
public import Guest.Count.StaticW
public import Guest.Functions.VerifySub.WordsB
public import Guest.Count.Fn.verify_tables
public import Guest.Count.Fn.verify_bus_gkr
public import Guest.Count.Fn.check_opening_terminal
public import Guest.Functions.Terminal.TermWordsFs
public import Guest.Functions.Selectors.SharedWeight
public import Guest.Count.RatioV
public import Guest.Data.NameStrings

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest

@[expose] public section

theorem ratio_le {w A t B : ℕ} (h : 1000 * w ≤ A * t) (ht : t ≤ B) : w ≤ A * B / 1000 :=
  (Nat.le_div_iff_mul_le (by norm_num)).mpr (by
    have := Nat.mul_le_mul_left A ht; rw [Nat.mul_comm w]; omega)

/-- `verify_sub`'s statically bounded callees (`vsStaticS`), each found by `wIdx` and checked. -/
theorem st_ok : (Functions.VerifySub.vsStaticS.all fun g => wOkB (wIdx g) g) = true := by decide +kernel

theorem st_totalLe : ∀ g ∈ Functions.VerifySub.vsStaticS, TotalLe coreProgram BytecodeLevel.fs g (fun _ => wSB g) :=
  fun g hg => wSB_totalLe (List.all_eq_true.mp st_ok g hg)

/-- **`verify_sub`'s callees' words at `BytecodeLevel.fs`.** -/
noncomputable def vsWords : Functions.VerifySub.VsWords BytecodeLevel.fs where
  Bg := wSB fn_idx% «g_power_of_word»
  hg := wSB_totalLe (j := wIdx fn_idx% «g_power_of_word») (by decide +kernel)
  Kst := wSB
  hst := st_totalLe
  vbg := vbgWords
  vt := vtWords
  B14 := 3204
  hl14 := Functions.VerifySub.l14_totalLeOn_fs
  Beqc := 184
  K15 := 19
  Bcs := 157
  Brs := 8526
  hEqc := Functions.VerifySub.eqc_totalLe_fs
  hL15 := Functions.VerifySub.l15_totalLeOn_fs
  hCsF := Functions.VerifySub.cs_fs_le
  hrs := Functions.VerifySub.rs_bound_fs
  ωv := fun op => BytecodeLevel.ωArm BytecodeLevel.xmssArmC op
  vtW := vtWeights
  Weqc := termWeqc
  W15 := termW15
  Wst := termWst
  Wcs := kCsW
  Wrsw := termWrsw
  hEqcW := fun op => kuSB_weightLe (j := wIdx fn_idx% «eq_prefix_chain») (by cases op <;> decide +kernel)
  hStW := fun op => kuSB_weightLe (j := wIdx fn_idx% «selector_tables») (by cases op <;> decide +kernel)
  hCsW := cs_weightLe
  h15W := fun op rd t args rets hn hv hb ht => ratio_le (krVl15_weight op rd t args rets hn hv hb)
    (ht.trans (by rw [Functions.VerifySub.fs_l15]; decide))
  hrswW := fun op rd t args rets hn hv hb ht => ratio_le (krVrsw_weight op rd t args rets hn hv hb)
    (ht.trans (by omega))

end
end LeanVM.Guest.Count
