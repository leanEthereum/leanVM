/-
  LeanVM.Guest.Count.VsWords

  `verify_sub`'s callees' words at the deployed frame sizes (`VsWords Deployed.fs`), from the words
  certificates (`wSB`, `wSK`), B1-d's terminal words (`TermWordsFs`), `verify_bus_gkr`'s and
  `verify_tables`' words interfaces (`Count/Fn/verify_bus_gkr`, `Count/Fn/verify_tables`), and the terminal's
  callees' weights (`Count/Fn/check_opening_terminal`).
-/

module

public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Count.StaticW
public import LeanVM.Guest.B1.VerifySub.WordsB
public import LeanVM.Guest.Count.Fn.verify_tables
public import LeanVM.Guest.Count.Fn.verify_bus_gkr
public import LeanVM.Guest.Count.Fn.check_opening_terminal
public import LeanVM.Guest.B1.Terminal.TermWordsFs
public import LeanVM.Guest.Count.RatioV
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.LitRef

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest

@[expose] public section

/-- `verify_sub`'s statically bounded callees (`vsStaticS`), each found by `wIdx` and checked. -/
theorem st_ok : (B1.VerifySub.vsStaticS.all fun g => wOkB (wIdx g) g) = true := by decide +kernel

theorem st_totalLe : ∀ g ∈ B1.VerifySub.vsStaticS, TotalLe coreProgram Deployed.fs g (fun _ => wSB g) :=
  fun g hg => wSB_totalLe (List.all_eq_true.mp st_ok g hg)

/-- `verify_sub`'s point-copy loop within `17` words per iteration (its certificate's) and its run's
phantom frame. -/
theorem rho_totalLeOn_fs :
    TotalLeOn coreProgram Deployed.fs fn_idx% «verify_sub_loop0» LoopPre
      fun a => logG (a.getD 1 0) * 17 + Deployed.fs fn_idx% «verify_sub_loop0» :=
  B1.VerifySub.loopTotalLeOn_fs (by
    rw [wcertOf_of_idx (j := idx% «verify_sub_loop0») (by decide +kernel)]; rfl)

/-- **`verify_sub`'s callees' words at `Deployed.fs`.** -/
noncomputable def vsWords : B1.VerifySub.VsWords Deployed.fs where
  Bg := wSB fn_idx% «g_power_of_word»
  hg := wSB_totalLe (j := wIdx fn_idx% «g_power_of_word») (by decide +kernel)
  Kst := wSB
  hst := st_totalLe
  vbg := vbgWords
  vt := vtWords
  Krho := 17
  hrho := rho_totalLeOn_fs
  B14 := 3204
  hl14 := B1.VerifySub.l14_totalLeOn_fs
  Beqc := lit% B1.VerifySub.eqcWords
  K15 := 19
  Bcs := 157
  Brs := lit% B1.VerifySub.rsWords
  hEqc := B1.VerifySub.eqc_totalLe_fs
  hL15 := B1.VerifySub.l15_totalLeOn_fs
  hCsF := B1.VerifySub.cs_fs_le
  hrs := B1.VerifySub.rs_bound_fs
  ωv := fun op => Deployed.ωArm Deployed.xmssArmC op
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
    (ht.trans (by rw [B1.VerifySub.fs_l15]; decide))
  hrswW := fun op rd t args rets hn hv hb ht => ratio_le (krVrsw_weight op rd t args rets hn hv hb)
    (ht.trans (by omega))

end
end LeanVM.Guest.Count
