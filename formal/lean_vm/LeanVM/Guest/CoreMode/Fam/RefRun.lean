/-
  LeanVM.Guest.CoreMode.Fam.RefRun

  Every node within the budget has a reference run (`refRunExists`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefHints
public import LeanVM.Guest.Budget.MainKOpen
public import LeanVM.Guest.B1.Main.VsDeployedP
public import LeanVM.Guest.B1.VerifySub.SubKPVbg
public import LeanVM.Guest.B1.VerifySub.SubKPVk

/-!
# The reference run

`refRunExists_of` from `main`'s completeness on trees meeting `TreeOpen` (`Budget.mainCompleteQ_treeOpen`, its one
field `verify_sub`'s, by `Budget.vsKPHyp_of` from its callees with token values) and the honest advice's hint frames
(`hintFrames_honest`).
-/

namespace LeanVM.Guest.EndExec

@[expose] public section

/-- **Every node within the budget has a reference run.** -/
theorem refRunExists : RefRunExists :=
  refRunExists_of ⟨Budget.mainCompleteQ_treeOpen ⟨Budget.vsKPHyp_of
    ⟨B1.VerifySub.vsKidKP_vbg_fs, B1.VerifySub.vsKidKP_vsh_fs, B1.VerifySub.vsKidKP_vk_fs, Budget.vsOsKP_fs⟩⟩,
    hintFrames_honest⟩

end

end LeanVM.Guest.EndExec
