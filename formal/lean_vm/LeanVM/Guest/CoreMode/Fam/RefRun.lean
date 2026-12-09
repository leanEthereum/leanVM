/-
  LeanVM.Guest.CoreMode.Fam.RefRun

  Every node within the budget has a reference run (`refRunExists`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefHints
public import LeanVM.Guest.Budget.MainKOpen

/-!
# The reference run

`refRunExists_of` from `main`'s completeness on trees meeting `TreeOpen` (`Budget.mainCompleteQ_treeOpen`) and the
honest advice's hint frames (`hintFrames_honest`).
-/

namespace LeanVM.Guest.EndExec

@[expose] public section

/-- **Every node within the budget has a reference run**, given `main`'s open callee facts. -/
theorem refRunExists_of_open (h : Budget.MainKOpen) : RefRunExists :=
  refRunExists_of ⟨Budget.mainCompleteQ_treeOpen h, hintFrames_honest⟩

end

end LeanVM.Guest.EndExec
