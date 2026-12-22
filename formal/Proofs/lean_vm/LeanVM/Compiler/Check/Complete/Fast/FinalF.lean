/-
  LeanVM.Compiler.Check.Complete.Fast.FinalF

  What the fast check accepts, `checkC` accepts.
-/

module

public import LeanVM.Compiler.Check.Complete.Fast.PassF

/-!
# The fast check implies the check

`checkC_of_checkF`: what `checkF` accepts, with any table of defining instructions, `checkC` accepts.
-/

namespace LeanVM.Compiler.CheckC.Fast

open LeanVM.Compiler.Kernel LeanVM.Core LeanVM.Core.Memory LeanVM.Semantics LeanVM.Compiler.Complete

@[expose] public section

theorem envOf_env (G : FGiven) (fn : Core.Fn) (pf : PFn) : (envOf G fn pf).env = CheckC.envOf G.slow fn pf := rfl

/-- **The fast check is sound for `checkC`.** -/
theorem checkC_of_checkF {G : FGiven} {fn : Core.Fn} {pf : PFn} (h : checkF G fn pf = true) :
    checkC G.slow fn pf = true := by
  unfold checkF at h
  simp only [band_eq, Bool.and_eq_true] at h
  obtain ⟨h2, hb, ha, h⟩ := h
  rw [addrL_eq, envOf_env] at ha
  split at h
  · next W hW =>
    split at h
    · next f hf =>
      split at h
      · next f1 hf1 =>
        split at h
        · next hw =>
          obtain ⟨s, hs, hr⟩ := initP_rel _ (Rel.init W G.tb) hf
          obtain ⟨s1, hs1, hr1⟩ := initSelf_rel _ hr hf1
          have hwk := ckL_rel (envOf G fn pf) fn.body hr1 pf.body
          rw [hw] at hwk
          obtain ⟨r, hr2, hrr⟩ := hwk _ rfl
          cases r with
          | fall => cases hrr
          | ret => exact checkC_of h2 (belowB_iff.2 (blB_below hb 0)) ha (tmpSet_rel _ hW) hs hs1 hr2
        · cases h
      · cases h
    · cases h
  · cases h

end
end LeanVM.Compiler.CheckC.Fast
/-- info: 'LeanVM.Compiler.CheckC.Fast.checkC_of_checkF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.CheckC.Fast.checkC_of_checkF
