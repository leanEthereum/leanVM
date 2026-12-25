/-
  LeanVM.Guest.CoreMode.FamK

  The per-function family check as the kernel decides it: the functions with semantic obligations
  read off the bits of the registry's keys.
-/

module

public import LeanVM.Guest.EndExecCoreNode
public import LeanVM.Guest.CoreMode.Fam.SemReg
meta import LeanVM.Guest.KernelLit

/-!
# The family check, for the kernel

`EndExec.semB` looks a function up among those whose semantic obligations are proved by hand
(`FnReg.semFns`), and each callee among the contracts (`FnReg.sems`): two lists of entries that
hold functions, which the kernel builds again in every declaration. `semBK` reads the keys of both
off two numbers computed once (`semFnsBits`, `semsBits`), and a function off the first list reads
no entry of either. `famRestK` is `EndExec.famRest` with it (`famRest_of_K`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Core LeanVM.Guest
open LeanVM.Guest.CoreMode (HCert CRun resOkF paramsN semsBits)

@[expose] public section

/-- The functions whose semantic obligations are proved by hand, as bits (`FnReg.semFns`). -/
kernel_lit semFnsBits : ℕ := CoreMode.keyBits (CoreMode.FnReg.semFns.map (·.1))

theorem semFns_lookup_none {f : FnId} (h : semFnsBits.testBit f = false) :
    CoreMode.FnReg.semFns.lookup f = none := by
  rw [← semFnsBits_eq, CoreMode.testBit_keyBits, ← CoreMode.lookup_isSome_eq] at h
  cases hl : CoreMode.FnReg.semFns.lookup f with
  | none => rfl
  | some x => rw [hl] at h; cases h

/-- **`semB` for the kernel**: a function on the list (`semFnsBits`) has `semB`'s check; one off it
has no exempt run, no contract, and no callee with a contract, each read off `semsBits`. -/
noncomputable def semBK (hc : FnId → HCert) (xpre xpost : List CRun) (f : FnId) (fn : Fn) : Bool :=
  bif semFnsBits.testBit f then semB hc xpre xpost f fn
  else xpre.isEmpty && xpost.isEmpty && !semsBits.testBit f &&
    Res.sitesB (fun g _ _ ↦ !semsBits.testBit g) fn.body

theorem semBK_eq (hc : FnId → HCert) (xpre xpost : List CRun) (f : FnId) (fn : Fn) :
    semBK hc xpre xpost f fn = semB hc xpre xpost f fn := by
  unfold semBK
  cases h : semFnsBits.testBit f
  · simp only [Bool.cond_false, semB, semFns_lookup_none h, calleesNoSemB, CoreMode.semOf_isNone]
  · rfl

/-- `semB` from its kernel form. -/
theorem semB_of_K {hc : FnId → HCert} {xpre xpost : List CRun} {f : FnId} {fn : Fn}
    (h : semBK hc xpre xpost f fn = true) : semB hc xpre xpost f fn = true := by
  rwa [semBK_eq] at h

/-- **`famRest` for the kernel**: its semantic check `semBK`. -/
noncomputable def famRestK (hc : FnId → HCert) (xc : List ℕ) (xp : List CRun × List CRun) (f : FnId) (fn : Fn) :
    Bool :=
  resOkF fn (hc f) xc && xcB f fn.params.length xc && paramsN fn.params 0 && ghostB (hc f) xp.1 f fn &&
    termB (hc f) fn && linkB hc f fn && semBK hc xp.1 xp.2 f fn

/-- `famRest` from its kernel form. -/
theorem famRest_of_K {hc : FnId → HCert} {xc : List ℕ} {xp : List CRun × List CRun} {f : FnId} {fn : Fn}
    (h : famRestK hc xc xp f fn = true) : famRest hc xc xp f fn = true := by
  rwa [famRestK, semBK_eq] at h

end

end LeanVM.Guest.EndExec
