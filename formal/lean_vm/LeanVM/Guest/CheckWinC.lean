/-
  LeanVM.Guest.CheckWinC

  A window's check, its code read past whole chunks first, decided by the kernel for the guest's
  functions.
-/

module

public import LeanVM.Guest.ExecC

/-!
# A window's check by chunks

`checkWinC G j` is `checkWin G (fnOf j)` with the window's code read by `B2C.execWinCS`, which
skips the whole chunks before the window instead of walking the flattened code; the two agree
(`checkWinC_eq`), so the kernel decides `WinOk` through it (`winOk_of_C`).
`Checked.Plain j` says function `j`'s windows take nothing from obligations.
-/

namespace LeanVM.Guest.Check

open LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.B2C

@[expose] public section

/-- `checkWin` of function `j`, the window's code read by `execWinCS`. -/
noncomputable def checkWinC (G : Glob) (j : ℕ) (cf : Core.Fn) (C : Cert) (main : Bool) (i : ℕ) :
    Bool :=
  checkWinCF G (fnOf j) cf C main i

theorem checkWinC_eq (G : Glob) (j : ℕ) (cf : Core.Fn) (C : Cert) (main : Bool) (i : ℕ) :
    checkWinC G j cf C main i = checkWin G (fnOf j) cf C main i :=
  checkWinCF_eq (fnOf_wellChunked j) G cf C main i

/-- **A window's check**, decided by chunks. -/
theorem winOk_of_C {j i : ℕ} (h : checkWinC glob j (coreOf j) (certOf j) (j == 1) i = true) :
    WinOk j i := by
  unfold WinOk
  rwa [← checkWinC_eq]

/-- What a caller knows of a function of code `f`, core IR `cf` and certificate `C` (`sigOf`). -/
def sigFrom (f : CompiledFunction) (cf : Core.Fn) (C : Cert) : Sig :=
  ⟨cf.id, f.entryPc, cf.params.length, C.nret, C.facts.env, C.pre, C.post, C.mem, C.sem⟩

/-- A function's signature in `glob`, from its code, core IR (of index `j`) and certificate. -/
theorem sig_of_link {j : ℕ} {f : CompiledFunction} {cf : Core.Fn} {C : Cert} {s : Sig} (hf : fnOf j = f)
    (hcf : coreOf j = cf) (hC : certOf j = C) (h : sigFrom f cf C = s) (hid : cf.id = j := by rfl) :
    glob.sig j = s := by
  subst hf hcf hC h
  show sigOf j = _
  unfold sigOf sigFrom
  rw [hid]

end
end LeanVM.Guest.Check

namespace LeanVM.Guest.Checked

@[expose] public section

/-- Function `j`'s windows take nothing from obligations. -/
def Plain (j : ℕ) : Prop :=
  (certOf j).cuts.all (fun c ↦ c.known.isEmpty && c.knownIf.isEmpty && c.sems.isEmpty) = true

theorem plain_of_nil {j : ℕ} (h : (certOf j).cuts.length = 0) : Plain j := by
  unfold Plain
  rw [List.length_eq_zero_iff.mp h]
  rfl

end
end LeanVM.Guest.Checked
