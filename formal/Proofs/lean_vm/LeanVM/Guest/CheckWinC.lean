/-
  LeanVM.Guest.CheckWinC

  A function's signature in `glob` from its code, core IR and certificate, and its windows without
  obligations.
-/

module

public import LeanVM.Guest.CheckView
public import LeanVM.Guest.Glob
public import LeanVM.Guest.FunctionTable

/-!
# Signatures and plain windows

`sig_of_link` gives function `j`'s signature in `glob` from its code, core IR and certificate
(`sigFrom`), as `Checked/Link*` states it. `Checked.Plain j` says function `j`'s windows take
nothing from obligations.
-/

namespace LeanVM.Guest.Check

open LeanVM.Guest LeanVM.Guest.Exec

@[expose] public section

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
