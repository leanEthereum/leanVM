/-
  LeanVM.Guest.CoreMode.Fn.verify_bus_gkr.GlCaller

  A callee's callers, as `Res.glCallers` lists them.
-/

module

public import LeanVM.Guest.CoreMode.Fam.Down
public import LeanVM.Guest.CoreMode.Gen.GlCallers

/-!
# A callee's callers

`gl_caller`: a callee listed in `Res.glCallers` is called by a function its entry lists, or by itself, a
loop. Its own module, as `Res.glCallers_all` imports the carried facts' checks.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory

public section

theorem lookup_mem' {a : FnId} {b : List FnId} :
    ∀ {l : List (FnId × List FnId)}, l.lookup a = some b → (a, b) ∈ l
  | [], h => by simp at h
  | (a', b') :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i he
      simp only [Option.some.injEq] at h
      subst h
      obtain rfl : a = a' := by simpa using he
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem' h)

/-- **A callee's caller**: one listed in `Res.glCallers`, or itself, a loop. -/
theorem gl_caller {fI : FnId} {fnI : Fn} (hfI : coreProgram.find? fI = some fnI) {σ : Val} {es : List Ev}
    {vs : List V} (hw : walk σ fnI.body = .ret es vs) {c : Call} (hc : c ∈ calls es) {g : FnId}
    {L : List FnId} (hL : Res.glCallers.lookup g = some L) (hcf : c.f = g) :
    fI ∈ L ∨ (fI = g ∧ fnI.loop = true) := by
  have h := List.all_eq_true.mp (Res.calls_sites (Res.glCallers_all fnI (List.mem_of_find?_eq_some hfI)) hw c hc)
    _ (lookup_mem' hL)
  have hnI : fnI.id = fI := Program.id_of_find? hfI
  simp only [hcf, hnI, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.contains_iff_mem] at h
  exact h

end

end LeanVM.Guest.EndExec
