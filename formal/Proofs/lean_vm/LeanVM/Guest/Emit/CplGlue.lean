/-
  LeanVM.Guest.Emit.CplGlue

  What the generated glue (`Emit/Glue/Fn*`) reads for a function's completeness from its pack's
  `emit_cpl` (`cplOk_of_emitOkK2C`): its pack's callees' self cells inside their certificates'.
-/

module

public import LeanVM.Guest.Emit.Cpl.Final
import LeanVM.Guest.B2C.FnIdx
public import LeanVM.Guest.Emit.CplK
public import LeanVM.Guest.B2C.CplSpec

/-!
# The callees' self cells

A pack's `emitSelfs` names, for each loop callee, the cells its calls store its own pointer in;
`cplOk_of_emitOkK2C` reads them inside the callee's certificate's self cells (`B2C.selfCells`).
`SelfsOk` is that, entry by entry, each callee by its index (`SelfsOk.cons`), and `selfs_of` gives
the theorem's hypothesis.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Core LeanVM.Guest LeanVM.Guest.B2C

@[expose] public section

/-- Each entry's cells are its callee's self cells. -/
def SelfsOk (selfs : List (FnId × List ℕ)) : Prop := ∀ p ∈ selfs, ∀ o ∈ p.2, o ∈ selfCells p.1

theorem SelfsOk.nil : SelfsOk [] := fun _ h ↦ by simp at h

theorem SelfsOk.cons {f : FnId} {cs : List ℕ} {rest : List (FnId × List ℕ)} (i : ℕ) (h1 : 1 ≤ i) (h2 : i < nFns)
    (hn : (coreOf i).id = f) (hc : (cs.all fun o ↦ ((certOf i).facts.env.map (·.1)).contains o) = true)
    (h : SelfsOk rest) : SelfsOk ((f, cs) :: rest) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · intro o ho
    subst hn
    unfold selfCells
    rw [idxOf_coreOf h1 h2]
    simpa using List.all_eq_true.mp hc o ho
  · exact h p hp

/-- `SelfsOk.cons` from callee `i`'s links to the program (`coreOf i = c`, `certOf i = C`). -/
theorem SelfsOk.link {f : FnId} {cs : List ℕ} {rest : List (FnId × List ℕ)} {c : Core.Fn} {C : Check.Cert}
    (i : ℕ) (hb : (Nat.blt 0 i && Nat.blt i nFns) = true) (hc : coreOf i = c) (hC : certOf i = C) (hn : c.id = f)
    (hcs : (cs.all fun o ↦ (C.facts.env.map (·.1)).contains o) = true) (h : SelfsOk rest) :
    SelfsOk ((f, cs) :: rest) := by
  subst hc hC
  simp only [Bool.and_eq_true, Nat.blt_eq] at hb
  exact SelfsOk.cons i hb.1 hb.2 hn hcs h

/-- **`cplOk_of_emitOkK2C`'s hypothesis on the selfs.** -/
theorem selfs_of {selfs : List (FnId × List ℕ)} (h : SelfsOk selfs) :
    ∀ f o, o ∈ CplK.selfsOf selfs f → o ∈ selfCells f := by
  intro f o ho
  unfold CplK.selfsOf at ho
  split at ho
  · rename_i p hp
    have hf := List.find?_some hp
    simp only [beq_iff_eq] at hf
    exact hf ▸ h p (List.mem_of_find?_eq_some hp) o ho
  · simp at ho

end
end LeanVM.Guest.Emit
