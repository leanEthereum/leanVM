/-
  LeanVM.Guest.CoreMode.Fam.SemReg

  The registry's semantic contracts, looked up (`FnReg.semOf`), and the distinct keys of the static
  guarantees its functions cite (`FnReg.semPosts`).
-/

module

public import LeanVM.Guest.CoreMode.CoreRes

namespace LeanVM.Guest.CoreMode

@[expose] public section

/-- A key's entry, in a list whose keys are distinct. -/
theorem lookup_of_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {a : α} {b : β}, (l.map (·.1)).Nodup → (a, b) ∈ l → l.lookup a = some b
  | [], _, _, _, h => by simp at h
  | (a', b') :: l, a, b, hnd, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp [List.lookup]
    · have hne : a ≠ a' := fun e ↦ hnd.1 (e ▸ List.mem_map.mpr ⟨_, h, rfl⟩)
      have hb : (a == a') = false := beq_false_of_ne hne
      simp only [List.lookup, hb]
      exact lookup_of_mem hnd.2 h

/-- **The registry's contracts are keyed by distinct functions.** -/
theorem sems_nodup : (FnReg.sems.map (·.1)).Nodup := by decide +kernel

/-- **A registry entry's contract** is its function's (`FnReg.semOf`). -/
theorem semOf_of_mem {k : FnId} {S : SemC} (h : (k, S) ∈ FnReg.sems) : FnReg.semOf k = some S :=
  lookup_of_mem sems_nodup h

/-- **The registry's static guarantees are keyed by distinct functions.** -/
theorem semPosts_nodup : (FnReg.semPosts.map (·.1)).Nodup := by decide +kernel

end

end LeanVM.Guest.CoreMode
