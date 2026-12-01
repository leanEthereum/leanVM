module

public import X86.Pilot.NC37S28

/-!
# `induce_basis`' tables task: the composition

The loop over the queries: `toHead`, then per query `toAlloc` and the rest of the query from `what`'s block to the
next head or the return (`Rest`), by `Sym.loop` on the remaining count.
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.New_call_ccde8afd

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The rest of query `i`**: from `what`'s block (`C40`) to the next query's head or the return. -/
def Rest (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ i st, C40 k m i st → Eventually (stepX) (fun st' => H28 k m (i + 1) st' ∨ Ret m st') st

/-- **The contract** from the rest of a query: placed anywhere, the task maps queries `s..e` to their tables. -/
theorem spec_of_rest {k : Nat} (hp : Placed code k)
    (hal : Spec (Labels.label allocL) RustAlloc.Pre (NonNull RustAlloc.Post)) (hrest : Rest k) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (toHead hp hpre) fun st h => h.elim (fun hH => ?_) (fun hR => .done _ hR)
  exact Sym.loop (I := fun n s => ∃ i, H28 k m i s ∧ n = eOf m - i) (Q := Ret m) (fun n s ⟨i, hH', hn⟩ =>
    (Eventually.bind (toAlloc hp hal hpre s hH') fun s1 hC => hrest m hpre i s1 hC).mono fun s' h =>
      h.elim (fun h => .inr ⟨eOf m - (i + 1), by have := hH'.ie; omega, i + 1, h, rfl⟩) .inl) ⟨sOf m, hH, rfl⟩

end

end

end X86.Pilot.NC37Model
