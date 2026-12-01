module

public import X86.Pilot.PBCuts

/-!
# `coverage::Region::plan`: the steps and their composition

`Steps k`: each step from a cut to the next ones (`PBCuts`), for a placement at `k`. `spec_of_steps`: the entry
(`PBEntryStep.entry`) and the steps give the contract, each loop by `loopTo` (its turns counted up to a bound).
-/

namespace X86.Pilot.PB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Code.F.Plan_44ada0a6

@[expose] public section

section
variable [XHostV]

/-- A loop whose head `H i` holds only below `N`: from `H 0`, each turn to the exit `Q` or `H (i + 1)`. -/
theorem loopTo {H : Nat → MachineState → Prop} {Q : MachineState → Prop} (N : Nat) (hlt : ∀ i s, H i s → i < N)
    (turn : ∀ i s, H i s → Eventually stepX (fun s' => Q s' ∨ H (i + 1) s') s) {s : MachineState} (h : H 0 s) :
    Eventually stepX Q s :=
  Sym.loop (I := fun n s => ∃ i, n = N - i ∧ H i s)
    (fun _ s ⟨i, hn, hH⟩ => Eventually.mono (turn i s hH) fun s' h => h.elim .inl fun h' =>
      .inr ⟨N - (i + 1), by have := hlt i s hH; omega, i + 1, rfl, h'⟩) ⟨0, rfl, h⟩

variable [AllocModel]

/-- **The steps between the cuts.** -/
structure Steps (k : Nat) : Prop where
  s19 : ∀ m, Pre m → ∀ st, A19 k m st → Eventually stepX (fun s => A37 k m s ∨ A67 k m s) st
  s37 : ∀ m, Pre m → ∀ st, A37 k m st → Eventually stepX (H51 k m 0) st
  s51 : ∀ m, Pre m → ∀ i st, H51 k m i st → Eventually stepX (fun s => A67 k m s ∨ H51 k m (i + 1) s) st
  s67 : ∀ m, Pre m → ∀ st, A67 k m st → Eventually stepX (fun s => A130 k m s ∨ H84 k m 0 s) st
  s84 : ∀ m, Pre m → ∀ j st, H84 k m j st →
    Eventually stepX (fun s => (A130 k m s ∨ H84 k m (j + 1) s) ∨ A117 k m j s ∨ A102 k m j s) st
  s117 : ∀ m, Pre m → ∀ j st, A117 k m j st → Eventually stepX (A102 k m j) st
  s102 : ∀ m, Pre m → ∀ j st, A102 k m j st → Eventually stepX (fun s => A130 k m s ∨ H84 k m (j + 1) s) st
  s130 : ∀ m, Pre m → ∀ st, A130 k m st → Eventually stepX (A140 k m) st
  s140 : ∀ m, Pre m → ∀ st, A140 k m st → Eventually stepX (fun s => A184 k m s ∨ H152 k m 0 s) st
  s152 : ∀ m, Pre m → ∀ t st, H152 k m t st →
    Eventually stepX (fun s => (A184 k m s ∨ H152 k m (t + 1) s) ∨ A170 k m t s) st
  s170 : ∀ m, Pre m → ∀ t st, A170 k m t st → Eventually stepX (fun s => A184 k m s ∨ H152 k m (t + 1) s) st
  s184 : ∀ m, Pre m → ∀ st, A184 k m st → Eventually stepX (A189 k m) st
  s189 : ∀ m, Pre m → ∀ st, A189 k m st → Eventually stepX (fun s => A233 k m s ∨ H204 k m 0 s) st
  s204 : ∀ m, Pre m → ∀ i st, H204 k m i st →
    Eventually stepX (fun s => (A233 k m s ∨ H204 k m (i + 1) s) ∨ A219 k m i s) st
  s219 : ∀ m, Pre m → ∀ i st, A219 k m i st → Eventually stepX (fun s => A233 k m s ∨ H204 k m (i + 1) s) st
  s233 : ∀ m, Pre m → ∀ st, A233 k m st → Eventually stepX (Ret m) st

omit [AllocModel] in
/-- A turn through an optional call: the head to the exit or the next head, or to the call's return, from which
the same. -/
theorem turn2 {Q H' C : MachineState → Prop} {s : MachineState}
    (h1 : Eventually stepX (fun s => (Q s ∨ H' s) ∨ C s) s)
    (h2 : ∀ s, C s → Eventually stepX (fun s => Q s ∨ H' s) s) : Eventually stepX (fun s => Q s ∨ H' s) s :=
  Eventually.bind h1 fun s h => h.elim (fun h => .done _ h) (h2 s)

/-- **The contract from the steps.** -/
theorem spec_of_steps {k : Nat} (hS : Steps k)
    (hent : ∀ m, Pre m → Eventually stepX (A19 k m) ⟨m, Host.addrOf k⟩) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  -- to `A67`
  have e67 : Eventually stepX (A67 k m) ⟨m, Host.addrOf k⟩ :=
    Eventually.bind (hent m hpre) fun s h => Eventually.bind (hS.s19 m hpre s h) fun s h => h.elim
      (fun h37 => Eventually.bind (hS.s37 m hpre s h37) fun s h51 =>
        loopTo (F0 m).length (fun i s h => h.lt) (fun i s h => hS.s51 m hpre i s h) h51)
      (fun h => .done _ h)
  -- to `A130`
  have e130 : Eventually stepX (A130 k m) ⟨m, Host.addrOf k⟩ :=
    Eventually.bind e67 fun s h => Eventually.bind (hS.s67 m hpre s h) fun s h => h.elim (fun h => .done _ h)
      fun h84 => loopTo (nC m) (fun j s h => h.ext.lt) (fun j s h => turn2 (hS.s84 m hpre j s h)
        fun s hc => hc.elim (fun h117 => Eventually.bind (hS.s117 m hpre j s h117) fun s h102 =>
          hS.s102 m hpre j s h102) (hS.s102 m hpre j s)) h84
  -- to `A189`
  have e189 : Eventually stepX (A189 k m) ⟨m, Host.addrOf k⟩ :=
    Eventually.bind e130 fun s h => Eventually.bind (hS.s130 m hpre s h) fun s h =>
      Eventually.bind (hS.s140 m hpre s h) fun s h => Eventually.bind (h.elim (fun h => .done _ h)
        fun h152 => loopTo (FA m).length (fun t s h => h.lt) (fun t s h => turn2 (hS.s152 m hpre t s h)
          (hS.s170 m hpre t)) h152) fun s h184 => hS.s184 m hpre s h184
  -- to the return
  exact Eventually.bind e189 fun s h => Eventually.bind (hS.s189 m hpre s h) fun s h =>
    Eventually.bind (h.elim (fun h => .done _ h) fun h204 => loopTo (allM m).length (fun i s h => h.lt)
      (fun i s h => turn2 (hS.s204 m hpre i s h) (hS.s219 m hpre i)) h204) fun s h233 => hS.s233 m hpre s h233

end

end

end X86.Pilot.PB
