module

public import X86.Auto.PRoundStep

/-!
# `keccak_gkr::layer::position_round` (`Layer_position_round_e793e44d`): the contract

The entry (`step0`: the return of the empty `h`, or the head), then per chunk the three `mul_add` calls (`step3`,
`step5`, `step7`, each after its carve) and the return of the third (`step8`: the next chunk, or the result), by one
`Sym.loop` on the chunks left.
-/

namespace X86.Auto.PRound

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Layer_position_round_e793e44d

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- **One chunk**: from the head to the return, or the head at the next chunk. -/
theorem chunk (hp : Placed code k) (hpre : PreV m)
    (hmul : Spec (Labels.label X86.Code.F.Layer_mul_add_db2c0601.sym) LMA.Pre LMA.Post)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 368 [] c2 (I2 m) g st) :
    Eventually stepX (fun st' => Ret m st' ∨ ∃ g', At2H k m 368 [] c2 (I2 m) g' st' ∧ iN g' = iN g + 1) st :=
  (step3 hp hpre hmul (stepC hpre hA)).bind fun _ ⟨g4, h4⟩ =>
    (step5 hp hpre hmul (stepC5 hpre { h4 with p := h4.p.1 })).bind fun _ ⟨g6, h6⟩ =>
      (step7 hp hpre hmul (stepC7 hpre { h6 with p := h6.p.1 })).bind fun _ ⟨g8, h8⟩ =>
        (step8 hp hpre { h8 with p := h8.p.1 }).mono fun _ q => q.elim .inl fun ⟨g', hB, e⟩ =>
          .inr ⟨g', hB, by
            have e1 := h4.p.2
            have e2 := h6.p.2
            have e3 := h8.p.2
            rw [e]
            exact congrArg (· + 1) (e3.trans (e2.trans e1)) ⟩

/-- **`position_round`'s contract.** -/
theorem spec (hp : Placed code k)
    (hmul : Spec (Labels.label X86.Code.F.Layer_mul_add_db2c0601.sym) LMA.Pre LMA.Post) :
    Spec (Host.addrOf k) PreV PostV := fun m hpre =>
  (step0 hp hpre).bind fun _ h => h.elim (fun hr => .done _ hr) fun ⟨g, hA⟩ =>
    Sym.loop (Q := Ret m) (fun n st => ∃ g, n = nCh m - iN g ∧ At2H k m 368 [] c2 (I2 m) g st)
      (fun _ _ ⟨g, hn, hA⟩ => (chunk hp hpre hmul hA).mono fun _ q => q.elim .inl fun ⟨g', hB, e⟩ =>
        .inr ⟨_, by have := hA.p.1.2.1; have := hB.p.1.2.1; omega, g', rfl, hB⟩)
      ⟨g, rfl, hA⟩

end

end

end X86.Auto.PRound
