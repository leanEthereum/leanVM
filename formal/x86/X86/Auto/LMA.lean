module

public import X86.Auto.LMAStore

/-!
# `keccak_gkr::layer::mul_add` (`Layer_mul_add_db2c0601`) by autoproof

The steps chained: the inner loop on `nOf m i - t`, the outer loop on `a.len() - i`.
-/

namespace X86.Auto.LMA

open X86 X86.Sym X86.Cfg X86.Code.F.Layer_mul_add_db2c0601 X86.Pilot
open X86.Pilot.LayerMulAdd (nAOf nOf)

@[expose] public section

section
variable [XHostV] {k : Nat} {m : MachineData}

/-- **The inner loop**: from the inner head, the outer head at `i + 1` or the return. -/
theorem inner (hp : Placed code k)
    (hmul : Spec (Labels.label X86.Code.F.X86_mul_b93ad682.sym) FieldMul.Pre FieldMul.Post) (hpre : Pre m)
    {g : Nat → BitVec 64} {st : MachineState} (hI : At2H k m 96 [] cI (InvI m) g st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ ∃ g', At2H k m 96 [] cO (InvO m) g' st' ∧ iN g' = iN g + 1) st :=
  Sym.loop (Q := fun st' => Ret m st' ∨ ∃ g', At2H k m 96 [] cO (InvO m) g' st' ∧ iN g' = iN g + 1)
    (fun n st => ∃ g', n = nOf m (iN g) - tN g' ∧ iN g' = iN g ∧ At2H k m 96 [] cI (InvI m) g' st)
    (fun _ _ ⟨g1, hn, hi1, hI1⟩ => (turn hp hmul hpre hI1).bind fun _ ⟨g2, hK, hi2, ht2⟩ =>
      (store hp hpre hK).mono fun _ h => match h with
        | .inl hr => .inl (.inl hr)
        | .inr ⟨g3, .inl ⟨hI3, hi3, ht3⟩⟩ =>
          .inr ⟨_, by have := hI1.p.2.1; rw [hi1] at this; omega, g3, rfl, by omega, hI3⟩
        | .inr ⟨g3, .inr ⟨hO3, hi3⟩⟩ => .inl (.inr ⟨g3, hO3, by omega⟩))
    ⟨g, rfl, rfl, hI⟩

/-- **The contract**: `mul_add(acc, a, b)` adds every product, given `lanes::mul`'s contract. -/
theorem spec (hp : Placed code k)
    (hmul : Spec (Labels.label X86.Code.F.X86_mul_b93ad682.sym) FieldMul.Pre FieldMul.Post) :
    Spec (Host.addrOf k) Pre Post := fun m hpre => (entry hp hpre).bind fun _ ⟨g, hO, _⟩ =>
  Sym.loop (Q := Ret m) (fun n st => ∃ g, n = nAOf m - iN g ∧ At2H k m 96 [] cO (InvO m) g st)
    (fun _ _ ⟨g1, hn, hO1⟩ => (outer hp hpre hO1).bind fun _ ⟨_, hI, hi2, _⟩ =>
      (inner hp hmul hpre hI).mono fun _ h => h.elim .inl fun ⟨g3, hO3, hi3⟩ =>
        .inr ⟨_, by have := hO1.p.1; omega, g3, rfl, hO3⟩) ⟨g, rfl, hO⟩

end

end

end X86.Auto.LMA
