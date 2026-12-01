module

public import X86.Auto.ETSL

/-!
# `multilinear::eq_table_serial` (`Multilinear_eq_table_serial_5b3c2f89`) by autoproof

The steps chained: the inner loop on `2^i - t`, the outer loop on `n - i`.
-/

namespace X86.Auto.ETS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Multilinear_eq_table_serial_5b3c2f89 X86.Pilot
open X86.Pilot.EqTableSerial (nOf)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- **The inner loop**: from the inner head, the outer head at `i + 1` or the return. -/
theorem inner (hp : Placed code k) (hpre : PreH m)
    (hmul : Spec (Labels.label X86.Code.F.X86_mul_b93ad682.sym) FieldMul.Pre FieldMul.Post)
    {g : Nat → BitVec 64} {st : MachineState} (hI : At2H k m 96 (O0 m) cI (InvI m) g st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ ∃ g', At2H k m 96 (O0 m) cO (InvO m) g' st' ∧ iN g' = iN g + 1)
      st :=
  Sym.loop (Q := fun st' => Ret m st' ∨ ∃ g', At2H k m 96 (O0 m) cO (InvO m) g' st' ∧ iN g' = iN g + 1)
    (fun n st => ∃ g', n = 2 ^ iN g - tN g' ∧ iN g' = iN g ∧ At2H k m 96 (O0 m) cI (InvI m) g' st)
    (fun _ _ ⟨g1, hn, hi1, hI1⟩ => (sStep hp hpre hmul hI1).bind fun _ ⟨_, hK, hi2, ht2⟩ =>
      (hStep hp hpre hK).bind fun _ ⟨g3, hX, hi3, ht3⟩ => (lStep hp hpre hX).mono fun _ h => match h with
        | .inl hr => .inl (.inl hr)
        | .inr ⟨g4, .inl ⟨hI4, hi4, ht4⟩⟩ =>
          .inr ⟨_, by have := hI1.p.2.2.1; rw [hi1] at this; omega, g4, rfl, by omega, hI4⟩
        | .inr ⟨g4, .inr ⟨hO4, hi4⟩⟩ => .inl (.inr ⟨g4, hO4, by omega⟩))
    ⟨g, rfl, rfl, hI⟩

/-- **The contract**: `eq_table_serial(r)` builds `eqT r n` in a fresh block, given `lanes::mul`'s contract and
libc's allocator; `r`'s apartness vacuous when it is empty. -/
theorem specH (hp : Placed code k) (hlibc : Alloc.Libc)
    (hmul : Spec (Labels.label X86.Code.F.X86_mul_b93ad682.sym) FieldMul.Pre FieldMul.Post) :
    Spec (Host.addrOf k) PreH Post := fun m hpre => (entry hp hlibc hpre).bind fun _ ⟨_, hA⟩ =>
  (zStep hp hpre hA).bind fun st h => h.elim (fun hr => .done _ hr) fun ⟨g, hO, _⟩ =>
    Sym.loop (Q := Ret m) (fun n st => ∃ g, n = nOf m - iN g ∧ At2H k m 96 (O0 m) cO (InvO m) g st)
      (fun _ _ ⟨g1, hn, hO1⟩ => (oStep hp hpre hO1).bind fun _ ⟨_, hI, hi2, _⟩ =>
        (inner hp hpre hmul hI).mono fun _ h => h.elim .inl fun ⟨g3, hO3, hi3⟩ =>
          .inr ⟨_, by have := hO1.p.2.1; omega, g3, rfl, hO3⟩) ⟨g, rfl, hO⟩

/-- **The contract** with `Pre`. -/
theorem spec (hp : Placed code k) (hlibc : Alloc.Libc)
    (hmul : Spec (Labels.label X86.Code.F.X86_mul_b93ad682.sym) FieldMul.Pre FieldMul.Post) :
    Spec (Host.addrOf k) Pre Post := fun m hpre => specH hp hlibc hmul m hpre.h

end

end

end X86.Auto.ETS
