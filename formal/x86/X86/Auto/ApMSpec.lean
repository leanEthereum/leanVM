module

public import X86.Auto.ApMS10
public meta import X86.Auto.ApMS10
public meta import X86.Sym

/-!
# `apply_map`: the contract

Turn 0 (`s2` to `s5` per coefficient, by one `Sym.loop` on the coefficients left), turn 1's start (`s6`), then per
coefficient `s7`, `s8` and the squaring loop (`s9`, `s10`, one `Sym.loop` on the squarings left), by one `Sym.loop`
on the coefficients left.
-/

namespace X86.Auto.ApM

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Ring_switch_apply_map_4f483979
open X86.Pilot.LayerMulAdd (mulP pxor)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- One coefficient of turn 0. -/
theorem iter0 (hp : Placed code k) (hpre : PreV m)
    (hmul : Spec (Labels.label X86.Code.F.Field_mul_34eb0621.sym) FieldMul.Pre FieldMul.Post)
    (hrm : Spec (Labels.label X86.Code.F.Try_map_d5110cf3.sym) ReduceMap.Pre ReduceMap.Post)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 280 [] c2 (IH 0 m) g st) :
    Eventually stepX (fun st' => (∃ g', At2H k m 280 [] c6 (IB m) g' st') ∨
      ∃ g', At2H k m 280 [] c2 (IH 0 m) g' st' ∧ jN m 0 g' = jN m 0 g + 1) st :=
  (s2 hp hpre hmul hA).bind fun _ ⟨g3, h3⟩ =>
    (s3 hp hpre { h3 with p := h3.p.1 }).bind fun _ ⟨g4, h4⟩ =>
      (s4 hp hpre hrm { h4 with p := h4.p.1 }).bind fun _ ⟨g5, h5⟩ =>
        (s5 hp hpre { h5 with p := h5.p.1 }).mono fun _ r => r.elim .inl fun ⟨g6, hB, ej⟩ =>
          .inr ⟨g6, hB, by
            have e : jN m 0 g5 = jN m 0 g := by
              unfold jN; rw [h5.p.2, h4.p.2, h3.p.2]
            rw [ej, e]⟩

/-- **Turn 0**: from its first coefficient to turn 1's start. -/
theorem turn0 (hp : Placed code k) (hpre : PreV m)
    (hmul : Spec (Labels.label X86.Code.F.Field_mul_34eb0621.sym) FieldMul.Pre FieldMul.Post)
    (hrm : Spec (Labels.label X86.Code.F.Try_map_d5110cf3.sym) ReduceMap.Pre ReduceMap.Post)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 280 [] c2 (IH 0 m) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m 280 [] c6 (IB m) g' st') st :=
  Sym.loop (Q := fun st' => ∃ g', At2H k m 280 [] c6 (IB m) g' st')
    (fun n st => ∃ g, n = 8 - jN m 0 g ∧ At2H k m 280 [] c2 (IH 0 m) g st)
    (fun _ _ ⟨g, hn, hA⟩ => (iter0 hp hpre hmul hrm hA).mono fun _ r => r.elim .inl fun ⟨g', hB, ej⟩ =>
      .inr ⟨_, by have := hB.p.2.2.2.1; omega, g', rfl, hB⟩)
    ⟨g, rfl, hA⟩

/-- **The squaring loop** of one coefficient of turn 1. -/
theorem inner (hp : Placed code k) (hpre : PreV m)
    (hrm : Spec (Labels.label X86.Code.F.Try_map_d5110cf3.sym) ReduceMap.Pre ReduceMap.Post)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 280 [] c9 (IQ m) g st) :
    Eventually stepX (fun st' => Ret m st' ∨
      ∃ g', At2H k m 280 [] c7 (fun g' d => IH 1 m g' d ∧ FlagOK g') g' st' ∧ jN m 1 g' = jN m 1 g + 1) st :=
  Sym.loop (Q := fun st' => Ret m st' ∨
      ∃ g', At2H k m 280 [] c7 (fun g' d => IH 1 m g' d ∧ FlagOK g') g' st' ∧ jN m 1 g' = jN m 1 g + 1)
    (fun n st => ∃ g', n = 8 - (g' 30).toNat ∧ jN m 1 g' = jN m 1 g ∧ At2H k m 280 [] c9 (IQ m) g' st)
    (fun _ _ ⟨g', hn, hj, hA'⟩ => (s9 hp hpre hrm hA').bind fun _ ⟨g10, h10⟩ =>
      (s10 hp hpre { h10 with p := h10.p.1.1 }).mono fun _ r => r.elim (fun hr => .inl (.inl hr)) fun r2 =>
        r2.elim (fun ⟨g'', hB, hc, h21⟩ => .inr ⟨_, by
            have := hB.p.2.2.2.2.2.2.1
            have e : (g'' 30).toNat = (g' 30).toNat + 1 := by rw [hc, h10.p.1.2]
            omega, g'', rfl, by
            unfold jN at hj ⊢
            rw [h21, h10.p.2, hj], hB⟩)
          fun ⟨g'', hB, ej⟩ => .inl (.inr ⟨g'', hB, by
            have e : jN m 1 g10 = jN m 1 g' := by unfold jN; rw [h10.p.2]
            rw [ej, e, hj]⟩))
    ⟨g, rfl, rfl, hA⟩

/-- One coefficient of turn 1. -/
theorem iter1 (hp : Placed code k) (hpre : PreV m)
    (hmul : Spec (Labels.label X86.Code.F.Field_mul_34eb0621.sym) FieldMul.Pre FieldMul.Post)
    (hrm : Spec (Labels.label X86.Code.F.Try_map_d5110cf3.sym) ReduceMap.Pre ReduceMap.Post)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 280 [] c7 (fun g' d => IH 1 m g' d ∧ FlagOK g') g st) :
    Eventually stepX (fun st' => Ret m st' ∨
      ∃ g', At2H k m 280 [] c7 (fun g' d => IH 1 m g' d ∧ FlagOK g') g' st' ∧ jN m 1 g' = jN m 1 g + 1) st :=
  (s7 hp hpre hmul hA).bind fun _ ⟨g8, h8⟩ =>
    (s8 hp hpre { h8 with p := h8.p.1 }).bind fun _ ⟨g9, h9⟩ =>
      (inner hp hpre hrm { h9 with p := h9.p.1 }).mono fun _ r => r.elim .inl fun ⟨g', hB, ej⟩ =>
        .inr ⟨g', hB, by
          have e : jN m 1 g9 = jN m 1 g := by unfold jN; rw [h9.p.2, h8.p.2]
          rw [ej, e]⟩

/-- **Turn 1**: from its first coefficient to the return. -/
theorem turn1 (hp : Placed code k) (hpre : PreV m)
    (hmul : Spec (Labels.label X86.Code.F.Field_mul_34eb0621.sym) FieldMul.Pre FieldMul.Post)
    (hrm : Spec (Labels.label X86.Code.F.Try_map_d5110cf3.sym) ReduceMap.Pre ReduceMap.Post)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 280 [] c7 (fun g' d => IH 1 m g' d ∧ FlagOK g') g st) :
    Eventually stepX (Ret m) st :=
  Sym.loop (Q := Ret m)
    (fun n st => ∃ g, n = 8 - jN m 1 g ∧ At2H k m 280 [] c7 (fun g' d => IH 1 m g' d ∧ FlagOK g') g st)
    (fun _ _ ⟨g, hn, hA⟩ => (iter1 hp hpre hmul hrm hA).mono fun _ r => r.elim .inl fun ⟨g', hB, ej⟩ =>
      .inr ⟨_, by have := hB.p.1.2.2.2.1; omega, g', rfl, hB⟩)
    ⟨g, rfl, hA⟩

/-- **`apply_map`'s contract.** -/
theorem spec (hp : Placed code k)
    (hmul : Spec (Labels.label X86.Code.F.Field_mul_34eb0621.sym) FieldMul.Pre FieldMul.Post)
    (hrm : Spec (Labels.label X86.Code.F.Try_map_d5110cf3.sym) ReduceMap.Pre ReduceMap.Post) :
    Spec (Host.addrOf k) PreV PostV := fun _ hpre =>
  (entry hp hpre).bind fun _ ⟨_, h1⟩ => (s1 hp hpre h1).bind fun _ ⟨_, h2⟩ =>
    (turn0 hp hpre hmul hrm h2).bind fun _ ⟨_, h6⟩ => (s6 hp hpre h6).bind fun _ ⟨_, h7⟩ =>
      turn1 hp hpre hmul hrm h7

end

end

end X86.Auto.ApM
