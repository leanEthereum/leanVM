module

public import X86.Pilot.SweepHint13Program
public import X86.Pilot.SweepHint10Program
public import X86.Pilot.SweepHint9Program
public import X86.Pilot.SweepHint8Program
public import X86.Pilot.SweepHint7Program
public import X86.Pilot.SweepHint6Program
public import X86.Pilot.SweepHint2Program

/-!
# `cpu::execute::apply_hint` over its arms

`hintBP`, `hintQ`: each arm's precondition and postcondition by the hint's tag (`RHint`'s variants in order).
`applyHintArms`: `apply_hint` in the program with the proved arms discharged; the bodies of arms 1 (`AllocFrames`), 3
(`AllocDyn`) and 4 (`AllocArm`) are still hypotheses, under their own `BP` and `Q`.
-/

namespace X86.Pilot.AHxAr

@[expose] public section

variable [XHost] [AllocModel]

/-- Arm `t`'s precondition. -/
def hintBP (BP1 BP3 BP4 : MachineData → Prop) : Nat → MachineData → Prop
  | 0 => ApplyHint.Frame.BP
  | 1 => BP1
  | 2 => BP2
  | 3 => BP3
  | 4 => BP4
  | 5 => AHxCa.BP
  | 6 => AHxWit.BP
  | 7 => AHxWh.BP
  | 8 => AHxLc.BP
  | 9 => AHxBd.BP
  | 10 => AHxBe.BP
  | 11 => AHxDg.BP
  | 12 => AHxWe.BP
  | 13 => AHxLimb.BP
  | 14 => AHxInv.BP
  | 15 => ApplyHint.Print.BP
  | _ => fun _ => False

/-- Arm `t`'s postcondition. -/
def hintQ (Q1 Q3 Q4 : MachineData → MachineData → Prop) : Nat → MachineData → MachineData → Prop
  | 0 => ApplyHint.Frame.Q
  | 1 => Q1
  | 2 => Q2
  | 3 => Q3
  | 4 => Q4
  | 5 => AHxCa.Q
  | 6 => AHxWit.Q
  | 7 => AHxWh.Q
  | 8 => AHxLc.Q
  | 9 => AHxBd.Q
  | 10 => AHxBe.Q
  | 11 => AHxDg.Q
  | 12 => AHxWe.Q
  | 13 => AHxLimb.Q
  | 14 => AHxInv.Q
  | 15 => ApplyHint.Print.Q
  | _ => fun _ _ => False

end

end X86.Pilot.AHxAr

namespace X86.Pilot

@[expose] public section

/-- **`cpu::execute::apply_hint`** at its address in the program: arm `t`'s postcondition at the hint's tag `t` under
the dispatch's and the arm's preconditions, the arms 1, 3 and 4 given. -/
theorem applyHintArms [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {BP1 BP3 BP4 : MachineData → Prop} {Q1 Q3 Q4 : MachineData → MachineData → Prop}
    (h1 : ApplyHint.BodyOk X86.Code.F.Execute_apply_hint.offset 1 BP1 Q1)
    (h3 : ApplyHint.BodyOk X86.Code.F.Execute_apply_hint.offset 3 BP3 Q3)
    (h4 : ApplyHint.BodyOk X86.Code.F.Execute_apply_hint.offset 4 BP4 Q4) :
    Spec (Host.addrOf X86.Code.F.Execute_apply_hint.offset)
      (fun m => ApplyHint.Pre m ∧ AHxAr.hintBP BP1 BP3 BP4 (ApplyHint.tagOf m) m)
      (fun m m' => AHxAr.hintQ Q1 Q3 Q4 (ApplyHint.tagOf m) m m') :=
  applyHint h fun t ht => match t, ht with
    | 0, _ => applyHintFrame h hlibc
    | 1, _ => h1
    | 2, _ => applyHintAlloc h hlibc
    | 3, _ => h3
    | 4, _ => h4
    | 5, _ => applyHintCellAddr h hlibc
    | 6, _ => applyHintWit h hlibc
    | 7, _ => applyHintWitHeap h hlibc
    | 8, _ => applyHintLog2 h hlibc
    | 9, _ => applyHintBits h hlibc
    | 10, _ => applyHintBitsExp h hlibc
    | 11, _ => applyHintDigits h hlibc
    | 12, _ => applyHintWindows h hlibc
    | 13, _ => applyHintLimbs h hlibc
    | 14, _ => applyHintInv h hlibc
    | 15, _ => applyHintPrint h hlibc
    | _ + 16, ht => absurd ht (by omega)

end

end X86.Pilot
