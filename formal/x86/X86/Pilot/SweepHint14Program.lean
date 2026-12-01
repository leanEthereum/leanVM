module

public import X86.Pilot.SweepHint15Program
public import X86.Pilot.SweepHint10Program
public import X86.Pilot.SweepHint9Program
public import X86.Pilot.SweepHint8Program
public import X86.Pilot.SweepHint7Program
public import X86.Pilot.SweepHint6Program
public import X86.Pilot.SweepHint2Program

/-!
# `cpu::execute::apply_hint` over its arms

`hintBP`, `hintQ`: each arm's precondition and postcondition by the hint's tag (`RHint`'s variants in order).
`applyHintArms`: `apply_hint` in the program, every arm proved from its callees' program theorems except
`put_witness`, the hypothesis `hExecPutWitness` (arms 6 and 7 use it), which `AutoPutWitnessProgram.execPutWitness`
proves of the present code: its `applyHintArmsP` is this theorem with it discharged.
-/

namespace X86.Pilot.AHxAr

@[expose] public section

variable [XHostV] [AllocModel]

/-- Arm `t`'s precondition. -/
def hintBP : Nat → MachineData → Prop
  | 0 => ApplyHint.Frame.BP
  | 1 => AHxAf.BP
  | 2 => BP2
  | 3 => AHxAd.BP
  | 4 => AHxAa.BP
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
def hintQ : Nat → MachineData → MachineData → Prop
  | 0 => ApplyHint.Frame.Q
  | 1 => AHxAf.Q
  | 2 => Q2
  | 3 => AHxAd.Q
  | 4 => AHxAa.Q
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
the dispatch's and the arm's preconditions. -/
theorem applyHintArms [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hExecPutWitness : ∀ (_ : Alloc.Libc), Spec (Host.addrOf X86.Code.F.Execute_put_witness_80a08d3f.offset) PWit.Pre PWit.Post) :
    Spec (Host.addrOf X86.Code.F.Execute_apply_hint_73260f48.offset)
      (fun m => ApplyHint.Pre m ∧ AHxAr.hintBP (ApplyHint.tagOf m) m)
      (fun m m' => AHxAr.hintQ (ApplyHint.tagOf m) m m') :=
  applyHint h fun t ht => match t, ht with
    | 0, _ => applyHintFrame h hlibc
    | 1, _ => applyHintAllocFrames h hlibc
    | 2, _ => applyHintAlloc h hlibc
    | 3, _ => applyHintAllocDyn h hlibc
    | 4, _ => applyHintAllocArm h hlibc
    | 5, _ => applyHintCellAddr h hlibc
    | 6, _ => applyHintWit (hExecPutWitness := hExecPutWitness) h hlibc
    | 7, _ => applyHintWitHeap (hExecPutWitness := hExecPutWitness) h hlibc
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
