module

public import X86.Auto.FRMCCuts
public import X86.Auto.FRWrap2
public meta import X86.Auto.FRMCCuts
public meta import X86.Auto.FRWrap2

/-!
# `Stable_parallel_map_collect_0e1715cd` (`map_collect` for `find_first`) by the wrapper with no `n = 0` test

Elements of 16 bytes (`Option<usize>`), the closure's 32 bytes copied, `__rust_alloc`, the task `grind_from`'s block
search (`New_call_6d209e4f`).
-/

namespace X86.Auto.FRMC

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Stable_parallel_map_collect_0e1715cd X86.Pilot
  X86.Pilot.DispatchKit

@[expose] public section

/-- The wrapper's code (`cZ` unused). -/
def W : MCW where
  code := code
  jumps := jumps
  stops := sk.stops
  fsz := 80
  ret0 := cE.ret
  alloc := MCW.rustAllocL
  rust := true
  al := 8
  cA := cA
  cD := cD
  cZ := cA

/-- The task's code. -/
abbrev task : Label := X86.Code.F.New_call_6d209e4f.sym

theorem ok : W.okN 16 32 task = true := by decide +kernel

/-- **`map_collect`** on one thread, `n > 0`, for any items `R`, from the family's facts. -/
theorem specI [XHost] [AllocModel] {k D S : Nat} {ro : MachineData → List (BitVec 64 × Nat)}
    {Rd R : MachineData → Nat → DataMem → BitVec 64 → Prop} (hp : Placed code k) (hx : ExtFs)
    (hd : DispatchKit.DispatchSpecI D) (hF : W.StdFam 16 32 task D S ro Rd R)
    (hra : Spec (Labels.label W.alloc) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post)) :
    Spec (Host.addrOf k) (fun m => MCPreI W (SlotsFam.std S 16 32 task ro Rd R) D m ∧ 0 < nIn m)
      (MCPostL 16 8 80 (D + S) R) :=
  MCW.specNStdI hp hx ok hd hF (fun h => nomatch h) (fun _ => hra)

end

end X86.Auto.FRMC
