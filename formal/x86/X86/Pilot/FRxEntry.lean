module

public import X86.Pilot.FoldReduceSpec

/-!
# `fold_reduce` with an exact frame: the entry

`FoldReduce.Post` keeps every byte outside the stack, the registry and what was not data memory. These files
(`FRx*`) re-prove `fold_reduce`'s chain (`FoldReduceEntry` to `FoldReduceSpec`) with the frame over the stack, the
registry and the buffer (`Fx`) until `free`, after which the buffer's bytes are again not data memory: every byte
outside the stack and the registry as it was, and the one registry entry gone the buffer's, which was not data
memory (`GFr.FRPost`). Here: `Fx`, and the entry to `__rust_alloc`'s return (`toA17x`, a copy of `toA17`).
-/

namespace X86.Pilot.FRx

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldReduceWalks X86.Pilot.FoldReduce
open X86.Pilot.TransposeProg (mapped_in fresh_none inN ofNatT)
open X86.Code.F.Stable_parallel_fold_reduce_e8bfc546

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The bytes a step may change: the stack, the registry, the buffer at `p`. -/
def Fx (D : Nat) (m : MachineData) (p q : BitVec 64) : Prop :=
  InRange (K D m) (Z D) q ∨ InRange base size q ∨ InRange p (16 * nb m) q

omit [XHostV] in
/-- `Fx` within `Fr`: the buffer's bytes were not data memory. -/
theorem fx_fr {D : Nat} {m : MachineData} {d d' : DataMem} {p : BitVec 64} (hown : Fresh m.dmem d p (16 * nb m))
    (hf : SameOutside m.dmem d' (Fx D m p)) : SameOutside m.dmem d' (Fr D m) :=
  hf.mono fun _ hq ↦ hq.imp_right fun h ↦ h.imp_right fun h ↦ fresh_none hown h

end

end

end X86.Pilot.FRx
