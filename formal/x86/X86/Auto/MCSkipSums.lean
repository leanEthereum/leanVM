module

public import X86.Auto.MCSkipSumsCuts
public import X86.Auto.PoolTask
public meta import X86.Auto.MCSkipSumsCuts
public meta import X86.Auto.PoolWrap

/-!
# `Stable_parallel_map_collect_3a8ce62e` (`map_collect`) by the generic wrapper

Elements of 5184 bytes, the closure's 32 bytes copied, `malloc`; the
tasks' family the standard one (`SlotsFam.std`), its facts (`MCW.StdFam`: the tasks' contracts at the copied
closure, the items) the caller's.
-/

namespace X86.Auto.MCSkipSums

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Stable_parallel_map_collect_3a8ce62e X86.Pilot
  X86.Pilot.DispatchKit

@[expose] public section

/-- The wrapper's code. -/
def W : MCW where
  code := code
  jumps := jumps
  stops := sk.stops
  fsz := 80
  ret0 := cE.ret
  alloc := "malloc"
  rust := false
  al := 16
  cA := cA
  cD := cD
  cZ := cZ

/-- The task's code. -/
abbrev task : Label := X86.Code.F.New_call_abe710e4.sym

theorem ok : W.ok 5184 32 task = true := by decide +kernel

/-- **`map_collect`** on one thread, for any items `R`, from the family's facts. -/
theorem specI [XHostV] [AllocModel] {k D S : Nat} {ro : MachineData → List (BitVec 64 × Nat)}
    {Rd R : MachineData → Nat → DataMem → BitVec 64 → Prop} (hp : Placed code k) (hx : ExtFs)
    (hd : DispatchKit.DispatchSpecI D) (hF : W.StdFam 5184 32 task D S ro Rd R)
    (hmal : Spec (Labels.label "malloc") MallocPre (Success MallocPost)) :
    Spec (Host.addrOf k) (MCPreI W (SlotsFam.std S 5184 32 task ro Rd R) D) (MCPostL 5184 16 80 (D + S) R) :=
  MCW.specStdI hp hx ok hd hF (fun _ => hmal) (fun h => nomatch h)

/-- **`map_collect`** on one thread over the task's own contract (`TP`, `TQ`): from the task's program theorem. -/
theorem specT [XHostV] [AllocModel] {k D S : Nat} {ro : MachineData → List (BitVec 64 × Nat)}
    {TP : MachineData → Prop} {TQ : MachineData → MachineData → Prop}
    {R : MachineData → Nat → DataMem → BitVec 64 → Prop} (hp : Placed code k) (hx : ExtFs)
    (hd : DispatchKit.DispatchSpecI D) (ht : Spec (Labels.label task) TP TQ)
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < 5184, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      R m i d a → R m i d' a)
    (hmal : Spec (Labels.label "malloc") MallocPre (Success MallocPost)) :
    Spec (Host.addrOf k) (MCPreT W S 5184 32 task ro TP TQ R D) (MCPostL 5184 16 80 (D + S) R) :=
  MCW.specT hp hx ok hd ht hR (fun _ => hmal) (fun h => nomatch h)

end

end X86.Auto.MCSkipSums
