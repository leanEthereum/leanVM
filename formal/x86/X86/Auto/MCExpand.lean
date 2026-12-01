module

public import X86.Auto.MCExpandCuts
public import X86.Auto.PoolTask
public meta import X86.Auto.MCExpandCuts
public meta import X86.Auto.PoolWrap

/-!
# `Stable_parallel_map_collect_78379a6d` (`map_collect`) by the generic wrapper

Elements of 128 bytes, the closure's 40 bytes copied, `posix_memalign`, an overflow test; the
tasks' family the standard one (`SlotsFam.std`), its facts (`MCW.StdFam`: the tasks' contracts at the closure, the
items) the caller's.
-/

namespace X86.Auto.MCExpand

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Stable_parallel_map_collect_78379a6d X86.Pilot
  X86.Pilot.DispatchKit

@[expose] public section

/-- The overflow test's trap leaf is unreachable below `nlim`. -/
theorem trapRef [Labels] (env : Env) (hb : (env.vars 4).toNat < 72057594037927936) : ¬ CondsOk env trapC := by
  intro h
  unfold trapC at h
  simp only [CondsOk, AllOf, and_true] at h
  ov_tac env h


/-- The wrapper's code. -/
def W : MCW where
  code := code
  jumps := jumps
  stops := sk.stops
  fsz := 80
  ret0 := cE.ret
  alloc := "posix_memalign"
  rust := false
  al := 32
  cA := cA
  cD := cD
  cZ := cZ
  zs := true
  aln := 32
  pm := true
  nb := 9223372036854775777
  nlim := 72057594037927936
  trap := trapC
  trapRef := trapRef

/-- The task's code. -/
abbrev task : Label := X86.Code.F.New_call_50580ca7.sym

theorem ok : W.ok 128 40 task = true := by decide +kernel

/-- **`map_collect`** on one thread, for any items `R`, from the family's facts. -/
theorem specI [XHostV] [AllocModel] {k D S : Nat} {ro : MachineData → List (BitVec 64 × Nat)}
    {Rd R : MachineData → Nat → DataMem → BitVec 64 → Prop} (hp : Placed code k) (hx : ExtFs)
    (hd : DispatchKit.DispatchSpecI D) (hF : W.StdFam 128 40 task D S ro Rd R)
    (hpm : Spec (Labels.label "posix_memalign") PosixMemalignPre PmSuccess) :
    Spec (Host.addrOf k) (MCPreI W (SlotsFam.std S 128 40 task ro Rd R) D) (MCPostL 128 32 80 (D + S) R) :=
  MCW.specStdI hp hx ok hd hF (fun h => nomatch h) (fun h => nomatch h) (fun _ => hpm)

/-- **`map_collect`** on one thread over the task's own contract (`TP`, `TQ`): from the task's program theorem. -/
theorem specT [XHostV] [AllocModel] {k D S : Nat} {ro : MachineData → List (BitVec 64 × Nat)}
    {TP : MachineData → Prop} {TQ : MachineData → MachineData → Prop}
    {R : MachineData → Nat → DataMem → BitVec 64 → Prop} (hp : Placed code k) (hx : ExtFs)
    (hd : DispatchKit.DispatchSpecI D) (ht : Spec (Labels.label task) TP TQ)
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < 128, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      R m i d a → R m i d' a)
    (hpm : Spec (Labels.label "posix_memalign") PosixMemalignPre PmSuccess) :
    Spec (Host.addrOf k) (MCPreT W S 128 40 task ro TP TQ R D) (MCPostL 128 32 80 (D + S) R) :=
  MCW.specT hp hx ok hd ht hR (fun h => nomatch h) (fun h => nomatch h) (fun _ => hpm)

end

end X86.Auto.MCExpand
