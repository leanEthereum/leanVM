module

public import X86.Auto.MCFilled32Cuts
public import X86.Auto.PoolTask
public meta import X86.Auto.MCFilled32Cuts
public meta import X86.Auto.PoolWrap

/-!
# `Stable_parallel_map_collect_e311b386` (`map_collect`) by the generic wrapper

Elements of 32 bytes, the closure the word RDX itself, `__rust_alloc`, an overflow test; the
tasks' family the standard one (`SlotsFam.std`), its facts (`MCW.StdFam`: the tasks' contracts at the closure, the
items) the caller's.
-/

namespace X86.Auto.MCFilled32

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Stable_parallel_map_collect_e311b386 X86.Pilot
  X86.Pilot.DispatchKit

@[expose] public section

/-- The overflow test's trap leaf is unreachable below `nlim`. -/
theorem trapRef [Labels] (env : Env) (hb : (env.vars 4).toNat < 288230376151711744) : ¬ CondsOk env trapC := by
  intro h
  unfold trapC at h
  simp only [CondsOk, AllOf, and_true] at h
  ov_tac env h


/-- The wrapper's code. -/
def W : MCW where
  code := code
  jumps := jumps
  stops := sk.stops
  fsz := 48
  ret0 := cE.ret
  alloc := MCW.rustAllocL
  rust := true
  al := 8
  cA := cA
  cD := cD
  cZ := cA
  zt := false
  cp := true
  aln := 1
  nb := 9223372036854775808
  nlim := 288230376151711744
  trap := trapC
  trapRef := trapRef

/-- The task's code. -/
abbrev task : Label := X86.Code.F.New_call_2d27f094.sym

theorem ok : W.ok 32 8 task = true := by decide +kernel

/-- **`map_collect`** on one thread, for any items `R`, from the family's facts. -/
theorem specI [XHostV] [AllocModel] {k D S : Nat} {ro : MachineData → List (BitVec 64 × Nat)}
    {Rd R : MachineData → Nat → DataMem → BitVec 64 → Prop} (hp : Placed code k) (hx : ExtFs)
    (hd : DispatchKit.DispatchSpecI D) (hF : W.StdFam 32 8 task D S ro Rd R)
    (hra : Spec (Labels.label W.alloc) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post)) :
    Spec (Host.addrOf k) (MCPreI W (SlotsFam.std S 32 8 task ro Rd R true) D) (MCPostL 32 8 48 (D + S) R) :=
  MCW.specStdI hp hx ok hd hF (fun h => nomatch h) (fun _ => hra)

/-- **`map_collect`** on one thread over the task's own contract (`TP`, `TQ`): from the task's program theorem. -/
theorem specT [XHostV] [AllocModel] {k D S : Nat} {ro : MachineData → List (BitVec 64 × Nat)}
    {TP : MachineData → Prop} {TQ : MachineData → MachineData → Prop}
    {R : MachineData → Nat → DataMem → BitVec 64 → Prop} (hp : Placed code k) (hx : ExtFs)
    (hd : DispatchKit.DispatchSpecI D) (ht : Spec (Labels.label task) TP TQ)
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < 32, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      R m i d a → R m i d' a)
    (hra : Spec (Labels.label W.alloc) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post)) :
    Spec (Host.addrOf k) (MCPreT W S 32 8 task ro TP TQ R D) (MCPostL 32 8 48 (D + S) R) :=
  MCW.specT hp hx ok hd ht hR (fun h => nomatch h) (fun _ => hra)

end

end X86.Auto.MCFilled32
