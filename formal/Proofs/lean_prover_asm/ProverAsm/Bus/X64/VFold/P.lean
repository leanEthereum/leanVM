module

public import ProverAsm.Bus.X64.VFold.Cuts
public import Bridge.ProverAsm.Statement.Runtime.Basic
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.VFold.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4

/-!
# `vertical::fold`'s task: the panics

From each panic's cut the walk calls `slice_index_fail` or `panic_bounds_check`, stop entries
(`AtStop`), whatever the cut's facts.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.FoldClosure4 ProverAsm.Runtime

set_option Elab.async false

@[expose] public section

sym_walk wP54 := run code jumpTargets cuts p54.i p54.S
sym_walk wP37 := run code jumpTargets cuts p37.i p37.S
sym_walk wP64 := run code jumpTargets cuts p64.i p64.S
sym_walk wP12 := run code jumpTargets cuts p12.i p12.S

section
variable [Host] {k fsz : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

theorem p54_step (hp : Placed code k) (hA : At2 k m0 fsz Out H p54 P g st) :
    Eventually (step1 Host.exe) AtStop st :=
  At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wP54 ⟨rfl, trivial⟩
    ⟨fun _ ⟨_, _, hpc⟩ => .done _ ⟨_, by simp [stopEntries], hpc.1⟩, trivial⟩

theorem p37_step (hp : Placed code k) (hA : At2 k m0 fsz Out H p37 P g st) :
    Eventually (step1 Host.exe) AtStop st :=
  At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wP37 ⟨rfl, trivial⟩
    ⟨fun _ ⟨_, _, hpc⟩ => .done _ ⟨_, by simp [stopEntries], hpc.1⟩, trivial⟩

theorem p64_step (hp : Placed code k) (hA : At2 k m0 fsz Out H p64 P g st) :
    Eventually (step1 Host.exe) AtStop st :=
  At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wP64 ⟨rfl, trivial⟩
    ⟨fun _ ⟨_, _, hpc⟩ => .done _ ⟨_, by simp [stopEntries], hpc.1⟩, trivial⟩

theorem p12_step (hp : Placed code k) (hA : At2 k m0 fsz Out H p12 P g st) :
    Eventually (step1 Host.exe) AtStop st :=
  At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wP12 ⟨rfl, trivial⟩
    ⟨fun _ ⟨_, _, hpc⟩ => .done _ ⟨_, by simp [stopEntries], hpc.1⟩, trivial⟩

end

end

end ProverAsm.Bus.X64.VFold
