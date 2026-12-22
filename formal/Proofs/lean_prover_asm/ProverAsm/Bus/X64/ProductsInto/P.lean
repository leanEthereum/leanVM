module

public import ProverAsm.Bus.X64.ProductsInto.Facts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.ProductsInto.Facts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProductsInto

/-!
# `gkr::products_into`: the panics

From each panic's cut the walk calls `panic_bounds_check` or `assert_failed`, stop entries
(`AtStop`).
-/

namespace ProverAsm.Bus.X64.ProductsInto

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.GkrProductsInto

set_option Elab.async false

@[expose] public section

sym_walk wP16 := run code (jumpTable code) cuts p16.i p16.S
sym_walk wP17 := run code (jumpTable code) cuts p17.i p17.S
sym_walk wP18 := run code (jumpTable code) cuts p18.i p18.S
sym_walk wP19 := run code (jumpTable code) cuts p19.i p19.S

section
variable [Host] {k S : Nat} {cur : List E} {m0 : MachineData} {g : Nat → BitVec 64}
  {st : MachineState} {P : (Nat → BitVec 64) → MachineData → Prop}

theorem p16_step (hp : Placed code k) (hA : At2 k m0 48 (Out S m0) (Hout cur m0) p16 P g st) :
    Eventually (step1 Host.exe) AtStop st :=
  At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wP16 ⟨rfl, trivial⟩
    ⟨fun _ ⟨_, _, hpc⟩ => .done _ ⟨_, by simp [stopEntries], hpc.1⟩, trivial⟩

theorem p17_step (hp : Placed code k) (hA : At2 k m0 48 (Out S m0) (Hout cur m0) p17 P g st) :
    Eventually (step1 Host.exe) AtStop st :=
  At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wP17 ⟨rfl, trivial⟩
    ⟨fun _ ⟨_, _, hpc⟩ => .done _ ⟨_, by simp [stopEntries], hpc.1⟩, trivial⟩

theorem p18_step (hp : Placed code k) (hA : At2 k m0 48 (Out S m0) (Hout cur m0) p18 P g st) :
    Eventually (step1 Host.exe) AtStop st :=
  At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wP18 ⟨rfl, trivial⟩
    ⟨fun _ ⟨_, _, hpc⟩ => .done _ ⟨_, by simp [stopEntries], hpc.1⟩, trivial⟩

theorem p19_step (hp : Placed code k) (hA : At2 k m0 48 (Out S m0) (Hout cur m0) p19 P g st) :
    Eventually (step1 Host.exe) AtStop st :=
  At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wP19 ⟨rfl, trivial⟩
    ⟨fun _ ⟨_, _, hpc⟩ => .done _ ⟨_, by simp [stopEntries], hpc.1⟩, trivial⟩

end

end

end ProverAsm.Bus.X64.ProductsInto
