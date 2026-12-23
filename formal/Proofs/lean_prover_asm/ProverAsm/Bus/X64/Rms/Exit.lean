module

public import ProverAsm.Bus.X64.Rms.Ctl
public import ProverAsm.Heavy
public import ProverAsm.Bus.X64.Products.Defs
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Rms.Ctl
public meta import Bridge.ProverX64V3Clmul.Code.Bus.RoundMessageScalarClosure1

/-!
# `round_message_scalar`'s window: the final store and the panics

From `f923` the totals stored to the message and the return (`exit923`); from each panic's cut the
call of `panic_bounds_check`.
-/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.RoundMessageScalarClosure1 (code)

set_option Elab.async false

sym_walk w923 := run code jt [] f923.i f923.S
sym_walk w937 := run code jt [] p937.i p937.S
sym_walk w942 := run code jt [] p942.i p942.S
sym_walk w948 := run code jt [] p948.i p948.S
sym_walk w953 := run code jt [] p953.i p953.S

public section

section
variable [Host] {k : Nat} {m0 : MachineData} {F : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **The panics**: each calls `panic_bounds_check`, a stop entry. -/
theorem p937_step (hp : Placed code k) (hA : At2 k m0 F Out H p937 P g st) :
    Eventually (step1 Host.exe) ProverAsm.Runtime.AtStop st :=
  At2.walk hp hA (cuts := []) (jt := jt) w937 ⟨rfl, trivial⟩
    ⟨fun _ ⟨_, _, hpc⟩ => .done _ ⟨_, by simp [ProverAsm.Runtime.stopEntries], hpc.1⟩, trivial⟩

theorem p942_step (hp : Placed code k) (hA : At2 k m0 F Out H p942 P g st) :
    Eventually (step1 Host.exe) ProverAsm.Runtime.AtStop st :=
  At2.walk hp hA (cuts := []) (jt := jt) w942 ⟨rfl, trivial⟩
    ⟨fun _ ⟨_, _, hpc⟩ => .done _ ⟨_, by simp [ProverAsm.Runtime.stopEntries], hpc.1⟩, trivial⟩

theorem p948_step (hp : Placed code k) (hA : At2 k m0 F Out H p948 P g st) :
    Eventually (step1 Host.exe) ProverAsm.Runtime.AtStop st :=
  At2.walk hp hA (cuts := []) (jt := jt) w948 ⟨rfl, trivial⟩
    ⟨fun _ ⟨_, _, hpc⟩ => .done _ ⟨_, by simp [ProverAsm.Runtime.stopEntries], hpc.1⟩, trivial⟩

theorem p953_step (hp : Placed code k) (hA : At2 k m0 F Out H p953 P g st) :
    Eventually (step1 Host.exe) ProverAsm.Runtime.AtStop st :=
  At2.walk hp hA (cuts := []) (jt := jt) w953 ⟨rfl, trivial⟩
    ⟨fun _ ⟨_, _, hpc⟩ => .done _ ⟨_, by simp [ProverAsm.Runtime.stopEntries], hpc.1⟩, trivial⟩

end

/-- The message's words the final store writes: ghost `j` at offset `o` of the message. -/
@[expose] def msgW : List (Nat × Nat) :=
  [(128, 0), (129, 8), (130, 16), (131, 24), (124, 32), (125, 40), (126, 48), (127, 56), (120, 64), (121, 72),
    (122, 80), (123, 88)]

theorem store923 : msgW.all (fun q => (List.range 8).all fun t =>
    findWrite 1 (q.2 + t) w923.S0.mem == some (.var q.1, t)) = true := by heavy_decide

theorem exit923 : exitOk 728 f923.toCut w923.S0 (.var 16) (dirtyB ++ [(1, 0, 96)]) = true := by heavy_decide


end

end ProverAsm.Bus.X64.Rms
