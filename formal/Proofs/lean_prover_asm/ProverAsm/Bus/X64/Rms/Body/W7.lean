module

public import ProverAsm.Bus.X64.Rms.Body.Defs
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Rms.Body.Defs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.RoundMessageScalarClosure1

/-! # `round_message_scalar`'s window: the pair's body, walk 7, from `c435` to `c451` -/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.RoundMessageScalarClosure1 (code)

set_option Elab.async false

sym_walk w7 := run code jt [c451.i] c435.i c435.S

public section

theorem edge7 : edgeOk2 (σAt w7.S0 c451 304) c435 c451 7 w7.S0 dirtyB = true := by heavy_decide

theorem facts7 : factsOk R0 (σAt w7.S0 c451 304) Fc435 Fc451 (fun _ _ _ => []) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Rms
