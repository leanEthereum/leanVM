module

public import ProverAsm.Bus.X64.Rms.Body.Defs
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Rms.Body.Defs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.RoundMessageScalarClosure1

/-! # `round_message_scalar`'s window: the pair's body, walk 4, from `c336` to `c369` -/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.RoundMessageScalarClosure1 (code)

set_option Elab.async false

sym_walk w4 := run code jt [c369.i] c336.i c336.S

public section

theorem edge4 : edgeOk2 (σAt w4.S0 c369 269) c336 c369 7 w4.S0 dirtyB = true := by heavy_decide

theorem facts4 : factsOk R0 (σAt w4.S0 c369 269) Fc336 Fc369 (fun _ _ _ => []) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Rms
