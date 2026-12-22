module

public import ProverAsm.Bus.X64.Rms.Body.Defs
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Rms.Body.Defs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.RoundMessageScalarClosure1

/-! # `round_message_scalar`'s window: the pair's body, walk 3, from `c308` to `c336` -/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.RoundMessageScalarClosure1 (code)

set_option Elab.async false

sym_walk w3 := run code jt [c336.i] c308.i c308.S

public section

theorem edge3 : edgeOk2 (σAt w3.S0 c336 251) c308 c336 7 w3.S0 dirtyB = true := by heavy_decide

theorem facts3 : factsOk R0 (σAt w3.S0 c336 251) Fc308 Fc336 (fun _ _ _ => []) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Rms
