module

public import ProverAsm.Bus.X64.Rms.Body.Defs
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Rms.Body.Defs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.RoundMessageScalarClosure1

/-! # `round_message_scalar`'s window: the pair's body, walk 2, from `c271` to `c308` -/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.RoundMessageScalarClosure1 (code)

set_option Elab.async false

sym_walk w2 := run code jt [c308.i] c271.i c271.S

public section

theorem edge2 : edgeOk2 (σAt w2.S0 c308 235) c271 c308 7 w2.S0 dirtyB = true := by heavy_decide

theorem facts2 : factsOk R0 (σAt w2.S0 c308 235) Fc271 Fc308 (fun _ _ _ => []) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Rms
