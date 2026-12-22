module

public import ProverAsm.Bus.X64.Rms.Body.Defs
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Rms.Body.Defs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.RoundMessageScalarClosure1

/-! # `round_message_scalar`'s window: the pair's body, walk 1, from `b0` to `c271` -/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.RoundMessageScalarClosure1 (code)

set_option Elab.async false

sym_walk w1 := run code jt [c271.i] b0.i b0.S

public section

theorem edge1 : edgeOk2 (σAt w1.S0 c271 200) b0 c271 7 w1.S0 dirtyB = true := by heavy_decide

theorem facts1 : factsOk R0 (σAt w1.S0 c271 200) Fb0 Fc271 (fun _ _ _ => []) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Rms
