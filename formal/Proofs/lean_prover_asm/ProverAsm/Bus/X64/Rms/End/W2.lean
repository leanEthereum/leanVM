module

public import ProverAsm.Bus.X64.Rms.End.Defs
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Rms.End.Defs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.RoundMessageScalarClosure1

/-! # `round_message_scalar`'s window: the block's end, walk 2, from `c834` to `c875` -/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.RoundMessageScalarClosure1 (code)

set_option Elab.async false

sym_walk we2 := run code jt [c875.i] c834.i c834.S

public section

theorem edgeE2 : edgeOk2 (σE we2.S0 c875 5 340) c834 c875 5 we2.S0 dirtyB = true := by heavy_decide

theorem factsE2 : factsOk RXN (σE we2.S0 c875 5 340) Fc834 Fc875 (fun _ _ _ => []) = true := by
  heavy_decide

end

end ProverAsm.Bus.X64.Rms
