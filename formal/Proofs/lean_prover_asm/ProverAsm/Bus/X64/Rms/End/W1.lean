module

public import ProverAsm.Bus.X64.Rms.End.Defs
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Rms.End.Defs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.RoundMessageScalarClosure1

/-! # `round_message_scalar`'s window: the block's end, walk 1, from `x802` to `c834` -/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.RoundMessageScalarClosure1 (code)

set_option Elab.async false

sym_walk we1 := run code jt [c834.i] x802.i x802.S

public section

theorem edgeE1 : edgeOk2 (σE we1.S0 c834 5 300) x802 c834 5 we1.S0 dirtyB = true := by heavy_decide

theorem factsE1 : factsOk RX (σE we1.S0 c834 5 300) Fx802 Fc834 (fun _ _ _ => []) = true := by
  heavy_decide

end

end ProverAsm.Bus.X64.Rms
