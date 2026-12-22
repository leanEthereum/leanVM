module

public import ProverAsm.Bus.X64.Rms.Ctl
public import ProverAsm.Heavy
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

theorem exit923 : exitOk 728 f923.toCut w923.S0 (.var 16) (dirtyB ++ [(1, 0, 96)]) = true := by heavy_decide


end

end ProverAsm.Bus.X64.Rms
