module

public import ProverAsm.Bus.X64.Rms.Body.Defs
public import ProverAsm.Bus.X64.Rms.Ctl
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Rms.Body.Defs
public meta import ProverAsm.Bus.X64.Rms.Ctl
public meta import Bridge.ProverX64V3Clmul.Code.Bus.RoundMessageScalarClosure1

/-! # `round_message_scalar`'s window: the pair's body, walk 9, from `c474` to `h0` or, the block's last pair, to
its end (`e715`) -/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.RoundMessageScalarClosure1 (code)

set_option Elab.async false

sym_walk w9 := run code jt [h0.i, 715] c474.i c474.S

public section

theorem edge9 : edgeOk2 (σAt w9.S0 h0 60) c474 h0 5 w9.S0 dirtyB = true := by decide +kernel

theorem facts9 : factsOk R0 (σAt w9.S0 h0 60) Fc474 Fh0 (accSpec R0) = true := by decide +kernel

theorem edge9e : edgeOk2 (σAt w9.S0 e715 60) c474 e715 5 w9.S0 dirtyB = true := by decide +kernel

theorem facts9e : factsOk R0 (σAt w9.S0 e715 60) Fc474 Fh0 (accSpec R0) = true := by decide +kernel

theorem t474_180 : lkAll (σAt w9.S0 h0 60) [(60, .bin .add .W64 (.var 60) (.lit 1)),
    (61, .bin .add .W64 (.lit 8) (.var 61)), (63, .bin .add .W64 (.lit 192) (.var 63))] &&
    keeps (σAt w9.S0 h0 60) (lbG ++ totG ++ runG ++ itG ++ blkG) = true := by decide +kernel

theorem t474_715 : keeps (σAt w9.S0 e715 60) (lbG ++ totG ++ runG ++ itG ++ blkG) = true := by decide +kernel

theorem new9 : Fh0.all (fun q => ((σAt w9.S0 h0 60).lookup q.1).isSome) = true := by decide +kernel

theorem new9e : Fh0.all (fun q => ((σAt w9.S0 e715 60).lookup q.1).isSome) = true := by decide +kernel

end

end ProverAsm.Bus.X64.Rms
