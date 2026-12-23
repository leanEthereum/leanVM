module

public import ProverAsm.Bus.X64.Rms.End.Defs
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Rms.End.Defs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.RoundMessageScalarClosure1

/-! # `round_message_scalar`'s window: the block's end, walk 3, from `c875` to the next block (`k142`), the next run (`r103`) or the
final store (`f923`) -/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.RoundMessageScalarClosure1 (code)

set_option Elab.async false

sym_walk we3 := run code jt [k142.i, r103.i, f923.i] c875.i c875.S

public section

theorem edgeE3k : edgeOk2 (σE we3.S0 k142 5 37) c875 k142 5 we3.S0 dirtyB = true := by heavy_decide

theorem factsE3k : factsOk RXN (σE we3.S0 k142 5 37) Fc875 Fk142e (fun _ _ _ => []) = true := by
  heavy_decide

theorem edgeE3f : edgeOk2 (σE we3.S1 f923 4 37) c875 f923 4 we3.S1 dirtyB = true := by heavy_decide

theorem factsE3f : factsOk RXN (σE we3.S1 f923 4 37) Fc875 Ftot (fun _ _ _ => []) = true := by
  heavy_decide

theorem edgeE3r : edgeOk2 (σE we3.S1 r103 5 37) c875 r103 5 we3.S1 dirtyB = true := by heavy_decide

theorem factsE3r : factsOk RXN (σE we3.S1 r103 5 37) Fc875 Ftot (fun _ _ _ => []) = true := by
  heavy_decide

theorem t875_142 : lkAll (σE we3.S0 k142 5 37) [(60, .var 33), (42, .var 42), (62, .var 62)] &&
    keeps (σE we3.S0 k142 5 37) (lbG ++ totG ++ itG ++ [39]) = true := by heavy_decide

theorem t875_103 : lkAll (σE we3.S1 r103 5 37) [(103, .var 38), (100, advS (.var 43) (.var 48) (.var 37)),
    (102, .var 42), (101, .un (.bytes 0 4) .W64 (.var 49))] && keeps (σE we3.S1 r103 5 37) lbG = true := by
  heavy_decide

end

end ProverAsm.Bus.X64.Rms
