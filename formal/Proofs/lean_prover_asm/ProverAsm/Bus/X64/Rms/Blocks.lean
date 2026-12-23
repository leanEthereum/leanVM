module

public import ProverAsm.Bus.X64.Rms.Ctl
public import ProverAsm.Bus.X64.Rms.EndRed
public import ProverAsm.Bus.X64.Rms.Body.Defs
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Rms.Ctl
public meta import ProverAsm.Bus.X64.Rms.EndRed
public meta import ProverAsm.Bus.X64.Rms.Body.Defs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.RoundMessageScalarClosure1

/-!
# `round_message_scalar`'s window: the blocks' loop's walks

From the blocks' head (`w142`): to the pair loop's head (`h0`) or, the block empty, to its end
(`e715`). From the pair loop's head (`w180`): to the pair's body (`b0`) or a bounds check's panic.
From the block's end (`w715`): to `hi`'s panic or the block's sums reduced (`x802`), each of
`redAt`'s lanes a reduction of its accumulator's words (`red715`). Each leaf at a
cut, its edge checked.
-/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.RoundMessageScalarClosure1 (code)

set_option Elab.async false

sym_walk w142 := run code jt [h0.i, e715.i] k142.i k142.S
sym_walk w180 := run code jt [b0.i, p937.i, p942.i, p948.i] h0.i h0.S
sym_walk w715 := run code jt [x802.i, p953.i] e715.i e715.S

public section

theorem e142_715 : edgeOk2 (σE w142.S0 e715 5 33) k142 e715 5 w142.S0 dirtyB = true := by decide +kernel

theorem e142_180 : edgeOk2 (σE w142.S1 h0 5 33) k142 h0 5 w142.S1 dirtyB = true := by decide +kernel

theorem e180_942 : edgeOk2 (σE w180.S0 p942 4 37) h0 p942 4 w180.S0 dirtyB = true := by decide +kernel

theorem e180_948 : edgeOk2 (σE w180.S1 p948 4 37) h0 p948 4 w180.S1 dirtyB = true := by decide +kernel

theorem e180_937a : edgeOk2 (σE w180.S2 p937 4 37) h0 p937 4 w180.S2 dirtyB = true := by decide +kernel

theorem e180_937b : edgeOk2 (σE w180.S3 p937 4 37) h0 p937 4 w180.S3 dirtyB = true := by decide +kernel

theorem e180_937c : edgeOk2 (σE w180.S4 p937 4 37) h0 p937 4 w180.S4 dirtyB = true := by decide +kernel

theorem e180_937d : edgeOk2 (σE w180.S5 p937 4 37) h0 p937 4 w180.S5 dirtyB = true := by decide +kernel

theorem e180_201 : edgeOk2 (σE w180.S5 b0 5 37) h0 b0 5 w180.S5 dirtyB = true := by decide +kernel

theorem e715_953 : edgeOk2 (σE w715.S0 p953 4 37) e715 p953 4 w715.S0 dirtyB = true := by decide +kernel

theorem e715_802 : edgeOk2 (σE w715.S1 x802 5 37) e715 x802 5 w715.S1 dirtyB = true := by decide +kernel


theorem red715 : redOk (σE w715.S1 x802 5 37) Fh0 = true := by decide +kernel

/-! ## The edges' values -/

/-- The accumulators' ghosts. -/
@[expose] def accG : List Nat := [70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 90, 91, 92, 93, 94, 95, 96, 97]

theorem t142_180 : lkAll (σE w142.S1 h0 5 33) ([(60, .var 60), (61, .bin .mul .W64 (.var 60) (.lit 8)),
    (62, .var 62), (63, .bin .add .W64 (.var 39) (.bin .shl .W64 (.bin .add .W64 (.var 60) (.bin .mul .W64 (.var 60) (.lit 2))) (.lit 6))),
    (33, bendS), (44, nextS), (45, blkS)]) &&
    keeps (σE w142.S1 h0 5 33) (lbG ++ totG ++ runG ++ itG ++ [39]) = true := by decide +kernel

theorem t142_acc : lkAll (σE w142.S1 h0 5 33) (accG.map fun j => (j, .lit 0)) = true := by decide +kernel

theorem t180_201 : lkAll (σE w180.S5 b0 5 37) [(20, .bin .sub .W64 (.var 63) (.lit 184)), (21, loAt)] &&
    keeps (σE w180.S5 b0 5 37) (lbG ++ totG ++ runG ++ itG ++ blkG ++ [60, 61, 63] ++ accG) = true := by
  decide +kernel

theorem t715_802 : lkAll (σE w715.S1 x802 5 37) [(105, hiAt)] &&
    keeps (σE w715.S1 x802 5 37) (lbG ++ totG ++ runG ++ itG ++ blkG) = true := by decide +kernel

end

end ProverAsm.Bus.X64.Rms
