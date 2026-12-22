module

public import ProverAsm.Bus.X64.Rms.Ctl
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Rms.Ctl
public meta import Bridge.ProverX64V3Clmul.Code.Bus.RoundMessageScalarClosure1

/-!
# `round_message_scalar`'s window: the setup's walks

From the entry to the runs' loop: the window's bounds (`wE`, `w11`), the runs' binary search
(`w18`, `w39`, `w47`), the `SplitEq`'s words (`w63`). Each leaf at a cut, its edge checked; the
window empty, the final store (`f923`).
-/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.RoundMessageScalarClosure1 (code)

set_option Elab.async false

sym_walk wE := run code jt [s11.i] entry.i entry.S
sym_walk w11 := run code jt [c18.i] s11.i s11.S
sym_walk w18 := run code jt [l39.i, e47.i, n63.i, f923.i] c18.i c18.S
sym_walk w39 := run code jt [l39.i, e47.i] l39.i l39.S
sym_walk w47 := run code jt [n63.i, f923.i] e47.i e47.S
sym_walk w63 := run code jt [r103.i] n63.i n63.S

public section

theorem eE_11 : edgeOk2 (σE wE.S0 s11 4 20) entry s11 4 wE.S0 dirtyB = true := by heavy_decide

theorem e11_18 : edgeOk2 (σE w11.S0 c18 4 20) s11 c18 4 w11.S0 dirtyB = true := by heavy_decide

theorem e18_923 : edgeOk2 (σE w18.S0 f923 4 20) c18 f923 4 w18.S0 dirtyB = true := by heavy_decide

theorem e18_63 : edgeOk2 (σE w18.S1 n63 4 20) c18 n63 4 w18.S1 dirtyB = true := by heavy_decide

theorem e18_39 : edgeOk2 (σE w18.S2 l39 4 20) c18 l39 4 w18.S2 dirtyB = true := by heavy_decide

theorem e18_47 : edgeOk2 (σE w18.S3 e47 4 20) c18 e47 4 w18.S3 dirtyB = true := by heavy_decide

theorem e39_39 : edgeOk2 (σE w39.S0 l39 4 20) l39 l39 4 w39.S0 dirtyB = true := by heavy_decide

theorem e39_47 : edgeOk2 (σE w39.S1 e47 4 20) l39 e47 4 w39.S1 dirtyB = true := by heavy_decide

theorem e47_923 : edgeOk2 (σE w47.S0 f923 4 20) e47 f923 4 w47.S0 dirtyB = true := by heavy_decide

theorem e47_63 : edgeOk2 (σE w47.S1 n63 4 20) e47 n63 4 w47.S1 dirtyB = true := by heavy_decide

theorem e63_103 : edgeOk2 (σE w63.S0 r103 4 20) n63 r103 4 w63.S0 dirtyB = true := by heavy_decide


end

end ProverAsm.Bus.X64.Rms
