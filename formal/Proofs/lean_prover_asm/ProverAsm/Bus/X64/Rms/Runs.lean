module

public import ProverAsm.Bus.X64.Rms.Ctl
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Rms.Ctl
public meta import Bridge.ProverX64V3Clmul.Code.Bus.RoundMessageScalarClosure1

/-!
# `round_message_scalar`'s window: the runs' loop's walks

From the runs' head (`w103`) and the peeked run (`w116`): to the next run, to the blocks' loop
(`k142`), to the final store (`f923`). Each leaf at a cut, its edge checked.
-/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.RoundMessageScalarClosure1 (code)

set_option Elab.async false

sym_walk w103 := run code jt [r103.i, q116.i, k142.i, f923.i] r103.i r103.S
sym_walk w116 := run code jt [r103.i, k142.i, f923.i] q116.i q116.S

public section

theorem e103_923 : edgeOk2 (σE w103.S0 f923 4 37) r103 f923 4 w103.S0 dirtyB = true := by heavy_decide

theorem e103_103 : edgeOk2 (σE w103.S0 r103 5 37) r103 r103 5 w103.S0 dirtyB = true := by heavy_decide

theorem e103_142 : edgeOk2 (σE w103.S1 k142 5 37) r103 k142 5 w103.S1 dirtyB = true := by heavy_decide

theorem e103_116 : edgeOk2 (σE w103.S2 q116 5 37) r103 q116 5 w103.S2 dirtyB = true := by heavy_decide

theorem e116_923a : edgeOk2 (σE w116.S0 f923 4 37) q116 f923 4 w116.S0 dirtyB = true := by heavy_decide

theorem e116_103a : edgeOk2 (σE w116.S0 r103 5 37) q116 r103 5 w116.S0 dirtyB = true := by heavy_decide

theorem e116_923b : edgeOk2 (σE w116.S1 f923 4 37) q116 f923 4 w116.S1 dirtyB = true := by heavy_decide

theorem e116_103b : edgeOk2 (σE w116.S1 r103 5 37) q116 r103 5 w116.S1 dirtyB = true := by heavy_decide

theorem e116_142 : edgeOk2 (σE w116.S2 k142 5 37) q116 k142 5 w116.S2 dirtyB = true := by heavy_decide


end

end ProverAsm.Bus.X64.Rms
