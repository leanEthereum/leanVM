module

public import ProverAsm.Layout.TableFill.Arith.Walks
public meta import ProverAsm.Layout.TableFill.Arith.Walks
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5

/-!
# `Arith::fill`: the walks from the windows' checks' end, `is_xor` `false`

From the windows' checks' end to `memcpy`'s call, from its return to `__tls_get_addr`'s, the return from the
dispatch's end.
-/

namespace ProverAsm.Layout.TableFill.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.TableFill5 (code)

set_option Elab.async false

@[expose] public section

sym_walk wJF := run code jt cuts (cJ false).i (cJ false).S
theorem wJF_ok : (match run code jt cuts (cJ false).i (cJ false).S with
    | some lv => lv.all (jLeafOk false)
    | none => false) = true := by
  rw [wJF]; decide +kernel
theorem wJF_cov : ((cJ false).dirty ++ frF ++ Deref.clim).all (covered Deref.σJ [] (cJ false) (cM false)) = true := by
  decide +kernel

sym_walk wMF := run code jt cuts (cM' false).i (cM' false).S
theorem wMF_1 : callOk2 Deref.σT [(.rax, 63)] [] (cM' false) (cT false) 11 wMF.S0 fr [] [] = true := by
  decide +kernel
theorem wMF_cov : ((cM' false).dirty ++ fr).all (covered Deref.σT [63] (cM' false) (cT false)) = true := by
  decide +kernel
theorem wMF_regs : wMF.S0.reg .rdi = some (.label ProverAsm.Runtime.inTaskTlsIndexLabel) ∧
    wMF.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

sym_walk wDF := run code jt cuts (cD false).i (cD false).S
theorem wDF_exit : exitOk (O false).fsz (cD false).toCut wDF.S0 (.var 16) [] = true := by
  decide +kernel

end

end ProverAsm.Layout.TableFill.Arith
