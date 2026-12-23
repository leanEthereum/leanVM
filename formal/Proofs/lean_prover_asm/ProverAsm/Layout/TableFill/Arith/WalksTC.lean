module

public import ProverAsm.Layout.TableFill.Arith.Walks
public meta import ProverAsm.Layout.TableFill.Arith.Walks
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5

/-!
# `Arith::fill`: the walks from the windows' checks' end, `is_xor` `true`

From the windows' checks' end to `memcpy`'s call, from its return to `__tls_get_addr`'s, the return from the
dispatch's end.
-/

namespace ProverAsm.Layout.TableFill.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.TableFill5 (code)

set_option Elab.async false

@[expose] public section

sym_walk wJT := run code jt cuts (cJ true).i (cJ true).S
theorem wJT_ok : (match run code jt cuts (cJ true).i (cJ true).S with
    | some lv => lv.all (jLeafOk true)
    | none => false) = true := by
  rw [wJT]; decide +kernel
theorem wJT_cov : ((cJ true).dirty ++ frF ++ Deref.clim).all (covered Deref.σJ [] (cJ true) (cM true)) = true := by
  decide +kernel

sym_walk wMT := run code jt cuts (cM' true).i (cM' true).S
theorem wMT_1 : callOk2 Deref.σT [(.rax, 63)] [] (cM' true) (cT true) 11 wMT.S0 fr [] [] = true := by
  decide +kernel
theorem wMT_cov : ((cM' true).dirty ++ fr).all (covered Deref.σT [63] (cM' true) (cT true)) = true := by
  decide +kernel
theorem wMT_regs : wMT.S0.reg .rdi = some (.label ProverAsm.Runtime.inTaskTlsIndexLabel) ∧
    wMT.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

sym_walk wDT := run code jt cuts (cD true).i (cD true).S
theorem wDT_exit : exitOk (O true).fsz (cD true).toCut wDT.S0 (.var 16) [] = true := by
  decide +kernel

end

end ProverAsm.Layout.TableFill.Arith
