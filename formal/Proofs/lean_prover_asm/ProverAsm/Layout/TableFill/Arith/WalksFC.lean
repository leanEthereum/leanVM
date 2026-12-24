module

public import ProverAsm.Layout.TableFill.Arith.Walks
public meta import ProverAsm.Layout.TableFill.Arith.Walks
public import ProverAsm.Layout.TableFill.Chunks
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5

/-!
# `Arith::fill`: the walks from the windows' checks' end, `is_xor` `false`

From the windows' checks' end to `memcpy`'s call, from its return to `__tls_get_addr`'s (each call's edge's words
checked 64 at a time: `Chunks`), the return from the dispatch's end.
-/

namespace ProverAsm.Layout.TableFill.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.TableFill5 (code)

set_option Elab.async false

@[expose] public section

sym_walk wJF := run code jt cuts (cJ false).i (cJ false).S
theorem wJF_ok : (match run code jt cuts (cJ false).i (cJ false).S with
    | some lv => lv.all (jLeafOk wJF.S15)
    | none => false) = true := by
  rw [wJF]; decide +kernel

/-- `memcpy`'s call: RDI the copy, RSI the block, RDX its bytes, RSP the frame's base. -/
theorem wJF_regs : wJF.S15.reg .rdi = some (.ptr 0 448) ∧ wJF.S15.reg .rsi = some (.ptr 0 4288) ∧
    wJF.S15.reg .rdx = some (.lit 3840) ∧ wJF.S15.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-! `memcpy`'s edge to `cM false`, its words 64 at a time. -/

theorem wJF_rest : callRest Deref.σJ [] [] (cJ false) (cM false) 11 wJF.S15 frF = true := by
  decide +kernel
theorem wJF_w0 : (chunk 64 0 (cM false).words).all
    (cwordOk2 Deref.σJ [] [] (cJ false).toCut (cM false).toCut wJF.S15 Deref.clim [] 11) = true := by
  decide +kernel
theorem wJF_w1 : (chunk 64 1 (cM false).words).all
    (cwordOk2 Deref.σJ [] [] (cJ false).toCut (cM false).toCut wJF.S15 Deref.clim [] 11) = true := by
  decide +kernel
theorem wJF_w2 : (chunk 64 2 (cM false).words).all
    (cwordOk2 Deref.σJ [] [] (cJ false).toCut (cM false).toCut wJF.S15 Deref.clim [] 11) = true := by
  decide +kernel
theorem wJF_w3 : (chunk 64 3 (cM false).words).all
    (cwordOk2 Deref.σJ [] [] (cJ false).toCut (cM false).toCut wJF.S15 Deref.clim [] 11) = true := by
  decide +kernel
theorem wJF_w4 : (chunk 64 4 (cM false).words).all
    (cwordOk2 Deref.σJ [] [] (cJ false).toCut (cM false).toCut wJF.S15 Deref.clim [] 11) = true := by
  decide +kernel
theorem wJF_w5 : (chunk 64 5 (cM false).words).all
    (cwordOk2 Deref.σJ [] [] (cJ false).toCut (cM false).toCut wJF.S15 Deref.clim [] 11) = true := by
  decide +kernel
theorem wJF_w6 : (chunk 64 6 (cM false).words).all
    (cwordOk2 Deref.σJ [] [] (cJ false).toCut (cM false).toCut wJF.S15 Deref.clim [] 11) = true := by
  decide +kernel
theorem wJF_w7 : (chunk 64 7 (cM false).words).all
    (cwordOk2 Deref.σJ [] [] (cJ false).toCut (cM false).toCut wJF.S15 Deref.clim [] 11) = true := by
  decide +kernel
theorem wJF_w8 : (chunk 64 8 (cM false).words).all
    (cwordOk2 Deref.σJ [] [] (cJ false).toCut (cM false).toCut wJF.S15 Deref.clim [] 11) = true := by
  decide +kernel

theorem wJF_call : callOk2 Deref.σJ [] [] (cJ false) (cM false) 11 wJF.S15 frF Deref.clim [] = true :=
  callOk2_of_chunks 64 9 (by decide +kernel) wJF_rest fun i hi => by
    interval_cases i
    exacts [wJF_w0, wJF_w1, wJF_w2, wJF_w3, wJF_w4, wJF_w5, wJF_w6, wJF_w7, wJF_w8]
theorem wJF_cov : ((cJ false).dirty ++ frF ++ Deref.clim).all (covered Deref.σJ [] (cJ false) (cM false)) = true := by
  decide +kernel

sym_walk wMF := run code jt cuts (cM' false).i (cM' false).S

/-! `__tls_get_addr`'s edge to `cT false`, its words 64 at a time. -/

theorem wMF_rest : callRest Deref.σT [(.rax, 63)] [] (cM' false) (cT false) 11 wMF.S0 fr = true := by
  decide +kernel
theorem wMF_w0 : (chunk 64 0 (cT false).words).all
    (cwordOk2 Deref.σT [(.rax, 63)] [] (cM' false).toCut (cT false).toCut wMF.S0 [] [] 11) = true := by
  decide +kernel
theorem wMF_w1 : (chunk 64 1 (cT false).words).all
    (cwordOk2 Deref.σT [(.rax, 63)] [] (cM' false).toCut (cT false).toCut wMF.S0 [] [] 11) = true := by
  decide +kernel
theorem wMF_w2 : (chunk 64 2 (cT false).words).all
    (cwordOk2 Deref.σT [(.rax, 63)] [] (cM' false).toCut (cT false).toCut wMF.S0 [] [] 11) = true := by
  decide +kernel
theorem wMF_w3 : (chunk 64 3 (cT false).words).all
    (cwordOk2 Deref.σT [(.rax, 63)] [] (cM' false).toCut (cT false).toCut wMF.S0 [] [] 11) = true := by
  decide +kernel
theorem wMF_w4 : (chunk 64 4 (cT false).words).all
    (cwordOk2 Deref.σT [(.rax, 63)] [] (cM' false).toCut (cT false).toCut wMF.S0 [] [] 11) = true := by
  decide +kernel
theorem wMF_w5 : (chunk 64 5 (cT false).words).all
    (cwordOk2 Deref.σT [(.rax, 63)] [] (cM' false).toCut (cT false).toCut wMF.S0 [] [] 11) = true := by
  decide +kernel
theorem wMF_w6 : (chunk 64 6 (cT false).words).all
    (cwordOk2 Deref.σT [(.rax, 63)] [] (cM' false).toCut (cT false).toCut wMF.S0 [] [] 11) = true := by
  decide +kernel
theorem wMF_w7 : (chunk 64 7 (cT false).words).all
    (cwordOk2 Deref.σT [(.rax, 63)] [] (cM' false).toCut (cT false).toCut wMF.S0 [] [] 11) = true := by
  decide +kernel
theorem wMF_w8 : (chunk 64 8 (cT false).words).all
    (cwordOk2 Deref.σT [(.rax, 63)] [] (cM' false).toCut (cT false).toCut wMF.S0 [] [] 11) = true := by
  decide +kernel

theorem wMF_1 : callOk2 Deref.σT [(.rax, 63)] [] (cM' false) (cT false) 11 wMF.S0 fr [] [] = true :=
  callOk2_of_chunks 64 9 (by decide +kernel) wMF_rest fun i hi => by
    interval_cases i
    exacts [wMF_w0, wMF_w1, wMF_w2, wMF_w3, wMF_w4, wMF_w5, wMF_w6, wMF_w7, wMF_w8]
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
