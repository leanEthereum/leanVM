module

public import ProverAsm.Layout.TableFill.Arith.Walks
public meta import ProverAsm.Layout.TableFill.Arith.Walks
public import ProverAsm.Layout.TableFill.Chunks
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5

/-!
# `Arith::fill`: the walks from the windows' checks' end, `is_xor` `true`

From the windows' checks' end to `memcpy`'s call, from its return to `__tls_get_addr`'s (each call's edge's words
checked 64 at a time: `Chunks`), the return from the dispatch's end.
-/

namespace ProverAsm.Layout.TableFill.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.TableFill5 (code)

set_option Elab.async false

@[expose] public section

sym_walk wJT := run code jt cuts (cJ true).i (cJ true).S
theorem wJT_ok : (match run code jt cuts (cJ true).i (cJ true).S with
    | some lv => lv.all (jLeafOk wJT.S15)
    | none => false) = true := by
  rw [wJT]; decide +kernel

/-- `memcpy`'s call: RDI the copy, RSI the block, RDX its bytes, RSP the frame's base. -/
theorem wJT_regs : wJT.S15.reg .rdi = some (.ptr 0 448) ∧ wJT.S15.reg .rsi = some (.ptr 0 4288) ∧
    wJT.S15.reg .rdx = some (.lit 3840) ∧ wJT.S15.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-! `memcpy`'s edge to `cM true`, its words 64 at a time. -/

theorem wJT_rest : callRest Deref.σJ [] [] (cJ true) (cM true) 11 wJT.S15 frF = true := by
  decide +kernel
theorem wJT_w0 : (chunk 64 0 (cM true).words).all
    (cwordOk2 Deref.σJ [] [] (cJ true).toCut (cM true).toCut wJT.S15 Deref.clim [] 11) = true := by
  decide +kernel
theorem wJT_w1 : (chunk 64 1 (cM true).words).all
    (cwordOk2 Deref.σJ [] [] (cJ true).toCut (cM true).toCut wJT.S15 Deref.clim [] 11) = true := by
  decide +kernel
theorem wJT_w2 : (chunk 64 2 (cM true).words).all
    (cwordOk2 Deref.σJ [] [] (cJ true).toCut (cM true).toCut wJT.S15 Deref.clim [] 11) = true := by
  decide +kernel
theorem wJT_w3 : (chunk 64 3 (cM true).words).all
    (cwordOk2 Deref.σJ [] [] (cJ true).toCut (cM true).toCut wJT.S15 Deref.clim [] 11) = true := by
  decide +kernel
theorem wJT_w4 : (chunk 64 4 (cM true).words).all
    (cwordOk2 Deref.σJ [] [] (cJ true).toCut (cM true).toCut wJT.S15 Deref.clim [] 11) = true := by
  decide +kernel
theorem wJT_w5 : (chunk 64 5 (cM true).words).all
    (cwordOk2 Deref.σJ [] [] (cJ true).toCut (cM true).toCut wJT.S15 Deref.clim [] 11) = true := by
  decide +kernel
theorem wJT_w6 : (chunk 64 6 (cM true).words).all
    (cwordOk2 Deref.σJ [] [] (cJ true).toCut (cM true).toCut wJT.S15 Deref.clim [] 11) = true := by
  decide +kernel
theorem wJT_w7 : (chunk 64 7 (cM true).words).all
    (cwordOk2 Deref.σJ [] [] (cJ true).toCut (cM true).toCut wJT.S15 Deref.clim [] 11) = true := by
  decide +kernel
theorem wJT_w8 : (chunk 64 8 (cM true).words).all
    (cwordOk2 Deref.σJ [] [] (cJ true).toCut (cM true).toCut wJT.S15 Deref.clim [] 11) = true := by
  decide +kernel

theorem wJT_call : callOk2 Deref.σJ [] [] (cJ true) (cM true) 11 wJT.S15 frF Deref.clim [] = true :=
  callOk2_of_chunks 64 9 (by decide +kernel) wJT_rest fun i hi => by
    interval_cases i
    exacts [wJT_w0, wJT_w1, wJT_w2, wJT_w3, wJT_w4, wJT_w5, wJT_w6, wJT_w7, wJT_w8]
theorem wJT_cov : ((cJ true).dirty ++ frF ++ Deref.clim).all (covered Deref.σJ [] (cJ true) (cM true)) = true := by
  decide +kernel

sym_walk wMT := run code jt cuts (cM' true).i (cM' true).S

/-! `__tls_get_addr`'s edge to `cT true`, its words 64 at a time. -/

theorem wMT_rest : callRest Deref.σT [(.rax, 63)] [] (cM' true) (cT true) 11 wMT.S0 fr = true := by
  decide +kernel
theorem wMT_w0 : (chunk 64 0 (cT true).words).all
    (cwordOk2 Deref.σT [(.rax, 63)] [] (cM' true).toCut (cT true).toCut wMT.S0 [] [] 11) = true := by
  decide +kernel
theorem wMT_w1 : (chunk 64 1 (cT true).words).all
    (cwordOk2 Deref.σT [(.rax, 63)] [] (cM' true).toCut (cT true).toCut wMT.S0 [] [] 11) = true := by
  decide +kernel
theorem wMT_w2 : (chunk 64 2 (cT true).words).all
    (cwordOk2 Deref.σT [(.rax, 63)] [] (cM' true).toCut (cT true).toCut wMT.S0 [] [] 11) = true := by
  decide +kernel
theorem wMT_w3 : (chunk 64 3 (cT true).words).all
    (cwordOk2 Deref.σT [(.rax, 63)] [] (cM' true).toCut (cT true).toCut wMT.S0 [] [] 11) = true := by
  decide +kernel
theorem wMT_w4 : (chunk 64 4 (cT true).words).all
    (cwordOk2 Deref.σT [(.rax, 63)] [] (cM' true).toCut (cT true).toCut wMT.S0 [] [] 11) = true := by
  decide +kernel
theorem wMT_w5 : (chunk 64 5 (cT true).words).all
    (cwordOk2 Deref.σT [(.rax, 63)] [] (cM' true).toCut (cT true).toCut wMT.S0 [] [] 11) = true := by
  decide +kernel
theorem wMT_w6 : (chunk 64 6 (cT true).words).all
    (cwordOk2 Deref.σT [(.rax, 63)] [] (cM' true).toCut (cT true).toCut wMT.S0 [] [] 11) = true := by
  decide +kernel
theorem wMT_w7 : (chunk 64 7 (cT true).words).all
    (cwordOk2 Deref.σT [(.rax, 63)] [] (cM' true).toCut (cT true).toCut wMT.S0 [] [] 11) = true := by
  decide +kernel
theorem wMT_w8 : (chunk 64 8 (cT true).words).all
    (cwordOk2 Deref.σT [(.rax, 63)] [] (cM' true).toCut (cT true).toCut wMT.S0 [] [] 11) = true := by
  decide +kernel

theorem wMT_1 : callOk2 Deref.σT [(.rax, 63)] [] (cM' true) (cT true) 11 wMT.S0 fr [] [] = true :=
  callOk2_of_chunks 64 9 (by decide +kernel) wMT_rest fun i hi => by
    interval_cases i
    exacts [wMT_w0, wMT_w1, wMT_w2, wMT_w3, wMT_w4, wMT_w5, wMT_w6, wMT_w7, wMT_w8]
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
