module

public import ProverAsm.Layout.TableFill.Deref.Walks
public meta import ProverAsm.Layout.TableFill.Deref.Walks

public import ProverAsm.Layout.TableFill.Chunks
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill2
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TableFill2

/-!
# `DerefTable::fill`: the walks from the windows' checks' end

From the windows' checks' end to `memcpy`'s call (`wJ`, its edge's words checked 64 at a time: `Chunks`), from its return to `__tls_get_addr`'s (`wM`, under the
copy's words `cM'_words`), the return from the dispatch's end (`wD`).
-/

namespace ProverAsm.Layout.TableFill.Deref

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.TableFill2 (code)

set_option Elab.async false

@[expose] public section

sym_walk wJ := run code jt cuts cJ.i cJ.S

/-- **A leaf of the walk from `cJ`**: the padding row's `panic_bounds_check`, the padding row shorter than its
columns (`padShort`, no run gets there); or `memcpy`'s call from `wJ.S15` (`wJ_call`, `wJ_regs`). -/
def jLeafOk (lf : Leaf) : Bool :=
  (lf.stop == .at 666 && padShort 15 lf.conds) ||
    (lf.stop == .call "memcpy" 355 && lf.S == wJ.S15)

theorem wJ_ok : (match run code jt cuts cJ.i cJ.S with
    | some lv => lv.all jLeafOk
    | none => false) = true := by
  rw [wJ]; decide +kernel

/-- `memcpy`'s call: RDI the copy, RSI the block, RDX its bytes, RSP the frame's base. -/
theorem wJ_regs : wJ.S15.reg .rdi = some (.ptr 0 448) ∧ wJ.S15.reg .rsi = some (.ptr 0 4288) ∧
    wJ.S15.reg .rdx = some (.lit 3840) ∧ wJ.S15.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-! `memcpy`'s edge to `cM`, its words 64 at a time. -/

theorem wJ_rest : callRest σJ [] [] cJ cM 11 wJ.S15 frF = true := by
  decide +kernel
theorem wJ_w0 : (chunk 64 0 cM.words).all (cwordOk2 σJ [] [] cJ.toCut cM.toCut wJ.S15 clim [] 11) = true := by
  decide +kernel
theorem wJ_w1 : (chunk 64 1 cM.words).all (cwordOk2 σJ [] [] cJ.toCut cM.toCut wJ.S15 clim [] 11) = true := by
  decide +kernel
theorem wJ_w2 : (chunk 64 2 cM.words).all (cwordOk2 σJ [] [] cJ.toCut cM.toCut wJ.S15 clim [] 11) = true := by
  decide +kernel
theorem wJ_w3 : (chunk 64 3 cM.words).all (cwordOk2 σJ [] [] cJ.toCut cM.toCut wJ.S15 clim [] 11) = true := by
  decide +kernel
theorem wJ_w4 : (chunk 64 4 cM.words).all (cwordOk2 σJ [] [] cJ.toCut cM.toCut wJ.S15 clim [] 11) = true := by
  decide +kernel
theorem wJ_w5 : (chunk 64 5 cM.words).all (cwordOk2 σJ [] [] cJ.toCut cM.toCut wJ.S15 clim [] 11) = true := by
  decide +kernel
theorem wJ_w6 : (chunk 64 6 cM.words).all (cwordOk2 σJ [] [] cJ.toCut cM.toCut wJ.S15 clim [] 11) = true := by
  decide +kernel
theorem wJ_w7 : (chunk 64 7 cM.words).all (cwordOk2 σJ [] [] cJ.toCut cM.toCut wJ.S15 clim [] 11) = true := by
  decide +kernel
theorem wJ_w8 : (chunk 64 8 cM.words).all (cwordOk2 σJ [] [] cJ.toCut cM.toCut wJ.S15 clim [] 11) = true := by
  decide +kernel

theorem wJ_call : callOk2 σJ [] [] cJ cM 11 wJ.S15 frF clim [] = true :=
  callOk2_of_chunks 64 9 (by decide +kernel) wJ_rest fun i hi => by
    interval_cases i
    exacts [wJ_w0, wJ_w1, wJ_w2, wJ_w3, wJ_w4, wJ_w5, wJ_w6, wJ_w7, wJ_w8]
theorem wJ_cov : (cJ.dirty ++ frF ++ clim).all (covered σJ [] cJ cM) = true := by
  decide +kernel

theorem cM'_words : cM.words.filter offBlock ++ copyW 4288 448 3840 cM.words = cM'.words := by
  decide +kernel

sym_walk wM := run code jt cuts cM'.i cM'.S

/-! `__tls_get_addr`'s edge to `cT`, its words 64 at a time. -/

theorem wM_rest : callRest σT [(.rax, 63)] [] cM' cT 11 wM.S0 fr = true := by
  decide +kernel
theorem wM_w0 : (chunk 64 0 cT.words).all (cwordOk2 σT [(.rax, 63)] [] cM'.toCut cT.toCut wM.S0 [] [] 11) = true := by
  decide +kernel
theorem wM_w1 : (chunk 64 1 cT.words).all (cwordOk2 σT [(.rax, 63)] [] cM'.toCut cT.toCut wM.S0 [] [] 11) = true := by
  decide +kernel
theorem wM_w2 : (chunk 64 2 cT.words).all (cwordOk2 σT [(.rax, 63)] [] cM'.toCut cT.toCut wM.S0 [] [] 11) = true := by
  decide +kernel
theorem wM_w3 : (chunk 64 3 cT.words).all (cwordOk2 σT [(.rax, 63)] [] cM'.toCut cT.toCut wM.S0 [] [] 11) = true := by
  decide +kernel
theorem wM_w4 : (chunk 64 4 cT.words).all (cwordOk2 σT [(.rax, 63)] [] cM'.toCut cT.toCut wM.S0 [] [] 11) = true := by
  decide +kernel
theorem wM_w5 : (chunk 64 5 cT.words).all (cwordOk2 σT [(.rax, 63)] [] cM'.toCut cT.toCut wM.S0 [] [] 11) = true := by
  decide +kernel
theorem wM_w6 : (chunk 64 6 cT.words).all (cwordOk2 σT [(.rax, 63)] [] cM'.toCut cT.toCut wM.S0 [] [] 11) = true := by
  decide +kernel
theorem wM_w7 : (chunk 64 7 cT.words).all (cwordOk2 σT [(.rax, 63)] [] cM'.toCut cT.toCut wM.S0 [] [] 11) = true := by
  decide +kernel
theorem wM_w8 : (chunk 64 8 cT.words).all (cwordOk2 σT [(.rax, 63)] [] cM'.toCut cT.toCut wM.S0 [] [] 11) = true := by
  decide +kernel

theorem wM_1 : callOk2 σT [(.rax, 63)] [] cM' cT 11 wM.S0 fr [] [] = true :=
  callOk2_of_chunks 64 9 (by decide +kernel) wM_rest fun i hi => by
    interval_cases i
    exacts [wM_w0, wM_w1, wM_w2, wM_w3, wM_w4, wM_w5, wM_w6, wM_w7, wM_w8]
theorem wM_cov : (cM'.dirty ++ fr).all (covered σT [63] cM' cT) = true := by
  decide +kernel
theorem wM_regs : wM.S0.reg .rdi = some (.label ProverAsm.Runtime.inTaskTlsIndexLabel) ∧
    wM.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

sym_walk wD := run code jt cuts cD.i cD.S
theorem wD_exit : exitOk O.fsz cD.toCut wD.S0 (.var 16) [] = true := by
  decide +kernel


end

end ProverAsm.Layout.TableFill.Deref
