module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.VTrampCuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.VTrampCuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenAtInstanceClosure1

/-!
# `AtInstance::value`'s trampoline: its walks (x86-64)

The walks of `VTrampCuts`, with each leaf's checks against the cut it reaches. The walks' leaf
states are definitions of this module, so the checks on them are here.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove.VTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.OpenAtInstanceClosure1

set_option Elab.async false

sym_walk wE := run code (jumpTable code) cuts entry.i entry.S
sym_walk w12 := run code (jumpTable code) cuts c12.i c12.S
sym_walk w14 := run code (jumpTable code) cuts c14.i c14.S
sym_walk w60 := run code (jumpTable code) cuts c60.i c60.S
sym_walk w76 := run code (jumpTable code) cuts c76.i c76.S
sym_walk w82 := run code (jumpTable code) cuts c82.i c82.S
sym_walk w125 := run code (jumpTable code) cuts c125.i c125.S
sym_walk w143 := run code (jumpTable code) cuts c143.i c143.S

@[expose] public section

def limF : List (Nat × Nat × Nat) := [(0, 0, 80)]
def limFS : List (Nat × Nat × Nat) := [(0, 0, 80), (9, 0, 56)]

end

/-! ## The leaves' checks -/

public section

theorem ok_wE : edgeOkF 18 [] entry c12 10 wE.S0 limF = true ∧
    (entry.dirty ++ limF).all (covered [] [] entry c12) = true := by decide +kernel

theorem ok_w12 : callOk2 [] [(.rax, 26)] [] c12 c14 10 w12.S0 [(0, 0, 8)] [] [] = true ∧
    (c12.dirty ++ [(0, 0, 8)] ++ []).all (covered [] (exOf [(.rax, 26)] []) c12 c14) = true ∧
    w12.S0.reg .rdi = some (.label tlsLabel) ∧ w12.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin w12.S0 [(0, 0, 8)] = true := by
  decide +kernel

theorem ok_w14_clear : edgeOkF 18 σClear c14 c60 10 w14.S2 limFS = true ∧
    (c14.dirty ++ limFS).all (covered σClear [] c14 c60) = true := by decide +kernel

theorem ok_w14_full : edgeOkF 18 σFull c14 c60 10 w14.S3 limFS = true ∧
    (c14.dirty ++ limFS).all (covered σFull [] c14 c60) = true := by decide +kernel

theorem ok_w60_skip : edgeOkF 18 σSkip c60 c60 10 w60.S0 limFS = true ∧
    (c60.dirty ++ limFS).all (covered σSkip [] c60 c60) = true := by decide +kernel

theorem ok_w60_end : edgeOkF 18 [] c60 c125 10 w60.S0 limFS = true ∧
    (c60.dirty ++ limFS).all (covered [] [] c60 c125) = true := by decide +kernel

theorem ok_w60_inner : edgeOkF 18 σInner c60 c76 10 w60.S1 limFS = true ∧
    (c60.dirty ++ limFS).all (covered σInner [] c60 c76) = true := by decide +kernel

theorem ok_w76_143 : edgeOkF 18 [] c76 c143 10 w76.S1 limFS = true ∧
    (c76.dirty ++ limFS).all (covered [] [] c76 c143) = true := by decide +kernel

theorem ok_w76 : edgeOkF 18 σElem c76 c82 10 w76.S2 limFS = true ∧
    (c76.dirty ++ limFS).all (covered σElem [] c76 c82) = true := by decide +kernel

theorem ok_w82_step : edgeOkF 18 σStep c82 c76 10 w82.S0 limFS = true ∧
    (c82.dirty ++ limFS).all (covered σStep [] c82 c76) = true := by decide +kernel

theorem ok_w82_next : edgeOkF 18 σNext c82 c60 10 w82.S1 limFS = true ∧
    (c82.dirty ++ limFS).all (covered σNext [] c82 c60) = true := by decide +kernel

theorem ok_w82_end : edgeOkF 18 σBody c82 c125 10 w82.S1 limFS = true ∧
    (c82.dirty ++ limFS).all (covered σBody [] c82 c125) = true := by decide +kernel

theorem ok_w125 : exitOk 80 c125.toCut w125.S0 (.var 16) [] = true := by decide +kernel

end


end ProverX64V3Clmul.KeccakGkr.Prove.VTramp
