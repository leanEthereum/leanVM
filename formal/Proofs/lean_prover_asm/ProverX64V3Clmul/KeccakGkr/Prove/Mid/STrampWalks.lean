module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.STrampCuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.STrampCuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.Cfg.Call2
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenStepSumsClosure04

/-!
# `step_sums`' sums trampoline: its walks (x86-64)

The walks of `STrampCuts`, one per cut.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove.STramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.OpenStepSumsClosure04

set_option Elab.async false

sym_walk wE := run code (jumpTable code) cuts entry.i entry.S
sym_walk w15 := run code (jumpTable code) cuts c15.i c15.S
sym_walk w21 := run code (jumpTable code) cuts c21.i c21.S
sym_walk w34 := run code (jumpTable code) cuts c34.i c34.S
sym_walk w35 := run code (jumpTable code) cuts c35.i c35.S
sym_walk w40 := run code (jumpTable code) cuts c40.i c40.S
sym_walk w41 := run code (jumpTable code) cuts c41.i c41.S
sym_walk w69 := run code (jumpTable code) cuts c69.i c69.S
sym_walk w98 := run code (jumpTable code) cuts c98.i c98.S
sym_walk w115 := run code (jumpTable code) cuts c115.i c115.S
sym_walk w127 := run code (jumpTable code) cuts c127.i c127.S
sym_walk w133 := run code (jumpTable code) cuts c133.i c133.S
sym_walk w135 := run code (jumpTable code) cuts c135.i c135.S
sym_walk w142 := run code (jumpTable code) cuts c142.i c142.S
sym_walk w144 := run code (jumpTable code) cuts c144.i c144.S
sym_walk w153 := run code (jumpTable code) cuts c153.i c153.S
sym_walk w155 := run code (jumpTable code) cuts c155.i c155.S
sym_walk w164 := run code (jumpTable code) cuts c164.i c164.S
sym_walk w170 := run code (jumpTable code) cuts c170.i c170.S
sym_walk w192 := run code (jumpTable code) cuts c192.i c192.S
sym_walk w261 := run code (jumpTable code) cuts c261.i c261.S


/-! ## The leaves' checks -/

@[expose] public section

/-- The callees' writes: `out`'s `1536` bytes. -/
def climOut : List (Nat × Nat × Nat) := [(0, 144, 1680)]

end

public section

theorem ok_wE_end : edgeOkF 18 [] entry c192 11 wE.S0 limE = true ∧
    (entry.dirty ++ limE).all (covered [] [] entry c192) = true := by decide +kernel

theorem ok_wE : edgeOkF 18 σE entry c21 11 wE.S1 limE = true ∧
    (entry.dirty ++ limE).all (covered σE [] entry c21) = true := by decide +kernel

theorem ok_w15_end : edgeOkF 18 [] c15 c192 11 w15.S0 limF = true ∧
    (c15.dirty ++ limF).all (covered [] [] c15 c192) = true := by decide +kernel

theorem ok_w15 : edgeOkF 18 σNextT c15 c21 11 w15.S0 limF = true ∧
    (c15.dirty ++ limF).all (covered σNextT [] c15 c21) = true := by decide +kernel

theorem ok_w21_panic : edgeOkF 18 [] c21 c261 11 w21.S0 limF = true ∧
    (c21.dirty ++ limF).all (covered [] [] c21 c261) = true := by decide +kernel

theorem ok_w21_32 : edgeOkF 18 [] c21 c40 11 w21.S1 limF = true ∧
    (c21.dirty ++ limF).all (covered [] [] c21 c40) = true := by decide +kernel

theorem ok_w21_64 : edgeOkF 18 [] c21 c34 11 w21.S2 limF = true ∧
    (c21.dirty ++ limF).all (covered [] [] c21 c34) = true := by decide +kernel

theorem ok_w35 : edgeOkF 18 [] c35 c41 11 w35.S0 limF = true ∧
    (c35.dirty ++ limF).all (covered [] [] c35 c41) = true := by decide +kernel

theorem ok_w41_empty : callOk2 σEmpty [] [] c41 c69 11 w41.S0 limF climOut [] = true ∧
    (c41.dirty ++ limF ++ climOut).all (covered σEmpty [] c41 c69) = true ∧
    w41.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel

theorem ok_w41 : callOk2 σChunk [] [] c41 c69 11 w41.S1 limF climOut [] = true ∧
    (c41.dirty ++ limF ++ climOut).all (covered σChunk [] c41 c69) = true ∧
    w41.S1.reg .rsp = some (.ptr 0 0) := by decide +kernel

theorem ok_w69_none : edgeOkF 18 [] c69 c15 11 w69.S0 limF = true ∧
    (c69.dirty ++ limF).all (covered [] [] c69 c15) = true := by decide +kernel

theorem ok_w69_noblock : edgeOkF 18 [] c69 c15 11 w69.S1 limF = true ∧
    (c69.dirty ++ limF).all (covered [] [] c69 c15) = true := by decide +kernel

theorem ok_w69 : edgeOkF 18 σGroups c69 c98 11 w69.S2 limF = true ∧
    (c69.dirty ++ limF).all (covered σGroups [] c69 c98) = true := by decide +kernel

theorem ok_w98 : edgeOkF 18 σGroup c98 c115 11 w98.S1 limF = true ∧
    (c98.dirty ++ limF).all (covered σGroup [] c98 c115) = true := by decide +kernel

theorem ok_w115_8 : edgeOkF 18 σCall c115 c144 11 w115.S0 limF = true ∧
    (c115.dirty ++ limF).all (covered σCall [] c115 c144) = true := by decide +kernel

theorem ok_w115_16 : edgeOkF 18 σCall c115 c135 11 w115.S1 limF = true ∧
    (c115.dirty ++ limF).all (covered σCall [] c115 c135) = true := by decide +kernel

theorem ok_w115_64 : edgeOkF 18 σCall c115 c155 11 w115.S2 limF = true ∧
    (c115.dirty ++ limF).all (covered σCall [] c115 c155) = true := by decide +kernel

theorem ok_w115_32 : edgeOkF 18 σCall c115 c127 11 w115.S2 limF = true ∧
    (c115.dirty ++ limF).all (covered σCall [] c115 c127) = true := by decide +kernel

theorem ok_w127 : callOk2 [] [] [] c127 c133 11 w127.S0 limF climOut [] = true ∧
    (c127.dirty ++ limF ++ climOut).all (covered [] [] c127 c133) = true ∧
    w127.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel

theorem ok_w135 : callOk2 [] [] [] c135 c142 11 w135.S0 limF climOut [] = true ∧
    (c135.dirty ++ limF ++ climOut).all (covered [] [] c135 c142) = true ∧
    w135.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel

theorem ok_w144 : callOk2 [] [] [] c144 c153 11 w144.S0 limF climOut [] = true ∧
    (c144.dirty ++ limF ++ climOut).all (covered [] [] c144 c153) = true ∧
    w144.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel

theorem ok_w155 : callOk2 [] [] [] c155 c164 11 w155.S0 limF climOut [] = true ∧
    (c155.dirty ++ limF ++ climOut).all (covered [] [] c155 c164) = true ∧
    w155.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel

theorem ok_w133 : edgeOkF 18 [] c133 c164 11 w133.S0 limF = true ∧
    (c133.dirty ++ limF).all (covered [] [] c133 c164) = true := by decide +kernel

theorem ok_w142 : edgeOkF 18 [] c142 c164 11 w142.S0 limF = true ∧
    (c142.dirty ++ limF).all (covered [] [] c142 c164) = true := by decide +kernel

theorem ok_w153 : edgeOkF 18 [] c153 c164 11 w153.S0 limF = true ∧
    (c153.dirty ++ limF).all (covered [] [] c153 c164) = true := by decide +kernel

theorem ok_w164 : edgeOkF 18 σXor c164 c170 11 w164.S0 limF = true ∧
    (c164.dirty ++ limF).all (covered σXor [] c164 c170) = true := by decide +kernel

theorem ok_w170_block : edgeOkF 18 [] c170 c115 11 w170.S0 limX = true ∧
    (c170.dirty ++ limF).all (covered [] [] c170 c115) = true := by decide +kernel

theorem ok_w170_group : edgeOkF 18 σNextG c170 c98 11 w170.S1 limX = true ∧
    (c170.dirty ++ limF).all (covered σNextG [] c170 c98) = true := by decide +kernel

theorem ok_w170_task : edgeOkF 18 [] c170 c15 11 w170.S1 limX = true ∧
    (c170.dirty ++ limF).all (covered [] [] c170 c15) = true := by decide +kernel

theorem ok_w192 : exitOk fsz c192.toCut w192.S0 (.var 16) [] = true := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.Prove.STramp
