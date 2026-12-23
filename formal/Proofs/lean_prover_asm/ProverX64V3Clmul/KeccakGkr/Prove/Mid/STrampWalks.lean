module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.STrampCuts
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.STrampCuts
public meta import Elf.X64.Sym.WalkCmd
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

end ProverX64V3Clmul.KeccakGkr.Prove.STramp
