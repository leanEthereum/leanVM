module

public import ProverAsm.Bus.X64.Balance.Tuples
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Tuples
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# `leaf::prove_balance`: the three `layout` calls (75, 79, 83)

`let layouts = [layout(push), layout(pull), layout(count)]`: each call writes its `Layout`'s 32 bytes at
`1296 + 32 l (%rsp)` (the offsets' capacity, buffer, length, `μ`: `layW l`, ghosts `42 + 4 l` to `45 + 4 l`). The cut
after call `l` is `cL l` (76, 80, 84); the walks `w75`, `wL 0`, `wL 1` run from `c75`, `cL 0`, `cL 1` to the next call.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus ProverX64V3Clmul.Bus.LeafProveBalance

set_option Elab.async false

@[expose] public section

/-- The layouts' words after call `l`. -/
def laysW : Nat → List Write
  | 0 => layW 0
  | 1 => layW 0 ++ layW 1
  | _ => layW 0 ++ layW 1 ++ layW 2

/-- **After `layout` `l`** (76, 80, 84): RBX and R12 the push blocks' count and address (ghosts 3, 4), R15 and RBP
the pull blocks' address and count (2, 8); the layouts so far in the frame. -/
def cL (l : Nat) : Cut2 where
  i := 76 + 4 * l
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 3), (.r12, .var 4), (.r15, .var 2), (.rbp, .var 8)]
  words := baseW ++ entryW ++ [blkW] ++ laysW l
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 80 + 4 * l

sym_walk w75 := run code jumpTargets cutsA c75.i c75.S
sym_walk wL0 := run code jumpTargets cutsA (cL 0).i (cL 0).S
sym_walk wL1 := run code jumpTargets cutsA (cL 1).i (cL 1).S

/-- Call `l`'s result words: the `Layout`'s four words at `1304 + 32 l` of the frame, ghosts `42 + 4 l` on. -/
def resL (l : Nat) : List (Nat × Nat × Nat) :=
  (List.range 4).map fun j => (0, 1304 + 32 * l + 8 * j, 42 + 4 * l + j)

/-- Call `l`'s bytes: the `Layout`'s 32. -/
def climL (l : Nat) : List (Nat × Nat × Nat) := [(0, 1304 + 32 * l, 1336 + 32 * l)]

/-- The edges' checks. -/
theorem e75 : callOk2 [] [] (resL 0) c75 (cL 0) 7 w75.S0 limE (climL 0) [] = true ∧
    (c75.dirty ++ limE ++ climL 0).all (covered [] (exOf [] (resL 0)) c75 (cL 0)) = true ∧
    writesWithin w75.S0 limE = true := by decide +kernel
theorem eL0 : callOk2 [] [] (resL 1) (cL 0) (cL 1) 7 wL0.S0 limE (climL 1) [] = true ∧
    ((cL 0).dirty ++ limE ++ climL 1).all (covered [] (exOf [] (resL 1)) (cL 0) (cL 1)) = true ∧
    writesWithin wL0.S0 limE = true := by decide +kernel
theorem eL1 : callOk2 [] [] (resL 2) (cL 1) (cL 2) 7 wL1.S0 limE (climL 2) [] = true ∧
    ((cL 1).dirty ++ limE ++ climL 2).all (covered [] (exOf [] (resL 2)) (cL 1) (cL 2)) = true ∧
    writesWithin wL1.S0 limE = true := by decide +kernel

/-- The calls' arguments: RDI the `Layout`'s place, RSI and RDX the side's blocks and count, RSP the frame's base. -/
theorem w_args : w75.S0.reg .rdi = some (.ptr 0 1304) ∧ w75.S0.reg .rsi = some (.var 4) ∧
    w75.S0.reg .rdx = some (.var 3) ∧ w75.S0.reg .rsp = some (.ptr 0 0) ∧
    wL0.S0.reg .rdi = some (.ptr 0 1336) ∧ wL0.S0.reg .rsi = some (.var 2) ∧
    wL0.S0.reg .rdx = some (.var 8) ∧ wL0.S0.reg .rsp = some (.ptr 0 0) ∧
    wL1.S0.reg .rdi = some (.ptr 0 1368) ∧ wL1.S0.reg .rsi = some (.var 9) ∧
    wL1.S0.reg .rdx = some (.var 23) ∧ wL1.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel

end

end ProverAsm.Bus.X64.Balance
