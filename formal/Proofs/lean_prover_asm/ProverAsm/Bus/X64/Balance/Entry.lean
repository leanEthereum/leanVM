module

public import ProverAsm.Bus.X64.Balance.Start
public import Elf.X64.Sym.Div
public import Elf.X64.Sym.Cfg.Div
public meta import Elf.X64.Sym.Div
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# `leaf::prove_balance`: the entry's walks

The walk from the start (`w0`) to the tuples' count's divisions, 64-bit (23) or 32-bit (33), each continued from the
state `step_div` leaves (`wD23`, `wD33`, the quotient and the remainder the ghosts 31 and 32) to `malloc`'s call.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus ProverX64V3Clmul.Bus.LeafProveBalance

set_option Elab.async false

@[expose] public section

/-- The words the entry's walk leaves: the push blocks' length (`56(%rsp)`, ghost 3) and address (`208`, ghost 4),
`2^59 - 1` (`64`), the count blocks' address (`16`, ghost 9), the result's (`1288`), each `+ 8` in the frame. -/
def entryW : List Write :=
  [⟨0, 64, 8, .var 3⟩, ⟨0, 216, 8, .var 4⟩, ⟨0, 72, 8, .lit 576460752303423487⟩, ⟨0, 24, 8, .var 9⟩,
    ⟨0, 1296, 8, .ptr 1 0⟩]

/-- **After `malloc`** of the bytecode's tuples (46): RAX the block (ghost 33); RBX the tuple's length (the
bytecode's length, ghost 27, over 16), R12 the remainder (35), R13 the block's bytes (36), R14 the bytecode's
length, R15 and RBP the pull blocks' address and length (ghosts 2, 8). `layout` returns to 76. -/
def c46 : Cut2 where
  i := 46
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 33), (.rbx, .bin .shr .W64 (.var 27) (.lit 4)), (.r12, .var 35),
    (.r13, .var 36), (.r14, .var 27), (.r15, .var 2), (.rbp, .var 8)]
  words := baseW ++ entryW
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 76

sym_walk w0 := run code jumpTargets cuts c0.i c0.S
sym_walk wD23 := run code jumpTargets cuts 24 (afterDiv 31 32 w0.S2)
sym_walk wD33 := run code jumpTargets cuts 34 (afterDiv 31 32 w0.S1)

/-- The divisions: the bytecode's length (ghost 27, its low half for `divl`) by its sixteenth, RDX zero. -/
theorem w0_div64 : w0.S2.reg .rax = some (.var 27) ∧ w0.S2.reg .rdx = some (.lit 0) ∧
    w0.S2.reg .rbx = some (.bin .shr .W64 (.var 27) (.lit 4)) := by decide +kernel
theorem w0_div32 : w0.S1.reg .rax = some (.un .trunc .W32 (.var 27)) ∧ w0.S1.reg .rdx = some (.lit 0) ∧
    w0.S1.reg .rbx = some (.bin .shr .W64 (.var 27) (.lit 4)) := by decide +kernel

theorem code23 : LeafProveBalance.code[23]? = some (divDir .W64 .rbx) := by decide +kernel
theorem code33 : LeafProveBalance.code[33]? = some (divDir .W32 .rbx) := by decide +kernel

/-- The start mentions neither the quotient's ghost nor the remainder's. -/
theorem c0_free31 : stFree (some 31) c0.S = true := by decide +kernel
theorem c0_free32 : stFree (some 32) c0.S = true := by decide +kernel

/-- The panic leaves of the walks: RSP 8 into the frame. -/
theorem w_panic_rsp : w0.S0.reg .rsp = some (.ptr 0 8) ∧ wD23.S1.reg .rsp = some (.ptr 0 8) ∧
    wD33.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

/-- `malloc`'s argument: the block's bytes, 16 tuples' words. -/
theorem wD_malloc_rdi : wD23.S0.reg .rdi = some (.bin .shl .W64 (.var 31) (.lit 4)) ∧
    wD33.S1.reg .rdi = some (.bin .shl .W64 (.var 31) (.lit 4)) ∧ wD23.S0.reg .rsp = some (.ptr 0 0) ∧
    wD33.S1.reg .rsp = some (.ptr 0 0) := by decide +kernel

/-- The ghosts at `c46` after the 64-bit division: the remainder, the block's bytes. -/
def σ23 : List (Nat × Sym) := [(35, .var 32), (36, .bin .shl .W64 (.var 31) (.lit 4))]

/-- After the 32-bit division: the remainder's low half. -/
def σ33 : List (Nat × Sym) := [(35, .un .trunc .W32 (.var 32)), (36, .bin .shl .W64 (.var 31) (.lit 4))]

/-- The entry's writes: the frame below the return address. -/
def limE : List (Nat × Nat × Nat) := [(0, 0, fsz)]

theorem e23_ok : callOk2 σ23 [(.rax, 33)] [] c0 c46 7 wD23.S0 limE [] [] = true ∧
    (c0.dirty ++ limE).all (covered σ23 (exOf [(.rax, 33)] []) c0 c46) = true ∧
    writesWithin wD23.S0 limE = true := by decide +kernel
theorem e33_ok : callOk2 σ33 [(.rax, 33)] [] c0 c46 7 wD33.S1 limE [] [] = true ∧
    (c0.dirty ++ limE).all (covered σ33 (exOf [(.rax, 33)] []) c0 c46) = true ∧
    writesWithin wD33.S1 limE = true := by decide +kernel




end

end ProverAsm.Bus.X64.Balance
