module

public import ProverAsm.Bus.X64.LayoutTables.Hint.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Hint.Eval
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Hint.Cuts

/-!
# `keccak_columns`' `size_hint`: the walks

`wI`: the inner function, whose only reached leaf is the fourth (both pointers not null). `wO` and `wC`: the outer one
before and after its call. The decided facts of their leaves.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Hint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

sym_walk wI := run ProverX64V3Clmul.Verifier.KeccakColumnsClosure2SizeHint2.code
  (jumpTable ProverX64V3Clmul.Verifier.KeccakColumnsClosure2SizeHint2.code) [] entryI.i entryI.S

sym_walk wO := run ProverX64V3Clmul.Verifier.KeccakColumnsClosure2SizeHint.code
  (jumpTable ProverX64V3Clmul.Verifier.KeccakColumnsClosure2SizeHint.code) cutsO entryO.i entryO.S

sym_walk wC := run ProverX64V3Clmul.Verifier.KeccakColumnsClosure2SizeHint.code
  (jumpTable ProverX64V3Clmul.Verifier.KeccakColumnsClosure2SizeHint.code) cutsO c1.i c1.S

/-- The inner function's return. -/
theorem i_exit : exitOk 16 entryI.toCut wI.S3 (.var 16) [(0, 0, 16), (1, 0, 24)] = true := by decide +kernel

/-- The inner function's result: `25 + 18 + 36`. -/
theorem i_stored : ([(0, 79), (8, 1), (16, 79)] : List (Nat × Nat)).all
    (fun q => stored wI.S3 (some 288) [] 1 q.1 q.2) = true := by decide +kernel

/-- The inner function's result in the outer frame, ghosts 18 to 20. -/
def resI : List (Nat × Nat × Nat) := [(0, 8, 18), (0, 16, 19), (0, 24, 20)]

/-- The outer function's call. -/
theorem o_call : callOk2 [] [] resI entryO c1 3 wO.S0 [(0, 0, 48)] [(0, 8, 32)] [] = true := by decide +kernel

/-- What the call dirties. -/
theorem o_cov : ((entryO.dirty ++ [(0, 0, 48)] ++ [(0, 8, 32)]).all (covered [] (exOf [] resI) entryO c1)) = true := by
  decide +kernel

/-- The call's arguments. -/
theorem o_regs : wO.S0.reg .rsp = some (.ptr 0 0) ∧ wO.S0.reg .rdi = some (.ptr 0 8) ∧
    wO.S0.reg .rsi = some (.ptr 2 48) := by decide +kernel

/-- The outer function's return. -/
theorem c_exit : exitOk 48 c1.toCut wC.S0 (.var 16) [(1, 0, 24)] = true := by decide +kernel

/-- The outer function's result: `79 + 27 + 30`. -/
theorem c_stored : ([(0, 136), (8, 1), (16, 136)] : List (Nat × Nat)).all
    (fun q => stored wC.S0 none [(18, 79), (19, 1), (20, 79)] 1 q.1 q.2) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Hint
