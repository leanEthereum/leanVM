module

public import NativeRustcVmX64.Bus.AccumulateSide.States
public meta import NativeRustcVmX64.Bus.AccumulateSide.States
public meta import NativeRustcVmX64.Code.Vm.AccumulateSide

/-!
# `accumulate_side`'s blocks, run by the symbolic executor (x86-64)

Every block (or part of one) from its literal state (`States.lean`): `run_b<k>` is the
executor's summary.
-/

namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.AccumulateSide

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 fS
sym_block run_b2a := exec b2a kAS
sym_block run_b2b := exec b2b kBS
sym_block run_b3 := exec b3 aS
sym_block run_b4 := exec b4 aS
sym_block run_b5 := exec b5 aS
sym_block run_b6 := exec b6 fS
sym_block run_b7 := exec b7 aS
sym_block run_b8 := exec b8 oS
sym_block run_b9 := exec b9 aS
sym_block run_b10 := exec b10 fS
sym_block run_b11 := exec b11 aS
sym_block run_b12 := exec b12 fS
sym_block run_b13 := exec b13 zS
sym_block run_b14 := exec b14 zS
sym_block run_b15 := exec b15 copyS
sym_block run_b16 := exec b16 slS
sym_block run_b17 := exec b17 aS
sym_block run_b18 := exec b18 pS
sym_block run_b19a := exec b19a bS
sym_block run_b19b := exec b19b aS
sym_block run_b20 := exec b20 fS
sym_block run_b21 := exec b21 bS
sym_block run_b22 := exec b22 tS
sym_block run_b23 := exec b23 fS
sym_block run_b24a := exec b24a hS
sym_block run_b24b := exec b24b aS
sym_block run_b25 := exec b25 fS
sym_block run_b26 := exec b26 aS
sym_block run_b27 := exec b27 fS
sym_block run_b28 := exec b28 aS
sym_block run_b29 := exec b29 fS
sym_block run_b30 := exec b30 fS
sym_block run_b31 := exec b31 outS
sym_block run_b32 := exec b32 outS
sym_block run_b33 := exec b33 fS

end NativeRustcVmX64.Bus.AccumulateSide
