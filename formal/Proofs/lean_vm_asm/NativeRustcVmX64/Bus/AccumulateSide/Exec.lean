module

public import NativeRustcVmX64.Bus.AccumulateSide.States
public meta import NativeRustcVmX64.Bus.AccumulateSide.States
public meta import Bridge.NativeRustcVmX64.Code.Vm.AccumulateSide

/-!
# `accumulate_side`'s blocks, run by the symbolic executor (x86-64)

Every block (or part of one) from its literal state (`States.lean`): `run_b<k>` is the
executor's summary.
-/

namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.AccumulateSide

set_option Elab.async false

sym_part prologue := exec b0 entryS
sym_part initKnown := exec b1 betaS
sym_part selKnown := exec b2 knownS
sym_part mulKnown := exec b3 fS
sym_part stepKnown := exec b4 aS
sym_part testFramework := exec b5 fS
sym_part initFramework := exec b6 fS
sym_part selFramework := exec b7 onesS
sym_part stepFramework := exec b8 aS
sym_part jumpFramework := exec b9 fS
sym_part emptyFramework := exec b10 fS
sym_block run_b11 := exec b11 slS
sym_block run_b12 := exec b12 aS
sym_block run_b13 := exec b13 placeS
sym_block run_b14 := exec b14 tupleS
sym_block run_b15 := exec b15 fS
sym_block run_b16 := exec b16 blockS
sym_block run_b17 := exec b17 tableS
sym_block run_b18 := exec b18 fS
sym_block run_b19 := exec b19 padS
sym_block run_b20 := exec b20 fS
sym_block run_b21 := exec b21 fS
sym_block run_b22 := exec b22 fS
sym_block run_b23 := exec b23 aS
sym_block run_b24 := exec b24 fS
sym_block run_b25 := exec b25 fS
sym_block run_b26a := exec b26a treeS
sym_block run_b26b := exec b26b outS
sym_block run_b27 := exec b27 outS
sym_block run_b28 := exec b28 fS

end NativeRustcVmX64.Bus.AccumulateSide
