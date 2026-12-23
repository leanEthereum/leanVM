module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueXorCuts
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueZeroWalks
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueXorCuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.EdgeFast
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `AtInstance::value`'s dispatch: the accumulators XORed, the walks (x86-64)

- `w1529`: `T = 0` (to `1590`, infeasible), else to the first accumulator (`1551`);
- `w1551`: the tag not `1` (`S0`) or `1` (`S1`, the XOR), each to the end (`1590`) or the next
  accumulator (`1551`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessProve

set_option Elab.async false

public section

@[expose] def xorCuts : List Nat := [1551, 1590]

sym_walk w1529 := run code jt (xorCuts ++ stopSites) c1529.i c1529.S
sym_walk w1551 := run code jt (xorCuts ++ stopSites) c1551.i c1551.S

end

public section

/-- Into the loop: RAX `0`, RDX `128 T`, the XOR `0`, the first slot at the buffer. -/
@[expose] def σ1551a : List (Nat × Sym) :=
  [(141, .lit 0), (142, regOf w1529.S1 .rdx), (143, .lit 0), (144, .lit 0), (145, .lit 0),
    (146, .lit 0), (147, .lit 0), (148, .lit 0), (149, .var 131)]

/-- The next slot, from the leaf `S`. -/
@[expose] def σNext (S : SState) : List (Nat × Sym) :=
  [(141, regOf S .rax), (143, regOf S .rbx), (144, regOf S .r15),
    (145, vlaneOf S .mm4 0), (146, vlaneOf S .mm4 1), (147, vlaneOf S .mm4 2),
    (148, vlaneOf S .mm4 3), (149, .bin .add .W64 (.lit 128) (.var 149))]

/-- The end, from the leaf `S`: the XOR. -/
@[expose] def σEnd (S : SState) : List (Nat × Sym) :=
  [(114, .var 131), (115, .var 127), (116, regOf S .rbx), (117, regOf S .r15),
    (118, vlaneOf S .mm4 0), (119, vlaneOf S .mm4 1), (120, vlaneOf S .mm4 2),
    (121, vlaneOf S .mm4 3)]

theorem e1551a : edgeOkF 18 σ1551a c1529 c1551 10 w1529.S1 lim0 = true := by decide +kernel
theorem e1551a_cov : (c1529.dirty ++ lim0).all (covered σ1551a [] c1529 c1551) = true := by
  decide +kernel
/-- The slot's range: no write there, the leaves' ranges for the dropped region. -/
@[expose] def lim1551 : List (Nat × Nat × Nat) := [(10, 0, 56)]

theorem e1551b : edgeOkF 18 (σNext w1551.S0) c1551 c1551 10 w1551.S0 lim1551 = true := by
  decide +kernel
theorem e1551b_cov : (c1309.dirty ++ lim0).all (covered (σNext w1551.S0) [] c1551 c1551) = true := by
  decide +kernel
theorem e1551c : edgeOkF 18 (σNext w1551.S1) c1551 c1551 10 w1551.S1 lim1551 = true := by
  decide +kernel
theorem e1551c_cov : (c1309.dirty ++ lim0).all (covered (σNext w1551.S1) [] c1551 c1551) = true := by
  decide +kernel
theorem e1590b : edgeOkF 18 (σEnd w1551.S0) c1551 c1590 8 w1551.S0 lim1551 = true := by
  decide +kernel
theorem e1590b_cov : (c1309.dirty ++ lim0).all (covered (σEnd w1551.S0) [] c1551 c1590) = true := by
  decide +kernel
theorem e1590c : edgeOkF 18 (σEnd w1551.S1) c1551 c1590 8 w1551.S1 lim1551 = true := by
  decide +kernel
theorem e1590c_cov : (c1309.dirty ++ lim0).all (covered (σEnd w1551.S1) [] c1551 c1590) = true := by
  decide +kernel

/-- The leaves write nothing; the registers the edges read. -/
theorem w1529_ok : w1529.S1.mem = [] ∧ w1529.S0.mem = [] ∧
    regOf w1529.S1 .rdx = .bin .add .W64 (.bin .shl .W64 (.var 128) (.lit 7))
      (.bin .shl .W64 (.var 129) (.lit 7)) := by
  decide +kernel

theorem w1551_ok : w1551.S0.mem = [] ∧ w1551.S1.mem = [] ∧
    regOf w1551.S0 .rax = .bin .sub .W64 (.var 141) (.lit 18446744073709551488) ∧
    regOf w1551.S1 .rax = .bin .sub .W64 (.var 141) (.lit 18446744073709551488) ∧
    regOf w1551.S0 .rbx = .var 143 ∧ regOf w1551.S0 .r15 = .var 144 ∧
    vlaneOf w1551.S0 .mm4 0 = .var 145 ∧ vlaneOf w1551.S0 .mm4 1 = .var 146 ∧
    vlaneOf w1551.S0 .mm4 2 = .var 147 ∧ vlaneOf w1551.S0 .mm4 3 = .var 148 ∧
    regOf w1551.S1 .rbx = .bin .xor .W64 (.var 143) (.load 10 8 8) ∧
    regOf w1551.S1 .r15 = .bin .xor .W64 (.var 144) (.load 10 16 8) ∧
    vlaneOf w1551.S1 .mm4 0 = .bin .xor .W64 (.var 145) (.load 10 24 8) ∧
    vlaneOf w1551.S1 .mm4 1 = .bin .xor .W64 (.var 146) (.load 10 32 8) ∧
    vlaneOf w1551.S1 .mm4 2 = .bin .xor .W64 (.var 147) (.load 10 40 8) ∧
    vlaneOf w1551.S1 .mm4 3 = .bin .xor .W64 (.var 148) (.load 10 48 8) := by
  decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.Prove
