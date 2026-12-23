module

public import ProverX64V3Clmul.Pool.FillEq.Contract
public meta import ProverX64V3Clmul.Pool.FillEq.Contract

/-!
# The trampoline's vector moves, run by the symbolic executor (x86-64)

- `c1`: `b1`'s `vmovdqa .LCPI759_0(%rip), %ymm0`, from a state with the constant's 32 bytes at
  region `0`, its base 32-aligned by a bound (`alignFact`): YMM0's four lanes the constant's
  qwords;
- `row`: `b20`'s vector part, from a state with the 24 bytes at `RDI + 8 R14` at region `0`
  (`rowAddrS`, an alias) and YMM0 its atoms: `high[row]`'s limbs in YMM1 to YMM3, in lanes `0` and
  `2`, their pairwise `xor`s in YMM4 to YMM6, YMM0 kept;
- `vz`: `b24`'s `vzeroupper`.
-/

namespace ProverX64V3Clmul.Pool.FillEq

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure02
open ProverX64V3Clmul.Pool.GPowers (noneS keepsAll)
open ProverAsm.Runtime (fillConst)

@[expose] public section

/-- At `b1`'s `vmovdqa`: region 0 the constant, at the label `.LCPI759_0`, 32-aligned. -/
def constS : SState := { init [32] [] [(fillConst, 0)] [alignFact 0 32] with roRegions := [0] }

/-- The address of `high[row]`, `RDI + 8 R14`. -/
def rowAddrS : Sym := mkAdd64 (.reg .rdi) (mkBin .mul .W64 (.reg .r14) (.lit 8))

/-- At `b20`'s vector part: region 0 the 24 bytes of `high[row]`, YMM0 its atoms. -/
def rowVS : SState :=
  (initRo [0] [24] [] [] [] [(rowAddrS, 0, 0)]).setVReg .mm0 (mkLanes 8 (Sym.vreg .mm0))

/-- A limb in lanes `0` and `2`. -/
def limbS (x : Sym) : List Sym := [x, .lit 0, x, .lit 0]

/-- The row's limbs and their pairwise `xor`s. -/
def h0S : Sym := .load 0 0 8
def h1S : Sym := .load 0 8 8
def h2S : Sym := .load 0 16 8

end

set_option Elab.async false

sym_part c1 := exec (slice b1 2 1) constS
sym_part row := exec (slice b20 2 9) rowVS
sym_part vz := exec (slice b24 4 1) noneS

public section

theorem c1_out : c1.exit = .fall ∧
    c1.out.vreg .mm0 = some [.load 0 0 8, .load 0 8 8, .load 0 16 8, .load 0 24 8] ∧
    keepsAll c1.out allRegs = true ∧ c1.out.mem = [] := by decide +kernel

theorem row_out : row.exit = .fall ∧ row.out.vreg .mm0 = some (mkLanes 8 (Sym.vreg .mm0)) ∧
    row.out.vreg .mm1 = some (limbS h0S) ∧ row.out.vreg .mm2 = some (limbS h1S) ∧
    row.out.vreg .mm3 = some (limbS h2S) ∧
    row.out.vreg .mm4 = some (limbS (.bin .xor .W64 h1S h0S)) ∧
    row.out.vreg .mm5 = some (limbS (.bin .xor .W64 h2S h0S)) ∧
    row.out.vreg .mm6 = some (limbS (.bin .xor .W64 h2S h1S)) ∧
    keepsAll row.out allRegs = true ∧ row.out.mem = [] := by decide +kernel

theorem vz_out : vz.exit = .fall ∧ keepsAll vz.out allRegs = true ∧ vz.out.mem = [] := by
  decide +kernel

end

end ProverX64V3Clmul.Pool.FillEq
