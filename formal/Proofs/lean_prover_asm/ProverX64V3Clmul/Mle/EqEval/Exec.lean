module

public import ProverX64V3Clmul.Mle.EqEval.Contract
public import ProverX64V3Clmul.Pool.Basic
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Frame
public import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Mle.EqEval.Site
public meta import ProverX64V3Clmul.Pool.GPowers.Exec
public meta import Elf.X64.Frame
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearEqEval
public import ProverX64V3Clmul.Mle.EqEval.Site
public import ProverX64V3Clmul.Pool.GPowers.Exec
public meta import Bridge.ProverX64V3Clmul.Code.Field.MultilinearEqEval

/-!
# `eq_eval`'s walks (x86-64)

`MultilinearEqEval.code`, 81 directives: the entry (`b0`, `b1`: `n = min(|r|, |x|)`, RAX `24 n`,
RDX `0`, the accumulator `ONE` in XMM1 and R8, the table in XMM0), the loop (`b2`, from its head
at directive 12: the coordinate's factor `1 + r_i + x_i` into R9, R10, R11, the product (directives
20 to 68, `EqEval.Site`), RDX `+= 24`, back while `RDX ≠ RAX`), the store of the accumulator
(`b3`) and the empty case (`b4`: `ONE` stored).

The walks, each from a state of its own:
- `wEntry` from the entry, the constants regions 0 and 1 at their labels: to the head (`n ≠ 0`) or
  to directive 77 of the empty case (`n = 0`), XMM1 `ONE`'s dword there;
- `wLoad` from the head, `r_i` and `x_i` regions 0 and 1 (RSI + RDX and RCX + RDX): to the product;
- `wStep` from after the product (directive 69), the return address region 0 and the result
  region 1: to the head, or the stores and `ret`;
- `wEmpty` from directive 77: the stores of `ONE` and `ret`.

XMM0 and XMM1 start as their atoms (`seeded`), so that a walk that does not write them keeps them.
-/

namespace ProverX64V3Clmul.Mle.EqEval

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Field.MultilinearEqEval

@[expose] public section

/-- The result's three stores, newest first: `c2` at 16, `[c0, c1]` at 0 and 8. -/
def resultWrites (v0 v1 v2 : Sym) : List Write := [⟨1, 16, 8, v2⟩, ⟨1, 8, 8, v1⟩, ⟨1, 0, 8, v0⟩]

/-- XMM0 and XMM1 their atoms. -/
def seeded (S : SState) : SState :=
  (S.setVReg .mm0 (mkLanes 8 (Sym.vreg .mm0))).setVReg .mm1 (mkLanes 8 (Sym.vreg .mm1))

/-- At the entry: region 0 `ONE`'s dword, region 1 the table, 16-aligned. -/
def entryS : SState :=
  { init [4, 16] [] [(oneConst, 0), (spillConst, 1)] [alignFact 1 16] with roRegions := [0, 1] }

/-- `r_i`'s and `x_i`'s addresses. -/
def rAddrS : Sym := .bin .add .W64 (.reg .rsi) (.reg .rdx)
def xAddrS : Sym := .bin .add .W64 (.reg .rcx) (.reg .rdx)

/-- At the head: region 0 `r_i`, region 1 `x_i`. -/
def loadS : SState :=
  seeded { init [24, 24] [] [] [] [(rAddrS, 0, 0), (xAddrS, 1, 0)] with roRegions := [0, 1] }

/-- `n = min(|r|, |x|)` as `cmovb` leaves it. -/
def minS : Sym := .ite (.cmp .ult .W64 (.reg .r8) (.reg .rdx)) (.reg .r8) (.reg .rdx)

/-- RAX at the head: `24 n`, as `shl $3` and `lea (x, x, 2)` compute it. -/
def raxS : Sym := .bin .add .W64 (.bin .shl .W64 minS (.lit 3)) (.bin .mul .W64 (.bin .shl .W64 minS (.lit 3)) (.lit 2))

/-- The factor's limbs: `r_i`'s and `x_i`'s limbs' `xor`, `1` added to the low one. -/
def f0S : Sym := .bin .xor .W64 (.bin .xor .W64 (.load 0 0 8) (.load 1 0 8)) (.lit 1)
def f1S : Sym := .bin .xor .W64 (.load 1 8 8) (.load 0 8 8)
def f2S : Sym := .bin .xor .W64 (.load 1 16 8) (.load 0 16 8)

/-- The callee-saved registers. -/
def savedRegs : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- The registers the loop keeps from the entry. -/
def loopKept : List Reg64 := savedRegs ++ [.rsp, .rsi, .rcx, .rdi]

/-- The registers the loads keep. -/
def loadKept : List Reg64 := loopKept ++ [.rax, .rdx, .r8]

/-- After the product: region 0 the return address at RSP, region 1 the result at RDI. -/
def exitS : SState := seeded (init [8, 24] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)])

end

set_option Elab.async false

sym_walk wEntry := run code (jumpTable code) [12, 77] 0 entryS
sym_walk wLoad := run code (jumpTable code) [20] 12 loadS
sym_walk wStep := run code (jumpTable code) [12] 69 exitS
sym_walk wEmpty := run code (jumpTable code) [] 77 exitS

public section

open ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Pool.GPowers (keepsAll)

theorem mulProg_eq : slice code 20 49 = mulProg := by decide +kernel

theorem mulProg_length : mulProg.length = 49 := by decide +kernel

theorem code_len : code.length = 81 := by decide +kernel

theorem entry77 : wEntry.S0.vreg .mm1 = some [.load 0 0 4] ∧
    keepsAll wEntry.S0 (savedRegs ++ [.rsp, .rdi]) = true ∧ wEntry.S0.mem = [] := by
  decide +kernel

theorem entry12 : wEntry.S1.vreg .mm0 = some [.load 1 0 8, .load 1 8 8] ∧
    wEntry.S1.vreg .mm1 = some [.load 0 0 4] ∧ wEntry.S1.reg .rax = some raxS ∧
    wEntry.S1.reg .rdx = some (.lit 0) ∧ wEntry.S1.reg .r8 = some (.lit 0) ∧
    keepsAll wEntry.S1 loopKept = true ∧ wEntry.S1.mem = [] := by
  decide +kernel

theorem load20 : wLoad.S0.reg .r9 = some f0S ∧ wLoad.S0.reg .r10 = some f1S ∧
    wLoad.S0.reg .r11 = some f2S ∧ keepsAll wLoad.S0 loadKept = true ∧
    wLoad.S0.vreg .mm0 = some (mkLanes 8 (Sym.vreg .mm0)) ∧
    wLoad.S0.vreg .mm1 = some (mkLanes 8 (Sym.vreg .mm1)) ∧ wLoad.S0.mem = [] := by
  decide +kernel

theorem step12 : wStep.S0.reg .rdx = some (.bin .add .W64 (.lit 24) (.reg .rdx)) ∧
    keepsAll wStep.S0 (savedRegs ++ [.rsi, .rcx, .rax, .r8]) = true ∧
    wStep.S0.reg .rsp = some (.ptr 0 0) ∧ wStep.S0.reg .rdi = some (.ptr 1 0) ∧
    wStep.S0.vreg .mm0 = some (mkLanes 8 (Sym.vreg .mm0)) ∧
    wStep.S0.vreg .mm1 = some (mkLanes 8 (Sym.vreg .mm1)) ∧ wStep.S0.mem = [] := by
  decide +kernel

theorem stepRet : wStep.S1.mem = resultWrites (.vreg .mm1 0) (.vreg .mm1 1) (.reg .r8) ∧
    wStep.S1.reg .rsp = some (.ptr 0 8) ∧ keepsAll wStep.S1 savedRegs = true := by
  decide +kernel

theorem emptyRet : wEmpty.S0.mem = resultWrites (.vreg .mm1 0) (.vreg .mm1 1) (.lit 0) ∧
    wEmpty.S0.reg .rsp = some (.ptr 0 8) ∧ keepsAll wEmpty.S0 savedRegs = true := by
  decide +kernel

end

end ProverX64V3Clmul.Mle.EqEval
