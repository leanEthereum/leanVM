module

public import ProverAsm.Witness.X64.Lanes.Tpl
public meta import ProverAsm.Witness.X64.Lanes.Tpl
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RunClosure1Closure0
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RunClosure1Closure0
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

namespace ProverAsm.Witness.X64.Tramp

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0
open ProverAsm.Witness.X64.Lanes (Tpl)

@[expose] public section

def padGot : Label := "memcpy@GOTPCREL"

def p0T : Tpl where
  sizes := [1320, 16, 16, 24]
  ro := [1, 2, 3]
  regs := [(.rsp, .ptr 0 8), (.rsi, .ptr 1 (-40))]
  aliases := [(.load 1 8 8, 2, 0), (.load 1 0 8, 3, 0)]

def hT : Tpl where
  sizes := [1320, 8]
  ro := [1]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 30), (.r14, .var 31), (.rcx, .var 32)]
  aliases := [(.label padGot, 1, 0)]
  known := [⟨1, 0, 8, .label "memcpy"⟩]

def h2T : Tpl where
  sizes := [1320, 8]
  ro := [1]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 30), (.r14, .var 31), (.rcx, .var 32), (.rdi, .var 33)]
  aliases := [(.label padGot, 1, 0)]
  known := [⟨1, 0, 8, .label "memcpy"⟩]

def m1T : Tpl where
  sizes := [1320]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 70), (.r15, .var 72), (.r13, .var 42), (.r12, .var 43),
    (.rbx, .var 61)]

def lT : Tpl where
  sizes := [64, 64]
  ro := [1]
  regs := [(.r14, .var 70), (.rax, .var 71), (.r15, .var 72), (.rbx, .var 61)]
  bounds := [alignFact 0 32]
  aliases := [(.bin .add .W64 (.var 70) (.var 71), 0, 0),
    (.bin .add .W64 (.lit 32) (.bin .add .W64 (.var 70) (.var 71)), 0, 32),
    (.bin .add .W64 (.var 72) (.var 71), 1, 0)]

def xT : Tpl where
  sizes := [1320, 8]
  ro := [1]
  regs := [(.rsp, .ptr 0 8), (.r13, .var 42), (.r12, .var 43), (.rbx, .var 61)]
  aliases := [(.label padGot, 1, 0)]
  known := [⟨1, 0, 8, .label "memcpy"⟩]

def m2T : Tpl where
  sizes := [1320]
  regs := [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

public section

sym_walk wP0 := run code (jumpTable code) [785, 34] 749 p0T.S

sym_walk wH := run code (jumpTable code) [792] 785 hT.S

sym_walk wH2 := run code (jumpTable code) [] 792 h2T.S

sym_walk wM1 := run code (jumpTable code) [817] 815 m1T.S

sym_walk wL := run code (jumpTable code) [817, 828] 817 lT.S

sym_walk wX := run code (jumpTable code) [] 828 xT.S

sym_walk wM2 := run code (jumpTable code) [785, 34] 837 m2T.S

/-! ## The walks' leaves, checked here, where the kernel sees the states -/

/-- The loop's head, `.LBB213_87`, and its exit. -/
@[expose] public def padLoopAt : Nat := 817
@[expose] public def padLoopOut : Nat := 828

/-- `-64`, the mask of a 64-byte boundary. -/
@[expose] public def m64 : Nat := 18446744073709551552

/-- The destination `D s` as the code forms it, the source `P s`, the bytes `h` to `D s`'s next
64-byte boundary, the boundary. -/
@[expose] public def dE : Sym :=
  .bin .add .W64 (.load 0 72 8) (.bin .mul .W64 (.bin .mul .W64 (.var 30) (.load 0 40 8)) (.lit 8))
@[expose] public def pE : Sym := .bin .add .W64 (.load 0 32 8) (.bin .mul .W64 (.var 33) (.lit 8))
@[expose] public def hE : Sym := .bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.lit 63) dE) (.lit m64)) dE
@[expose] public def aE : Sym := .bin .and .W64 (.var 31) (.lit m64)

/-- `B ||| h`, the bytes the first `memcpy` and the loop copied. -/
@[expose] public def bhE : Sym := .bin .or .W64 (.var 61) (.var 42)

theorem wH2_leaf : wH2.S0.reg .rsp = some (.ptr 0 0) ∧ wH2.S0.reg .rbp = some (.reg .rbp) ∧
    wH2.S0.reg .rdi = some dE ∧ wH2.S0.reg .rsi = some pE ∧ wH2.S0.reg .rdx = some hE ∧
    wH2.S0.reg .r13 = some hE ∧ wH2.S0.reg .r12 = some (.bin .sub .W64 (.lit 4096) hE) ∧
    wH2.S0.reg .r14 = some aE ∧ wH2.S0.reg .r15 = some (.bin .add .W64 (.var 32) aE) ∧
    wH2.S0.reg .rbx = some (.bin .and .W32 (.un .trunc .W32 (.bin .sub .W64 (.lit 4096) hE)) (.lit m64)) ∧
    writesWithin wH2.S0 [(0, 0, 24), (0, 168, 240)] = true ∧
    (∀ i < 8, findWrite 0 (8 + i) wH2.S0.mem = some (pE, i)) ∧
    (∀ i < 8, findWrite 0 (16 + i) wH2.S0.mem = some (dE, i)) ∧
    (∀ i < 8, findWrite 0 (168 + i) wH2.S0.mem = some (.var 31, i)) ∧
    (∀ i < 8, findWrite 0 (200 + i) wH2.S0.mem = some (.bin .add .W64 (.var 30) (.lit 1), i)) ∧
    (∀ i < 8, findWrite 0 (232 + i) wH2.S0.mem = some (.var 32, i)) := by
  decide +kernel

theorem wM1_leaf : wM1.S0.mem = [] ∧ wM1.S0.reg .rsp = some (.ptr 0 8) ∧
    wM1.S0.reg .rbp = some (.reg .rbp) ∧ wM1.S0.reg .rax = some (.lit 0) ∧
    wM1.S0.reg .r14 = some (.var 70) ∧ wM1.S0.reg .r15 = some (.var 72) ∧
    wM1.S0.reg .rbx = some (.var 61) ∧ wM1.S0.reg .r13 = some (.var 42) ∧
    wM1.S0.reg .r12 = some (.var 43) := by
  decide +kernel

theorem wX_leaf : wX.S0.reg .rsp = some (.ptr 0 0) ∧ wX.S0.reg .rbp = some (.reg .rbp) ∧
    wX.S0.reg .rdi = some (.bin .add .W64 bhE (.load 0 16 8)) ∧
    wX.S0.reg .rsi = some (.bin .add .W64 bhE (.load 0 8 8)) ∧
    wX.S0.reg .rdx = some (.bin .and .W32 (.var 43) (.lit 63)) ∧
    writesWithin wX.S0 [(0, 0, 8)] = true := by
  decide +kernel

theorem wM2_leaf : wM2.S0.mem = [] ∧ wM2.S0.reg .rsp = some (.ptr 0 8) ∧
    wM2.S0.reg .rbp = some (.reg .rbp) ∧ wM2.S0.reg .rax = some (.load 0 200 8) ∧
    wM2.S0.reg .rcx = some (.bin .add .W64 (.load 0 56 8) (.load 0 232 8)) ∧
    wM2.S0.reg .r14 = some (.bin .add .W64 (.load 0 64 8) (.load 0 168 8)) := by
  decide +kernel

theorem wH_S2 : wH.S2.mem = [] ∧ wH.S2.reg .rsp = some (.ptr 0 8) ∧
    wH.S2.reg .rax = some (.var 30) ∧ wH.S2.reg .r14 = some (.var 31) ∧
    wH.S2.reg .rcx = some (.var 32) ∧ wH.S2.reg .rbp = some (.reg .rbp) ∧
    wH.S2.reg .rdi = some (.bin .shl .W64 (.var 30) (.lit 9)) := by
  decide +kernel

theorem wL_bytes : ∀ i < 64, findWrite 0 i wL.S0.mem = some (.load 1 (8 * (i / 8)) 8, i % 8) := by
  decide +kernel

theorem wL_regs : wL.S0.reg .rax = some (.bin .add .W64 (.lit 64) (.var 71)) ∧
    ∀ r ∈ allRegs, r ≠ .rax → r ≠ .rcx → wL.S0.reg r = lT.S.reg r := by
  decide +kernel

theorem wL_within : writesWithin wL.S0 [(0, 0, 64)] = true := by decide +kernel

theorem lT_some : ∀ r ∈ allRegs, (lT.S.reg r).isSome = true := by decide +kernel

theorem wP0_S1 : wP0.S1.reg .rsp = some (.ptr 0 8) ∧ wP0.S1.reg .rbp = some (.reg .rbp) ∧
    writesWithin wP0.S1 [(0, 24, 96)] = true := by
  decide +kernel

theorem wP0_S2 : wP0.S2.reg .rsp = some (.ptr 0 8) ∧ wP0.S2.reg .rbp = some (.reg .rbp) ∧
    wP0.S2.reg .rax = some (.lit 0) ∧
    wP0.S2.reg .rcx = some (.bin .add .W64 (.load 2 0 8) (.bin .sub .W64 (.load 0 104 8) (.load 3 0 8))) ∧
    wP0.S2.reg .r14 = some (.bin .add .W64 (.load 0 96 8) (.load 3 0 8)) ∧
    writesWithin wP0.S2 [(0, 24, 96)] = true ∧
    (∀ i < 8, findWrite 0 (24 + i) wP0.S2.mem = some (.load 2 8 8, i)) ∧
    (∀ i < 8, findWrite 0 (32 + i) wP0.S2.mem = some (.load 2 0 8, i)) ∧
    (∀ i < 8, findWrite 0 (40 + i) wP0.S2.mem = some (.load 3 8 8, i)) ∧
    (∀ i < 8, findWrite 0 (48 + i) wP0.S2.mem = some (.bin .shr .W64 (.load 2 8 8) (.lit 9), i)) ∧
    (∀ i < 8, findWrite 0 (56 + i) wP0.S2.mem =
      some (.bin .sub .W64 (.lit 4096) (.bin .mul .W64 (.load 3 8 8) (.lit 8)), i)) ∧
    (∀ i < 8, findWrite 0 (64 + i) wP0.S2.mem = some (.bin .mul .W64 (.load 3 8 8) (.lit 8), i)) ∧
    (∀ i < 8, findWrite 0 (72 + i) wP0.S2.mem =
      some (.bin .add .W64 (.load 3 0 8) (.bin .shl .W64 (.load 0 120 8) (.lit 12)), i)) ∧
    (∀ i < 8, findWrite 0 (88 + i) wP0.S2.mem = some (.load 3 16 8, i)) := by
  decide +kernel

end

end ProverAsm.Witness.X64.Tramp
