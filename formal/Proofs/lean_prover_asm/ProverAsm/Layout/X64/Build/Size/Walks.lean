module

public import ProverAsm.Layout.X64.Build.Size.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.Size.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `Witness::committed_size` inlined into `cpu::prove_execution`: the walks

One walk from each cut of `Cuts.lean` to the next cuts, and what the proof reads of them.
-/

namespace ProverAsm.Layout.X64.Committed

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk wE := run code jt cuts cE.i cE.S
sym_walk wB := run code jt cuts cB.i cB.S
sym_walk w16 := run code jt cuts c16.i c16.S
sym_walk w461 := run code jt cuts c461.i c461.S
sym_walk w4 := run code jt cuts c4.i c4.S
sym_walk w464 := run code jt cuts c464.i c464.S
sym_walk w1 := run code jt cuts c1.i c1.S

/-- **What a leaf keeps**: RSP and the callee-saved registers. -/
def keepOk (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 0) &&
    [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all fun r => S.reg r == some (.var r.idx)

/-- What a leaf writes: the constant's slot in the frame. -/
def limS : List (Nat × Nat × Nat) := [(0, 192, 224)]

theorem wE_keep : (keepOk wE.S0 && keepOk wE.S1 && keepOk wE.S2 && writesWithin wE.S0 limS &&
    writesWithin wE.S1 limS && writesWithin wE.S2 limS) = true := by
  decide +kernel

theorem wB_keep : (keepOk wB.S0 && writesWithin wB.S0 limS) = true := by
  decide +kernel

theorem w16_keep : (keepOk w16.S0 && keepOk w16.S1 && writesWithin w16.S0 limS && writesWithin w16.S1 limS) = true := by
  decide +kernel

theorem w461_keep : (keepOk w461.S0 && writesWithin w461.S0 limS) = true := by
  decide +kernel

theorem w4_keep : (keepOk w4.S0 && keepOk w4.S1 && writesWithin w4.S0 limS && writesWithin w4.S1 limS) = true := by
  decide +kernel

theorem w464_keep : (keepOk w464.S0 && writesWithin w464.S0 limS) = true := by
  decide +kernel

theorem w1_keep : (keepOk w1.S0 && writesWithin w1.S0 limS) = true := by
  decide +kernel

/-! ## The registers that the proof reads -/

theorem wE_regs : wE.S0.reg .r9 = some (.var 25) ∧
    (wE.S1.reg .rax = some (.var 24) ∧ wE.S1.reg .rcx = some (.var 23) ∧ wE.S1.reg .r9 = some (.var 25)) ∧
    wE.S2.reg .rax = some (.var 24) ∧ wE.S2.reg .rcx = some (.var 23) ∧ wE.S2.reg .r9 = some (.var 25) ∧
    wE.S2.reg .rdx = some (.lit 0) := by
  decide +kernel

/-- What is left of `x` entries above a multiple of `M + 1`, at least one, `M + 1` a power of two. -/
def restS (x : Sym) (M : Nat) : Sym :=
  .ite (.not (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 x) (.lit M)) (.lit 0)))
    (.bin .and .W32 (.un .trunc .W32 x) (.lit M)) (.lit (M + 1))

theorem wB_regs : wB.S0.reg .rax = some (.var 0) ∧ wB.S0.reg .rcx = some (.var 2) ∧ wB.S0.reg .r9 = some (.var 9) ∧
    wB.S0.reg .rdx = some (.bin .sub .W64 (.var 0) (restS (.var 0) 15)) ∧
    wB.S0.reg .rsi = some (restS (.var 0) 15) ∧ wB.S0.reg .rdi = some (.var 2) ∧ wB.S0.reg .r8 = some (.var 0) := by
  decide +kernel

theorem w16_regs : (∀ r ∈ [Reg64.rax, .rcx, .rdx, .rsi, .r9], w16.S0.reg r = some (.var r.idx) ∧
      w16.S1.reg r = some (.var r.idx)) ∧ w16.S0.reg .rdi = some (.ptr 1 384) ∧
    w16.S0.reg .r8 = some (.bin .add .W64 (.lit 18446744073709551600) (.var 8)) := by
  decide +kernel

/-- `x` plus three times `y`, times eight. -/
def entryS (x y : Sym) : Sym :=
  .bin .add .W64 x (.bin .mul .W64 (.bin .add .W64 y (.bin .mul .W64 y (.lit 2))) (.lit 8))

theorem w461_regs : w461.S0.reg .rax = some (.var 0) ∧ w461.S0.reg .rcx = some (.var 2) ∧
    w461.S0.reg .r9 = some (.var 9) ∧ w461.S0.reg .rdx = some (.bin .sub .W64 (.var 0) (restS (.var 0) 3)) ∧
    w461.S0.reg .rsi = some (.bin .sub .W64 (.bin .add .W64 (.var 3) (restS (.var 0) 3)) (.var 0)) ∧
    w461.S0.reg .rdi = some (entryS (.var 2) (.var 3)) ∧ w461.S0.vreg .mm1 = some permS := by
  decide +kernel

theorem w4_regs : (∀ r ∈ [Reg64.rax, .rcx, .rdx, .r9], w4.S0.reg r = some (.var r.idx) ∧
      w4.S1.reg r = some (.var r.idx)) ∧ w4.S0.reg .rdi = some (.ptr 1 96) ∧
    w4.S0.reg .rsi = some (.bin .add .W64 (.lit 4) (.var 4)) ∧ w4.S0.vreg .mm1 = some permS := by
  decide +kernel

theorem w464_regs : w464.S0.reg .r9 = some (.var 9) ∧ w464.S0.reg .rax = some (.bin .sub .W64 (.var 0) (.var 3)) ∧
    w464.S0.reg .rcx = some (.bin .add .W64 (.lit 8) (entryS (.var 2) (.var 3))) := by
  decide +kernel

theorem w1_regs : w1.S0.reg .r9 = some (.var 9) ∧ w1.S0.reg .rax = some (.bin .sub .W64 (.var 0) (.lit 1)) ∧
    w1.S0.reg .rcx = some (.ptr 1 32) := by
  decide +kernel

end

end ProverAsm.Layout.X64.Committed
