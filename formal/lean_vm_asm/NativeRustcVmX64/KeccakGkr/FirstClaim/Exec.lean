module

public import NativeRustcVmX64.Transcript.Frame
public import NativeRustcVmX64.Code.Vm.FirstClaim
public import NativeRustcVmX64.Code.Vm.EWMul.Names
public meta import NativeRustcVmX64.Code.Vm.FirstClaim
public meta import NativeRustcVmX64.Transcript.Frame

/-! Symbolic block certificates for `first_claim`'s weight initialization. -/

namespace NativeRustcVmX64.KeccakGkr.FirstClaim

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.FirstClaim NativeRustcVmX64.Transcript

@[expose] public section

/-- The call slot is at offset zero; the entry RSP is at offset 896. -/
def slots : Slots :=
  [(888, .rbp), (880, .r15), (872, .r14), (864, .r13), (856, .r12), (848, .rbx)]

/-- The four argument words above the caller's return address. -/
def argAliases : List (Sym × Nat × Int) :=
  [(.ptr 0 904, 1, 0), (.ptr 0 912, 1, 8), (.ptr 0 920, 1, 16), (.ptr 0 928, 1, 24)]

def entryS : SState := init [904, 32] [(.rsp, .ptr 0 896)] [] [] argAliases

def callS : SState := init [904, 32] [(.rsp, .ptr 0 8)] [] [] argAliases

/-- The current group of five weights is region 2. -/
def zeroS : SState := init [904, 32, 80] [(.rsp, .ptr 0 8)] [] []
  [(.bin .add .W64 (.reg .rdx) (.reg .rax), 2, 72)]

/-- Registers holding their atoms. -/
def atoms (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ S.reg r == some (.reg r)

/-- Every write in region `r` between `lo` and `hi`. -/
def withinR (S : SState) (r lo hi : Nat) : Bool :=
  S.mem.all fun w ↦ w.r == r && decide (lo ≤ w.off) && decide (w.off + w.n ≤ hi)

abbrev within (S : SState) (lo hi : Nat) : Bool := withinR S 0 lo hi

/-- The 8-byte words starting at `lo` are zero. -/
def zerosR (S : SState) (r lo n : Nat) : Bool :=
  (List.range n).all fun q ↦ (List.range 8).all fun t ↦
    findWrite r (lo + 8 * q + t) S.mem == some (.lit 0, t)

abbrev zeros (S : SState) (lo n : Nat) : Bool := zerosR S 0 lo n

end

set_option Elab.async false

sym_block e0 := exec b0 entryS
sym_block e1 := exec b1 zeroS
sym_block e2 := exec b2 callS

public section

/-- Prologue spills, in increasing frame order. -/
@[expose] def spills : List (Nat × Reg64) :=
  [(16, .rdi), (32, .rcx), (40, .rsi), (48, .r9), (56, .rdx), (64, .r8)]

theorem spills_fit : ∀ p ∈ spills, p.1 + 8 ≤ 904 := by decide

theorem ok_b0 : ProOk 896 8 slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 896) ∧
    (∀ p ∈ spills, ∀ i < 8, findWrite 0 (p.1 + i) (after b0 entryS).mem = some (.reg p.2, i)) ∧
    (after b0 entryS).reg .rdx = some (.load 1 24 8) ∧
    (after b0 entryS).reg .rax = some (.lit 72) := by
  rw [after_eq e0]; decide +kernel

theorem exit_b0 : exec b0 entryS = some (after b0 entryS, .fall) := e0.trans (by rw [after_eq e0])

/-- Advance the zeroing cursor by 80 bytes. -/
@[expose] def nextZero : Sym := .bin .add .W64 (.lit 80) (.reg .rax)

theorem ok_b1 : MidOk 896 8 slots (after b1 zeroS) = true ∧
    withinR (after b1 zeroS) 2 0 80 = true ∧ zerosR (after b1 zeroS) 2 0 10 = true ∧
    (after b1 zeroS).reg .rax = some nextZero ∧ atoms (after b1 zeroS) [.rdx] = true := by
  rw [after_eq e1]; decide +kernel

theorem exit_b1 : exec b1 zeroS = some (after b1 zeroS,
    .cond (SBool.cmp .eq .W64 nextZero (.lit 25672)).not label_1) :=
  e1.trans (by rw [after_eq e1]; rfl)

theorem ok_b2 : MidOk 896 8 slots (after b2 callS) = true ∧ (after b2 callS).mem = [] ∧
    (after b2 callS).reg .rcx = some (.lit 0) ∧ atoms (after b2 callS) [.rdx] = true := by
  rw [after_eq e2]; decide +kernel

theorem exit_b2 : exec b2 callS = some (after b2 callS, .jump label_3) := e2.trans (by rw [after_eq e2])

end

end NativeRustcVmX64.KeccakGkr.FirstClaim
