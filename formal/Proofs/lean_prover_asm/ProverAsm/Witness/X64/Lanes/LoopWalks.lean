module

public import ProverAsm.Witness.X64.Lanes.CommitWalks
public import ProverAsm.Witness.X64.Lanes.Stage
public meta import ProverAsm.Witness.X64.Lanes.Stage
public meta import ProverAsm.Witness.X64.Lanes.CommitWalks

/-!
# The walks of the `lanes` closure's prologue and lane loop head
-/

namespace ProverAsm.Witness.X64.Lanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure1Closure1

@[expose] public section

/-- `-32`, the mask of a 32-byte alignment. -/
def M32 : Nat := 18446744073709551584

/-- RSP after `andq $-32`: the pushes' base masked. -/
def andS : Sym := .bin .and .W64 (.ptr 1 0) (.lit M32)

/-- RSP after `subq $1248`. -/
def subS : Sym := .bin .sub .W64 andS (.lit 1248)

/-- The prologue's template: region 0 the frame from the aligned RSP, region 1 the pushes and the
return address, region 2 `.LCPI214_5`; the arguments ghosts `80` to `83`, ZMM0's lanes ghosts `90`
to `97` (the code zeroes it with `vpxor`). -/
def pT : Tpl where
  sizes := [1248, 56, 2]
  ro := [2]
  regs := [(.rsp, .ptr 1 48), (.rdi, .var 80), (.rsi, .var 81), (.rdx, .var 82), (.rcx, .var 83)]
  labels := [(".LCPI214_5", 2)]
  bounds := [alignFact 0 16, alignFact 0 32]
  aliases := [(andS, 0, 1248), (subS, 0, 0)]
  known := [⟨2, 0, 2, .lit 255⟩]
  vregs := [(.mm0, (List.range 8).map fun j ↦ .var (90 + j))]

/-- The lane loop's head: region 0 the frame; RAX the lane, ghost `84`; YMM9 the `j = 8` mask. -/
def lT : Tpl where
  sizes := [1248]
  regs := [(.rsp, .ptr 0 0), (.rax, .var 84)]
  vregs := [(.mm9, mask8Lanes)]

end

set_option Elab.async false

public section

sym_walk wP := run code (jumpTable code) [laneAt] 0 pT.S

sym_walk wLH := run code (jumpTable code) [gatherAt] laneAt lT.S

end

/-! ## The leaves -/

/-- `25·mm`, as the prologue computes it from RDX (ghost `82`). -/
@[expose] public def mm25S : Sym :=
  .bin .add .W64 (.bin .add .W64 (.var 82) (.bin .mul .W64 (.var 82) (.lit 4)))
    (.bin .mul .W64 (.bin .add .W64 (.var 82) (.bin .mul .W64 (.var 82) (.lit 4))) (.lit 4))

/-- The prologue's leaf: RAX `0`, RSP the frame, RBP the pushed RBP's address, YMM9 the mask, the
callee-saved registers kept, the writes in the frame and the pushes. -/
public theorem wP_regs : wP.S0.reg .rax = some (.lit 0) ∧ wP.S0.reg .rsp = some subS ∧
    wP.S0.reg .rbp = some (.ptr 1 40) ∧ wP.S0.vreg .mm9 = some mask8Lanes ∧
    writesWithin wP.S0 [(0, 0, 1248), (1, 0, 48)] = true := by decide +kernel

public theorem wP_frame : (∀ i < 8, findWrite 0 (8 + i) wP.S0.mem =
      some (.bin .mul .W64 (.var 82) (.lit 18446744073709551416), i)) ∧
    (∀ i < 8, findWrite 0 (16 + i) wP.S0.mem = some (.bin .mul .W64 (.var 82) (.lit 200), i)) ∧
    (∀ i < 8, findWrite 0 (32 + i) wP.S0.mem = some (mm25S, i)) ∧
    (∀ i < 8, findWrite 0 (48 + i) wP.S0.mem = some (.var 80, i)) ∧
    (∀ i < 8, findWrite 0 (56 + i) wP.S0.mem = some (.var 81, i)) ∧
    (∀ i < 8, findWrite 0 (64 + i) wP.S0.mem = some (.var 83, i)) := by decide +kernel

public theorem wP_pushes : (∀ i < 8, findWrite 1 (0 + i) wP.S0.mem = some (.reg .rbx, i)) ∧
    (∀ i < 8, findWrite 1 (8 + i) wP.S0.mem = some (.reg .r12, i)) ∧
    (∀ i < 8, findWrite 1 (16 + i) wP.S0.mem = some (.reg .r13, i)) ∧
    (∀ i < 8, findWrite 1 (24 + i) wP.S0.mem = some (.reg .r14, i)) ∧
    (∀ i < 8, findWrite 1 (32 + i) wP.S0.mem = some (.reg .r15, i)) ∧
    (∀ i < 8, findWrite 1 (40 + i) wP.S0.mem = some (.reg .rbp, i)) := by decide +kernel

/-- The lane head's leaf: RAX `0`, R13 the rows' frame offset, R14 `4096·l`, the frame's words at
`24`, `40` and `72`, YMM9 and the callee-saved rest kept. -/
public theorem wLH_regs : wLH.S0.reg .rax = some (.lit 0) ∧ wLH.S0.reg .rsp = some (.ptr 0 0) ∧
    wLH.S0.reg .r13 = some (.ptr 0 96) ∧
    wLH.S0.reg .r14 = some (.bin .shl .W64 (.bin .shl .W64 (.var 84) (.lit 6)) (.lit 6)) ∧
    wLH.S0.reg .rbp = some (.reg .rbp) ∧ wLH.S0.vreg .mm9 = some mask8Lanes ∧
    writesWithin wLH.S0 [(0, 24, 32), (0, 40, 48), (0, 72, 80)] = true := by decide +kernel

public theorem wLH_frame : (∀ i < 8, findWrite 0 (24 + i) wLH.S0.mem = some (.lit 63, i)) ∧
    (∀ i < 8, findWrite 0 (40 + i) wLH.S0.mem = some (.bin .add .W64 (.var 84) (.lit 1), i)) ∧
    (∀ i < 8, findWrite 0 (72 + i) wLH.S0.mem =
      some (.bin .add .W64 (.load 0 32 8) (.var 84), i)) := by decide +kernel

end ProverAsm.Witness.X64.Lanes
