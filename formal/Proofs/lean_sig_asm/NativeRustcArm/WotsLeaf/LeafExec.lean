module

public import Elf.Arm.Sym
public import NativeRustcArm.WotsLeaf.Exec
public import NativeRustcArm.InlineTh.ByteNF
public import Bridge.NativeRustcArm.Code.Sphincs.WotsLeaf
public meta import Bridge.NativeRustcArm.Code.Sphincs.WotsLeaf

/-!
# The leaf's blocks `b35` to `b41`, run by the executor

`sFr`: the frame alone with X26 at `F + 832` and X28 at `F + 1568`, the start of `b35` to `b40`;
`s41`: the frame and the output, with X19 one. `outOk`: each byte of the output is the byte the
leaf's output has (`symByte`).
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustcArm.Sym NativeRustcArm.Sphincs.WotsLeaf NativeRustcArm.InlineTh

@[expose] public section

/-- The start of `b35` to `b40`: the frame, X26 at `F + 832`, X28 at `F + 1568`. -/
def sFr : SState := init [(2032, true)] (.ptr 0 0) [(.X26, .ptr 0 832), (.X28, .ptr 0 1568)]

/-- The start of `b41`: the frame and the output (through the pointer at `F + 80`), X19 one. -/
def s41 : SState :=
  init [(2032, true), (55, false)] (.ptr 0 0) [(.X19, .lit 1), (.X26, .ptr 0 832)] [] []
    [(.load 0 80 8, 1, 0)]

/-- The byte the output's byte `q` is: the tag, then the digits at `F + 148`, then the digest at
`F + 1480`. -/
def expOut (q : Nat) : XB :=
  if q = 0 then ⟨1, []⟩ else if q < 37 then ⟨0, [(0, 147 + q)]⟩ else ⟨0, [(0, 1480 + (q - 37))]⟩

/-- A state that keeps SP, X26 and X28. -/
def regsOk (S : SState) : Bool :=
  S.reg .X26 == some (.ptr 0 832) && S.reg .X28 == some (.ptr 0 1568) && S.sp == .ptr 0 0

/-- Each byte of the output is written as `expOut` says. -/
def outOk (S : SState) : Bool :=
  (List.range 55).all fun q ↦ match findWrite 1 q S.mem with
    | some (v, t) => decide (symByte 40 v t = some (expOut q))
    | none => false

end

set_option Elab.async false

sym_block run_b35 := exec b35 sFr
sym_block run_b36 := exec b36 sFr
sym_block run_b37 := exec b37 sFr
sym_block run_b38 := exec b38 sFr
sym_block run_b39 := exec b39 sFr
sym_block run_b40 := exec b40 sFr
sym_block run_b41 := exec b41 s41

public theorem regsOk_all : regsOk (after b35 sFr) = true ∧ regsOk (after b36 sFr) = true ∧
    regsOk (after b37 sFr) = true ∧ regsOk (after b38 sFr) = true ∧
    regsOk (after b39 sFr) = true ∧ regsOk (after b40 sFr) = true := by
  decide +kernel

public theorem b35_regs : (after b35 sFr).reg .X0 = some (.ptr 0 184) ∧
    (after b35 sFr).reg .X1 = some (.ptr 0 832) ∧ (after b35 sFr).reg .X2 = some (.lit 648) ∧
    (after b35 sFr).mem = [] ∧ (after b35 sFr).sp = .ptr 0 0 := by
  decide +kernel

public theorem b36_regs : (after b36 sFr).reg .X0 = some (.ptr 0 832) ∧
    (after b36 sFr).reg .X1 = some (.lit 0) ∧ (after b36 sFr).reg .X2 = some (.lit 344) ∧
    (after b36 sFr).reg .X19 = some (.lit 1) ∧ (after b36 sFr).sp = .ptr 0 0 := by
  decide +kernel

public theorem b36_mem : ∀ w ∈ (after b36 sFr).mem, w.r = 0 ∧ 184 ≤ w.off ∧ w.off + w.n ≤ 1936 := by
  decide +kernel

public theorem b36_mem2 : ∀ w ∈ (after b36 sFr).mem, w.r = 0 ∧ 1592 ≤ w.off ∧ w.off + w.n ≤ 1614 := by
  decide +kernel

public theorem b36_cov : covers (after b36 sFr).mem 0 1602 4 (.load 0 16 4) = true ∧
    covers (after b36 sFr).mem 0 1593 8 (.load 0 8 8) = true ∧
    covers (after b36 sFr).mem 0 1606 8 (.lit 0) = true ∧
    covers (after b36 sFr).mem 0 1592 1 (.load 0 20 4) = true ∧
    covers (after b36 sFr).mem 0 1601 1 (.lit 1) = true := by
  decide +kernel

public theorem b37_regs : (after b37 sFr).reg .X0 = some (.ptr 0 832) ∧
    (after b37 sFr).reg .X1 = some (.load 0 136 8) ∧ (after b37 sFr).reg .X2 = some (.lit 18) ∧
    (after b37 sFr).mem = [] ∧ (after b37 sFr).sp = .ptr 0 0 := by
  decide +kernel

public theorem b38_regs : (after b38 sFr).reg .X0 = some (.ptr 0 832) ∧
    (after b38 sFr).reg .X1 = some (.ptr 0 1592) ∧ (after b38 sFr).reg .X2 = some (.lit 22) ∧
    (after b38 sFr).mem = [] ∧ (after b38 sFr).sp = .ptr 0 0 := by
  decide +kernel

public theorem b39_regs : (after b39 sFr).reg .X0 = some (.ptr 0 832) ∧
    (after b39 sFr).reg .X1 = some (.ptr 0 184) ∧ (after b39 sFr).reg .X2 = some (.lit 648) ∧
    (after b39 sFr).mem = [] ∧ (after b39 sFr).sp = .ptr 0 0 := by
  decide +kernel

public theorem b40_regs : (after b40 sFr).reg .X0 = some (.ptr 0 1480) ∧
    (after b40 sFr).reg .X1 = some (.ptr 0 832) ∧
    (after b40 sFr).mem = [] ∧ (after b40 sFr).sp = .ptr 0 0 := by
  decide +kernel

/-- The calls' blocks keep X19. -/
public theorem x19_all : (after b35 sFr).reg .X19 = some (.reg .X19) ∧
    (after b37 sFr).reg .X19 = some (.reg .X19) ∧ (after b38 sFr).reg .X19 = some (.reg .X19) ∧
    (after b39 sFr).reg .X19 = some (.reg .X19) ∧ (after b40 sFr).reg .X19 = some (.reg .X19) := by
  decide +kernel

public theorem b41_sp : (after b41 s41).sp = .ptr 0 0 := by decide +kernel

public theorem b41_mem : ∀ w ∈ (after b41 s41).mem,
    (w.r = 1 ∧ w.off + w.n ≤ 55) ∨ (w.r = 0 ∧ 832 ≤ w.off ∧ w.off + w.n ≤ 886) := by
  decide +kernel

public theorem b41_out : outOk (after b41 s41) = true := by decide +kernel

end NativeRustcArm.WotsLeaf
