module

public import Elf.Arm.Sym
public import NativeRustcArm.Code.Sphincs.WotsLeaf
public import NativeRustcArm.WotsLeaf.Exec
public meta import NativeRustcArm.Code.Sphincs.WotsLeaf

/-!
# The digit loop `b2`, one turn checked by the executor

Turn `j` reads the byte at `F + 504 + j` (X22) and writes digits `4 j .. 4 j + 3` at
`F + 1800 + 4 j .. ` (X21 + X8), going back to the head unless `j = 17`. The executor's result for
each turn is checked once (`loopOk_all`).
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustcArm.Sym NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- The byte the turn reads. -/
def lByte (j : Nat) : Sym := .load 0 (504 + j) 1

/-- Digit `t` of turn `j`, as the loop computes it. -/
def digitV (t j : Nat) : Sym :=
  match t with
  | 0 => .un (.ubfm 6 31) .W32 (lByte j)
  | 1 => .un (.ubfm 4 5) .W32 (lByte j)
  | 2 => .un (.ubfm 2 3) .W32 (lByte j)
  | _ => .bin .and .W32 (lByte j) (.lit 3)

/-- Turn `j`'s writes, newest first: digits `4 j + 3`, `+ 2`, `+ 1`, `4 j`. -/
def loopWrites (j : Nat) : List Write :=
  [⟨0, 1800 + 4 * j + 3, 1, digitV 3 j⟩, ⟨0, 1800 + 4 * j + 2, 1, digitV 2 j⟩,
    ⟨0, 1800 + 4 * j + 1, 1, digitV 1 j⟩, ⟨0, 1800 + 4 * j, 1, digitV 0 j⟩]

/-- Turn `j`'s symbolic state. -/
def loopInit (j : Nat) : SState :=
  init [(3648, true)] (.ptr 0 0)
    [(.X8, .lit (4 * j)), (.X21, .ptr 0 1800), (.X22, .ptr 0 ((504 + j : Nat) : Int))]

/-- Turn `j` as the executor runs it. -/
def loopOk (j : Nat) : Bool :=
  match exec b2 (loopInit j) with
  | some (S, x) => x == .cond (.lit (j + 1 != 18)) label_1 &&
      S.reg .X8 == some (.lit (4 * j + 4)) &&
      S.reg .X22 == some (.ptr 0 ((505 + j : Nat) : Int)) &&
      S.reg .X21 == some (.ptr 0 1800) && S.sp == .ptr 0 0 && S.mem == loopWrites j &&
      [XReg.X19, .X20, .X23, .X24, .X25, .X26, .X27, .X28, .X29, .X30].all fun r ↦
        S.reg r == (loopInit j).reg r
  | none => false

/-- The head of the loop: `X8` zero. -/
def headS : SState := init [(3648, true)] (.ptr 0 0) [(.X21, .ptr 0 1800), (.X22, .ptr 0 504)]

end

set_option Elab.async false

public theorem loopOk_all : ∀ j < 18, loopOk j = true := by decide +kernel

sym_block run_b1 := exec b1 headS

public theorem b1_regs : (after b1 headS).reg .X8 = some (.lit 0) ∧ (after b1 headS).reg .X21 = some (.ptr 0 1800) ∧
    (after b1 headS).reg .X22 = some (.ptr 0 504) ∧ (after b1 headS).sp = .ptr 0 0 ∧
    (after b1 headS).mem = [] ∧
    [XReg.X19, .X20, .X23, .X24, .X25, .X26, .X27, .X28, .X29, .X30].all (fun r ↦
      (after b1 headS).reg r == headS.reg r) = true := by
  decide +kernel

end NativeRustcArm.WotsLeaf
