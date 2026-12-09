module

public import Elf.Arm.Sym
public import NativeRustcArm.Code.Sphincs.WotsLeaf
public import NativeRustcArm.WotsLeaf.Exec
public import NativeRustcArm.WotsLeaf.ChainDef
public meta import NativeRustcArm.Code.Sphincs.WotsLeaf

/-!
# The chain loop's head `b6`, the step's entry `b7` and the chain's end `b5`, run by the executor

`b6` for chain `i` (checked for each `i < 72` by `decide`) loads the digit and the signature's value
(into `F + 3128`) and branches on the digit above 2; `b7` writes the big-endian `i` at `F + 424`;
`b5` stores the value as chain `i`'s end and goes on to chain `i + 1`.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustcArm.Sym NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- At `b6` for chain `i`: the frame (0) and the signature (1). -/
def sB6 (i : Nat) : SState :=
  init [(3648, true), (1296, false)] (.ptr 0 0)
    [(.X7, .lit i), (.X8, .ptr 1 0), (.X10, .ptr 0 432), (.X12, .lit 18)]

/-- The digit's load. -/
def dig (i : Nat) : Sym := .load 0 (432 + i) 1

/-- `b6`'s writes: the signature's value into `F + 3128`. -/
def w6 (i : Nat) : List Write :=
  [⟨0, 3136, 8, .load 1 (18 * i + 8) 8⟩, ⟨0, 3128, 8, .load 1 (18 * i) 8⟩,
    ⟨0, 3144, 2, .load 1 (18 * i + 16) 2⟩]

/-- `b6`'s branch: the digit above 2. -/
def c6 (i : Nat) : SBool :=
  .and (.not (.cmp .ult .W64 (dig i) (.lit 2))) (.not (.cmp .eq .W64 (dig i) (.lit 2)))

/-- `b6` as the executor runs it. -/
def ok6 (i : Nat) : Bool :=
  match exec b6 (sB6 i) with
  | some (S, x) => x == .cond (c6 i) label_4 && S.mem == w6 i && S.reg .X28 == some (dig i) &&
      S.reg .X19 == some (.lit i) && S.sp == .ptr 0 0 &&
      keptRegs.all fun r ↦ S.reg r == (sB6 i).reg r
  | none => false

/-- At `b5` for chain `i`: the frame. -/
def sB5 (i : Nat) : SState := init [(3648, true)] (.ptr 0 0) [(.X19, .lit i)]

/-- `b5`'s writes: the value at `F + 3128` as chain `i`'s end (and a copy at `F + 504`). -/
def w5 (i : Nat) : List Write :=
  [⟨0, 1800 + 18 * i + 16, 2, .load 0 3144 2⟩, ⟨0, 1800 + 18 * i + 8, 8, .load 0 3136 8⟩,
    ⟨0, 1800 + 18 * i, 8, .load 0 3128 8⟩, ⟨0, 520, 2, .load 0 3144 2⟩, ⟨0, 512, 8, .load 0 3136 8⟩,
    ⟨0, 504, 8, .load 0 3128 8⟩]

/-- `b5` as the executor runs it. -/
def ok5 (i : Nat) : Bool :=
  match exec b5 (sB5 i) with
  | some (S, x) => x == .cond (.lit (i + 1 == 72)) label_26 && S.mem == w5 i &&
      S.reg .X7 == some (.lit (i + 1)) && S.reg .X8 == some (.load 0 392 8) &&
      S.reg .X10 == some (.ptr 0 432) && S.reg .X12 == some (.lit 18) && S.sp == .ptr 0 0 &&
      keptRegs.all fun r ↦ S.reg r == (sB5 i).reg r
  | none => false

end

set_option Elab.async false

public theorem ok6_all : ∀ i < 72, ok6 i = true := by decide +kernel
public theorem ok5_all : ∀ i < 72, ok5 i = true := by decide +kernel

public theorem w6_cov : ∀ i < 72, covers (w6 i) 0 3128 8 (.load 1 (18 * i) 8) = true ∧
    covers (w6 i) 0 3136 8 (.load 1 (18 * i + 8) 8) = true ∧
    covers (w6 i) 0 3144 2 (.load 1 (18 * i + 16) 2) = true := by
  decide +kernel

public theorem w5_cov : ∀ i < 72, covers (w5 i) 0 (1800 + 18 * i) 8 (.load 0 3128 8) = true ∧
    covers (w5 i) 0 (1800 + 18 * i + 8) 8 (.load 0 3136 8) = true ∧
    covers (w5 i) 0 (1800 + 18 * i + 16) 2 (.load 0 3144 2) = true := by
  decide +kernel

/-- At `b7`: the frame, every register an atom. -/
@[expose] public def s7 : SState := init [(3648, true)] (.ptr 0 0)

sym_block run_b7 := exec b7 s7

public theorem b7_facts :
    covers (after b7 s7).mem 0 424 4 (.un .rev .W32 (.reg .X19)) = true ∧
    (∀ w ∈ (after b7 s7).mem, w.r = 0 ∧ 424 ≤ w.off ∧ w.off + w.n ≤ 424 + 4) ∧
    (after b7 s7).sp = .ptr 0 0 ∧
    (∀ r ∈ XReg.X19 :: XReg.X28 :: keptRegs, (after b7 s7).reg r = some (.reg r)) := by
  decide +kernel

end NativeRustcArm.WotsLeaf
