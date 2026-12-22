module

public import Elf.Arm.Sym
public import Bridge.NativeRustcArm.Code.Sphincs.WotsLeaf
public import NativeRustcArm.WotsLeaf.Exec
public import NativeRustcArm.WotsLeaf.ChainDef
public meta import Bridge.NativeRustcArm.Code.Sphincs.WotsLeaf
public meta import NativeRustcArm.WotsLeaf.ChainDef

/-!
# The chain loop's head `b4`, the step's entry `b5` and the chain's end `b3`, run by the executor

`b4` for chain `i` (checked for each `i < 40` by `decide`) loads the digit into `X28`, the index
into `X19` and the signature's value into `F + 1816`, and branches on the digit above 14; `b5`
writes the big-endian `i` at `F + 136`; `b3` stores the value as chain `i`'s end and goes on to
chain `i + 1`.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustcArm.Sym NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- At `b4` for chain `i`: the frame (0) and the signature (1), whose address is in `X8`. -/
def sB4 (i : Nat) : SState :=
  init [(2336, true), (800, false)] (.ptr 0 0)
    [(.X8, .ptr 1 0), (.X10, .ptr 0 144), (.X12, .lit i), (.X13, .lit 20)]

/-- The digit's load. -/
def dig (i : Nat) : Sym := .load 0 (144 + i) 1

/-- `b4`'s writes: the signature's value into `F + 1816`. -/
def w4 (i : Nat) : List Write :=
  [⟨0, 1824, 8, .load 1 (20 * i + 8) 8⟩, ⟨0, 1816, 8, .load 1 (20 * i) 8⟩,
    ⟨0, 1832, 4, .load 1 (20 * i + 16) 4⟩]

/-- `b4`'s branch: the digit above 14. -/
def c4 (i : Nat) : SBool :=
  .and (.not (.cmp .ult .W64 (dig i) (.lit 14))) (.not (.cmp .eq .W64 (dig i) (.lit 14)))

/-- `b4` as the executor runs it. -/
def ok4 (i : Nat) : Bool :=
  match exec b4 (sB4 i) with
  | some (S, x) => x == .cond (c4 i) label_2 && S.mem == w4 i && S.reg .X28 == some (dig i) &&
      S.reg .X19 == some (.lit i) && S.sp == .ptr 0 0 &&
      keptRegs.all fun r ↦ S.reg r == (sB4 i).reg r
  | none => false

/-- At `b3` for chain `i`: the frame, the index in `X19`. -/
def sB3 (i : Nat) : SState := init [(2336, true)] (.ptr 0 0) [(.X19, .lit i)]

/-- `b3`'s writes: the value at `F + 1816` as chain `i`'s end (and a copy at `F + 184`). -/
def w3 (i : Nat) : List Write :=
  [⟨0, 984 + 20 * i + 16, 4, .load 0 1832 4⟩, ⟨0, 984 + 20 * i + 8, 8, .load 0 1824 8⟩,
    ⟨0, 984 + 20 * i, 8, .load 0 1816 8⟩, ⟨0, 200, 4, .load 0 1832 4⟩, ⟨0, 192, 8, .load 0 1824 8⟩,
    ⟨0, 184, 8, .load 0 1816 8⟩]

/-- `b3` as the executor runs it. -/
def ok3 (i : Nat) : Bool :=
  match exec b3 (sB3 i) with
  | some (S, x) => x == .cond (.lit (i + 1 == 40)) label_24 && S.mem == w3 i &&
      S.reg .X12 == some (.lit (i + 1)) && S.reg .X13 == some (.lit 20) &&
      S.reg .X10 == some (.ptr 0 144) && S.reg .X8 == some (.load 0 104 8) && S.sp == .ptr 0 0 &&
      keptRegs.all fun r ↦ S.reg r == (sB3 i).reg r
  | none => false

end

set_option Elab.async false

public theorem ok4_all : ∀ i < 40, ok4 i = true := by native_decide
public theorem ok3_all : ∀ i < 40, ok3 i = true := by native_decide

public theorem w4_cov : ∀ i < 40, covers (w4 i) 0 1816 8 (.load 1 (20 * i) 8) = true ∧
    covers (w4 i) 0 1824 8 (.load 1 (20 * i + 8) 8) = true ∧
    covers (w4 i) 0 1832 4 (.load 1 (20 * i + 16) 4) = true := by
  native_decide

public theorem w3_cov : ∀ i < 40, covers (w3 i) 0 (984 + 20 * i) 8 (.load 0 1816 8) = true ∧
    covers (w3 i) 0 (984 + 20 * i + 8) 8 (.load 0 1824 8) = true ∧
    covers (w3 i) 0 (984 + 20 * i + 16) 4 (.load 0 1832 4) = true := by
  native_decide

/-- At `b5`: the frame, every register an atom. -/
@[expose] public def s5 : SState := init [(2336, true)] (.ptr 0 0)

sym_block run_b5 := exec b5 s5

public theorem b5_facts :
    covers (after b5 s5).mem 0 136 4 (.un .rev .W32 (.reg .X19)) = true ∧
    (∀ w ∈ (after b5 s5).mem, w.r = 0 ∧ 136 ≤ w.off ∧ w.off + w.n ≤ 136 + 4) ∧
    (after b5 s5).sp = .ptr 0 0 ∧
    (∀ r ∈ XReg.X19 :: XReg.X28 :: keptRegs, (after b5 s5).reg r = some (.reg r)) := by
  native_decide

sym_block run_b31 := exec b31 s5

end NativeRustcArm.WotsLeaf
