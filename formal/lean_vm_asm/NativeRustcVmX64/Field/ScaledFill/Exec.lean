module

public import NativeRustcVmX64.Field.ScaledFill.LinS
public import NativeRustcVmX64.Field.Parts
public import NativeRustcVmX64.Arrays.Common
public import NativeRustcVmX64.Code.Vm.ScaledFill
public meta import NativeRustcVmX64.Field.Parts
public meta import NativeRustcVmX64.Arrays.Common
public meta import NativeRustcVmX64.Code.Vm.ScaledFill

/-!
# `Scaled::fill`'s blocks, run by the symbolic executor (x86-64)

Region 0 is the frame (`Field.frameS 176`, `Field.midS 176`): RSP at offset 8 between prologue and
epilogue, the monomial's limbs at 8, 16 (`[rsp]`, `[rsp + 8]`), the limb flag at 24, the limb's
end at 32, scratch at 40-79, the two limbs' tables and counts at 96-127, the six pushes at
128-175, the return address at 176.
- the entry (`b0`), then the first limb's head (`b2`, `b3`), from `Field.frameS 176`;
- a table (`tableRun`: `b4`, sixteen turns of `b5` (`tableChain`), `b6`) from `tabS`: region 1 the
  table's 1024 bytes, R8 at it, R15 24 above; it writes the table and the scratch;
- a limb's end (`b7`, `b1`), the next limb's head (`b2`, `b3`), from `Field.midS 176`;
- the epilogue (`b8`) from `Field.midS 176`.
The table's entries and the next window's power are checked against `windowF`, the forms of the
model's `Scaled.window` (`LinS.checkF`).
-/

namespace NativeRustcVmX64.Field.ScaledFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.ScaledFill NativeRustcVmX64.Field
  NativeRustcVmX64.Field.Lin NativeRustcVmX64.Field.LinS NativeRustcVmX64.Arrays

@[expose] public section

/-- The pushed registers' slots. -/
def slots : List (Nat × Reg64) :=
  [(168, .rbp), (160, .r15), (152, .r14), (144, .r13), (136, .r12), (128, .rbx)]

/-- At a table: the frame, the table (region 1) at R8, R15 24 above. -/
def tabS : SState := init [184, 1024] [(.rsp, .ptr 0 8), (.r8, .ptr 1 0), (.r15, .ptr 1 24)]

/-- `n` turns of `b5`, each but the last back to its head. -/
def tableChain : Nat → SState → Option SState
  | 0, S => some S
  | n + 1, S =>
    match exec b5 S with
    | some (S', x) => if x = .cond (.lit (n != 0)) label_4 then tableChain n S' else none
    | none => none

/-- A table: `b4`, sixteen turns of `b5`, `b6`. -/
def tableRun : Option (SState × Exit) :=
  match exec b4 tabS with
  | some (S1, .fall) => (tableChain 16 S1).bind (exec b6)
  | _ => none

/-- The forms of `Scaled.window`'s entries and next power, from the form of a limb of its power. -/
def windowF (f : Form) : List Form × Form :=
  (List.range 6).foldl (fun acc _ ↦ (acc.1 ++ acc.1.map (xorF · acc.2), timesXF acc.2)) ([litF 0], f)

/-- The forms of limb `0` (from RSI) and limb `1` (from RDX). -/
def F0 : List Form × Form := windowF (atomF (Reg64.rsi.idx + 1))
def F8 : List Form × Form := windowF (atomF (Reg64.rdx.idx + 1))

/-- The 8 bytes at `o` in region 1 are one value of the form `f`. -/
def wordOk (S : SState) (o : Nat) (f : Form) : Bool :=
  match findWrite 1 o S.mem with
  | some (v, 0) => checkF 40 v f && (List.range 8).all fun i ↦ findWrite 1 (o + i) S.mem == some (v, i)
  | _ => false

end

set_option Elab.async false

sym_part tr := tableRun

sym_part e0 := exec b0 (frameS 176)
sym_part e2 := exec b2 e0.out
sym_part e3 := exec b3 e2.out
sym_part s7 := exec b7 (midS 176)
sym_part s1 := exec b1 s7.out
sym_part s2 := exec b2 s1.out
sym_part s3 := exec b3 s2.out
sym_part s8 := exec b8 (midS 176)

@[expose] public section

/-- The state after the entry and the first limb's head. -/
abbrev entryOut : SState := e3.out
/-- The state after a limb's end and the next limb's head. -/
abbrev switchOut : SState := s3.out
/-- The state after a limb's end. -/
abbrev endOut : SState := s1.out

/-- The `y`-multiplied monomial's limb `1`, from the frame's words 8 and 16. -/
def monoY : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.load 0 16 8) (.load 0 16 8)) (.load 0 8 8))
    (.bin .and .W32 (.bin .sar .W64 (.load 0 16 8) (.lit 63)) (.lit 27))

/-- The limb flag's test. -/
def flagC : SBool :=
  .not (.cmp .eq .W8 (.bin .and .W8 (.load 0 24 1) (.lit 1)) (.lit 0))

end

public theorem tr_facts : tr.exit = .cond (.not (.cmp .eq .W64 (.ptr 1 1024) (.load 0 32 8))) label_3 ∧
    tr.out.reg .rsp = some (.ptr 0 8) ∧ tr.out.reg .r8 = some (.ptr 1 1024) ∧
    tr.out.reg .r15 = some (.ptr 1 1048) ∧
    (tr.out.reg .rsi).map (checkF 40 · F0.2) = some true ∧
    (tr.out.reg .rdx).map (checkF 40 · F8.2) = some true ∧
    (∀ w ∈ tr.out.mem, (w.r = 1 ∧ w.off + w.n ≤ 1024) ∨ (w.r = 0 ∧ 40 ≤ w.off ∧ w.off + w.n ≤ 80)) ∧
    ∀ n < 64, wordOk tr.out (16 * n) (F0.1.getD n []) = true ∧
      wordOk tr.out (16 * n + 8) (F8.1.getD n []) = true := by
  decide +kernel

public theorem length_F : F0.1.length = 64 ∧ F8.1.length = 64 := by decide +kernel

public theorem entry_facts :
    (∀ p ∈ ScaledFill.slots, p.1 + 8 ≤ 176 ∧ ∀ i < 8, findWrite 0 (p.1 + i) entryOut.mem = some (.reg p.2, i)) ∧
    (∀ w ∈ entryOut.mem, w.r = 0 ∧ w.off + w.n ≤ 176) ∧
    entryOut.reg .rsp = some (.ptr 0 8) ∧
    entryOut.reg .r8 = some (.reg .rdi) ∧
    entryOut.reg .r15 = some (.bin .add .W64 (.reg .rdi) (.lit 24)) ∧
    entryOut.reg .rsi = some (.reg .rsi) ∧ entryOut.reg .rdx = some (.reg .rdx) := by
  decide +kernel

public theorem entry_words :
    (∀ i < 8, findWrite 0 (8 + i) entryOut.mem = some (.reg .rsi, i)) ∧
    (∀ i < 8, findWrite 0 (16 + i) entryOut.mem = some (.reg .rdx, i)) ∧
    (∀ i < 8, findWrite 0 (24 + i) entryOut.mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 0 (32 + i) entryOut.mem =
      some (.bin .add .W64 (.reg .rdi) (.lit 11264), i)) ∧
    (∀ i < 8, findWrite 0 (96 + i) entryOut.mem = some (.reg .rdi, i)) ∧
    (∀ i < 8, findWrite 0 (104 + i) entryOut.mem = some (.lit 11, i)) ∧
    (∀ i < 8, findWrite 0 (112 + i) entryOut.mem =
      some (.bin .add .W64 (.lit 11264) (.reg .rdi), i)) ∧
    (∀ i < 8, findWrite 0 (120 + i) entryOut.mem = some (.lit 11, i)) := by
  decide +kernel

public theorem switch_facts :
    (∀ w ∈ switchOut.mem, w.r = 0 ∧ w.off + w.n ≤ 40) ∧
    switchOut.reg .rsp = some (.ptr 0 8) ∧
    switchOut.reg .r8 = some (.load 0 112 8) ∧
    switchOut.reg .r15 = some (.bin .add .W64 (.load 0 112 8) (.lit 24)) ∧
    switchOut.reg .rsi = some (.load 0 16 8) ∧ switchOut.reg .rdx = some monoY ∧
    (∀ i < 8, findWrite 0 (8 + i) switchOut.mem = some (.load 0 16 8, i)) ∧
    (∀ i < 8, findWrite 0 (16 + i) switchOut.mem = some (monoY, i)) ∧
    (∀ i < 8, findWrite 0 (24 + i) switchOut.mem = some (.bin .merge .W8 monoY (.lit 1), i)) ∧
    (∀ i < 8, findWrite 0 (32 + i) switchOut.mem =
      some (.bin .add .W64 (.load 0 112 8) (.bin .shl .W64 (.load 0 120 8) (.lit 10)), i)) := by
  decide +kernel

public theorem switch_keeps : keepsRegs (midS 176) switchOut [.rsp] = true := by decide +kernel

public theorem end_facts :
    (∀ w ∈ endOut.mem, w.r = 0 ∧ w.off + w.n ≤ 24) ∧ keepsRegs (midS 176) endOut [.rsp] = true := by
  decide +kernel

public theorem b8_facts : Arrays.restores ScaledFill.slots 176 s8.out = true ∧ s8.out.mem = [] ∧
    s8.exit = .ret (.load 0 176 8) := by
  decide +kernel

public theorem exits : e0.exit = .jump label_1 ∧ e2.exit = .cond (.lit false) label_6 ∧
    e3.exit = .fall ∧ s7.exit = .jump label_6 ∧ s1.exit = .cond flagC label_7 ∧
    s2.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 0 120 8) (.load 0 120 8)) (.lit 0))
      label_6 ∧ s3.exit = .fall := by
  decide +kernel

public theorem slots_ok : ∀ p ∈ ScaledFill.slots, 128 ≤ p.1 ∧ p.1 + 8 ≤ 176 := by decide

public theorem freeRegs_slots : Arrays.freeRegs ScaledFill.slots = [] := by decide

end NativeRustcVmX64.Field.ScaledFill
