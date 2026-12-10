module

public import NativeRustcVmArm.Field.ScaledFill.LinS
public import NativeRustcVmArm.Field.Frame
public import NativeRustcVmArm.Arrays.Common
public import NativeRustcVmArm.Code.Vm.ScaledFill
public meta import NativeRustcVmArm.Field.Frame
public meta import NativeRustcVmArm.Arrays.Common
public meta import NativeRustcVmArm.Code.Vm.ScaledFill

/-!
# `Scaled::fill`'s blocks, run by the symbolic executor (AArch64)

Region 0 is the 272-byte frame below the entry's SP (`frameS 272`; SP its base after the
prologue): the limbs' descriptors' address at 8, the limb flag at 20 (4 bytes), the monomial's
limbs at 24, 32, the limb's end at 40, scratch at 48-127, the iterator at 128, 136, the two limbs'
(tables, count) at 144-175, the twelve saved registers at 176-271.
- the entry (`b0`, `b2`, `b3`) from `frameS 272`;
- a table (`b4`) from `tabS`: region 1 the table's 1024 bytes at X11, X13 = 27; it writes the
  table and the scratch;
- a limb's end and the next limb's head (`b5`, `b1`, `b2`, `b3`) from `swS` (the frame's word at
  8 its address plus 144);
- the epilogue (`b6`) from `epiS 272`.
The table's entries and the next window's power are checked against `windowF`, the forms of the
model's `Scaled.window` (`LinS.checkF`).
-/

namespace NativeRustcVmArm.Field.ScaledFill

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.ScaledFill NativeRustcVmArm.Field
  NativeRustcVmArm.Field.Lin NativeRustcVmArm.Field.LinS NativeRustcVmArm.Arrays

@[expose] public section

/-- The saved registers' slots. -/
def slots : List (Nat × XReg) :=
  [(176, .X29), (184, .X30), (192, .X28), (200, .X27), (208, .X26), (216, .X25), (224, .X24),
    (232, .X23), (240, .X22), (248, .X21), (256, .X20), (264, .X19)]

/-- At a table: the frame, the table (region 1) at X11, X13 = 27. -/
def tabS : SState := init [(272, true), (1024, false)] (.ptr 0 0) [(.X11, .ptr 1 0), (.X13, .lit 27)]

/-- At a limb's end: the frame, its word at 8 its address plus 144, X13 = 27. -/
def swS : SState := init [(272, true)] (.ptr 0 0) [(.X13, .lit 27)] [] [] [(.load 0 8 8, 0, 144)]

/-- The forms of `Scaled.window`'s entries and next power, from the form of a limb of its power. -/
def windowF (f : Form) : List Form × Form :=
  (List.range 6).foldl (fun acc _ ↦ (acc.1 ++ acc.1.map (xorF · acc.2), timesXF acc.2)) ([litF 0], f)

/-- The forms of limb `0` (from X8) and limb `1` (from X9). -/
def F0 : List Form × Form := windowF (atomF (XReg.X8.idx + 1))
def F8 : List Form × Form := windowF (atomF (XReg.X9.idx + 1))

/-- The 8 bytes at `o` in region 1 are one value of the form `f`. -/
def wordOk (S : SState) (o : Nat) (f : Form) : Bool :=
  match findWrite 1 o S.mem with
  | some (v, 0) => checkF 40 v f && (List.range 8).all fun i ↦ findWrite 1 (o + i) S.mem == some (v, i)
  | _ => false

/-- The new monomial's limb `1`: `c0 + x·c1` from the frame's words 24, 32. -/
def monoY : Sym :=
  .bin .eor .W64 (.bin .eor .W64 (.bin .and .W64 (.lit 27) (.un (.shift .ASR 63) .W64 (.load 0 32 8)))
    (.un (.shift .LSL 1) .W64 (.load 0 32 8))) (.load 0 24 8)

end

set_option Elab.async false

sym_block run_tab := exec b4 tabS
sym_block run_e0 := exec b0 (frameS 272)
sym_block run_e2 := exec b2 (after b0 (frameS 272))
sym_block run_e3 := exec b3 (after b2 (after b0 (frameS 272)))
sym_block run_s5 := exec b5 swS
sym_block run_s1 := exec b1 (after b5 swS)
sym_block run_s2 := exec b2 (after b1 (after b5 swS))
sym_block run_s3 := exec b3 (after b2 (after b1 (after b5 swS)))
sym_block run_b6 := exec b6 (epiS 272)

@[expose] public section

/-- After a table. -/
abbrev tabOut : SState := after b4 tabS
/-- After the entry. -/
abbrev entryOut : SState := after b3 (after b2 (after b0 (frameS 272)))
/-- At `b1`'s test. -/
abbrev endOut : SState := after b1 (after b5 swS)
/-- After the next limb's head. -/
abbrev switchOut : SState := after b3 (after b2 (after b1 (after b5 swS)))

end

public theorem tab_facts :
    tabOut.sp = .ptr 0 0 ∧ tabOut.reg .X11 = some (.ptr 1 1024) ∧
    tabOut.reg .X13 = some (.lit 27) ∧ tabOut.reg .X10 = some (.load 0 40 8) ∧
    (tabOut.reg .X8).map (checkF 40 · F0.2) = some true ∧
    (tabOut.reg .X9).map (checkF 40 · F8.2) = some true ∧
    (∀ w ∈ tabOut.mem, (w.r = 1 ∧ w.off + w.n ≤ 1024) ∨ (w.r = 0 ∧ 48 ≤ w.off ∧ w.off + w.n ≤ 128)) ∧
    ∀ n < 64, wordOk tabOut (16 * n) (F0.1.getD n []) = true ∧
      wordOk tabOut (16 * n + 8) (F8.1.getD n []) = true := by
  decide +kernel

public theorem tab_exit : exec b4 tabS = some (tabOut,
    .cond (.not (.cmp .eq .W64 (.ptr 1 1024) (.load 0 40 8))) label_4) := by
  rw [tabOut, after_eq run_tab, run_tab]

public theorem length_F : F0.1.length = 64 ∧ F8.1.length = 64 := by decide +kernel

public theorem entry_facts :
    (∀ p ∈ ScaledFill.slots, p.1 + 8 ≤ 272 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) entryOut.mem = some (.reg p.2, i)) ∧
    (∀ w ∈ entryOut.mem, w.r = 0 ∧ w.off + w.n ≤ 272) ∧
    entryOut.sp = .ptr 0 0 ∧
    entryOut.reg .X11 = some (.reg .X0) ∧ entryOut.reg .X13 = some (.lit 27) ∧
    entryOut.reg .X8 = some (.reg .X1) ∧ entryOut.reg .X9 = some (.reg .X2) := by
  decide +kernel

public theorem entry_words :
    (∀ i < 8, findWrite 0 (8 + i) entryOut.mem = some (.ptr 0 144, i)) ∧
    (∀ i < 4, findWrite 0 (20 + i) entryOut.mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 0 (24 + i) entryOut.mem = some (.reg .X1, i)) ∧
    (∀ i < 8, findWrite 0 (32 + i) entryOut.mem = some (.reg .X2, i)) ∧
    (∀ i < 8, findWrite 0 (40 + i) entryOut.mem =
      some (.bin .add .W64 (.reg .X0) (.lit 11264), i)) := by
  decide +kernel

public theorem entry_words2 :
    (∀ i < 8, findWrite 0 (144 + i) entryOut.mem = some (.reg .X0, i)) ∧
    (∀ i < 8, findWrite 0 (152 + i) entryOut.mem = some (.lit 11, i)) ∧
    (∀ i < 8, findWrite 0 (160 + i) entryOut.mem =
      some (.bin .add .W64 (.reg .X0) (.lit 11264), i)) ∧
    (∀ i < 8, findWrite 0 (168 + i) entryOut.mem = some (.lit 11, i)) := by
  decide +kernel

public theorem end_facts :
    endOut.sp = .ptr 0 0 ∧ (∀ w ∈ endOut.mem, w.r = 0 ∧ 24 ≤ w.off ∧ w.off + w.n ≤ 40) ∧
    (∀ i < 8, findWrite 0 (24 + i) endOut.mem = some (.load 0 32 8, i)) ∧
    (∀ i < 8, findWrite 0 (32 + i) endOut.mem = some (monoY, i)) := by
  decide +kernel

public theorem switch_facts :
    switchOut.sp = .ptr 0 0 ∧ (∀ w ∈ switchOut.mem, w.r = 0 ∧ 20 ≤ w.off ∧ w.off + w.n ≤ 48) ∧
    switchOut.reg .X11 = some (.load 0 160 8) ∧ switchOut.reg .X13 = some (.lit 27) ∧
    switchOut.reg .X8 = some (.load 0 32 8) ∧ switchOut.reg .X9 = some monoY ∧
    (∀ i < 8, findWrite 0 (24 + i) switchOut.mem = some (.load 0 32 8, i)) ∧
    (∀ i < 8, findWrite 0 (32 + i) switchOut.mem = some (monoY, i)) ∧
    (∀ i < 4, findWrite 0 (20 + i) switchOut.mem = some (.lit 1, i)) ∧
    (∀ i < 8, findWrite 0 (40 + i) switchOut.mem = some (.bin .add .W64 (.load 0 160 8)
      (.un (.shift .LSL 10) .W64 (.load 0 168 8)), i)) := by
  decide +kernel

public theorem exits :
    exec b0 (frameS 272) = some (after b0 (frameS 272), .jump label_2) ∧
    exec b2 (after b0 (frameS 272)) = some (after b2 (after b0 (frameS 272)), .cond (.lit false) label_1) ∧
    exec b3 (after b2 (after b0 (frameS 272))) = some (entryOut, .fall) ∧
    exec b5 swS = some (after b5 swS, .jump label_1) ∧
    exec b1 (after b5 swS) = some (endOut, .cond (.bit .W32 (.load 0 20 4) 0) label_5) ∧
    exec b2 endOut = some (after b2 endOut, .cond (.cmp .eq .W64 (.load 0 168 8) (.lit 0)) label_1) ∧
    exec b3 (after b2 endOut) = some (switchOut, .fall) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (rw [after_eq run_e0, run_e0])
    | (rw [after_eq run_e2, run_e2])
    | (rw [entryOut, after_eq run_e3, run_e3])
    | (rw [after_eq run_s5, run_s5])
    | (rw [endOut, after_eq run_s1, run_s1])
    | (rw [endOut, after_eq run_s2, run_s2])
    | (rw [switchOut, endOut, after_eq run_s3, run_s3])

public theorem b6_facts : Arrays.restores ScaledFill.slots 272 (after b6 (epiS 272)) = true ∧
    (after b6 (epiS 272)).mem = [] ∧ exec b6 (epiS 272) = some (after b6 (epiS 272), .ret) := by
  refine ⟨by decide +kernel, by decide +kernel, by rw [after_eq run_b6, run_b6]⟩

public theorem slots_ok : ∀ p ∈ ScaledFill.slots, 176 ≤ p.1 ∧ p.1 + 8 ≤ 272 := by decide

public theorem slots_all (r : XReg) (h : calleeSaved r = true) : r ∈ ScaledFill.slots.map (·.2) := by
  cases r <;> simp_all [calleeSaved, ScaledFill.slots]

end NativeRustcVmArm.Field.ScaledFill
