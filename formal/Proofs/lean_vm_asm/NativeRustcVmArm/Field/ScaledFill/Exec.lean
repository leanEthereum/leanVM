module

public import NativeRustcVmArm.Field.ScaledFill.LinS
public import NativeRustcVmArm.Field.Frame
public import NativeRustcVmArm.Arrays.Common
public meta import NativeRustcVmArm.Arrays.Common
public import Bridge.NativeRustcVmArm.Code.Vm.ScaledFill
public meta import Bridge.NativeRustcVmArm.Code.Vm.ScaledFill
public meta import NativeRustcVmArm.Field.ScaledFill.LinS

/-! Symbolic blocks of `Scaled::fill`. A window writes 32 straight-line entries, then copies
those entries with one additional power added in a 32-iteration loop. -/

namespace NativeRustcVmArm.Field.ScaledFill

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.ScaledFill NativeRustcVmArm.Field
  NativeRustcVmArm.Field.Lin NativeRustcVmArm.Field.LinS NativeRustcVmArm.Arrays

@[expose] public section

/-- The prologue's save slots. -/
def slots : List (Nat × XReg) :=
  [(112, .X29), (120, .X30), (128, .X28), (136, .X27), (144, .X26), (152, .X25),
    (160, .X24), (168, .X23), (176, .X22), (184, .X21), (192, .X20), (200, .X19)]

abbrev entryS : SState := init [(208, true), (24, false)] (.ptr 0 208) [(.X1, .ptr 1 0)]

/-- Iterate over the three 16-byte `(pointer, count)` descriptors stored from frame offset 64. -/
def headS (t : Nat) : SState := init [(208, true)] (.ptr 0 0) [(.X8, .lit t)] [] []
  [(.load 0 0 8, 0, 64)]

abbrev headOut (t : Nat) : SState := after b3 (after b2 (headS t))

/-- One step around the outer loop, including the final branch to the epilogue. -/
abbrev limbEndS : SState := epiS 208

/-- The first 32 entries of a table, region 0. No SP access in this block. -/
abbrev lowerS : SState := init [(1536, false)] .sp
  [(.X15, .ptr 0 0), (.X17, .ptr 0 16), (.X13, .lit 27), (.X14, .lit 24)]

/-- The upper iteration advances X2 (the source) and X18 (the index) and writes an entry at
`X15 + 24 * (32 | X18)`, region 1. -/
def upperAddr : Sym := .bin .add .W64
  (.bin .mul .W64 (.bin .orr .W64 (.reg .X18) (.lit 32)) (.lit 24)) (.reg .X15)

abbrev upperS : SState := init [(24, false), (24, false)] .sp
  [(.X2, .ptr 0 16), (.X14, .lit 24)] [] [] [(upperAddr, 1, 0)]

abbrev nextIndex : Sym := .bin .add .W64 (.reg .X18) (.lit 1)

/-- The final block doubles each power. The sign of a power is available in a second register. -/
abbrev tableEndS : SState := init [(208, true)] (.ptr 0 0) [(.X13, .lit 27)]

def asr63 (a : Sym) : Sym := .un (.shift .ASR 63) .W64 a

def doublePower (p sign : XReg) : Sym :=
  .bin .eor .W64 (.bin .and .W64 (.lit 27) (asr63 (.reg sign))) (.un (.shift .LSL 1) .W64 (.reg p))

/-- Forms of the first `2^n` entries and the following power of one limb. -/
def windowF (n : Nat) (f : Form) : List Form × Form :=
  (List.range n).foldl (fun acc _ => (acc.1 ++ acc.1.map (xorF · acc.2), timesXF acc.2)) ([litF 0], f)

abbrev F (r : XReg) : List Form × Form := windowF 5 (atomF (r.idx + 1))

/-- Every byte of the word at `o` in the first half represents the form `f`. -/
def wordOk (S : SState) (o : Nat) (f : Form) : Bool :=
  match findWrite 0 o S.mem with
  | some (v, 0) => checkF 40 v f && (List.range 8).all fun i => findWrite 0 (o + i) S.mem == some (v, i)
  | _ => false

end

set_option Elab.async false

sym_block run_entry := exec b0 entryS
sym_block run_limbEnd := exec b1 limbEndS
sym_block run_head0 := exec b2 (headS 0)
sym_block run_head1 := exec b2 (headS 1)
sym_block run_head2 := exec b2 (headS 2)
sym_block run_set0 := exec b3 (after b2 (headS 0))
sym_block run_set1 := exec b3 (after b2 (headS 1))
sym_block run_set2 := exec b3 (after b2 (headS 2))
sym_block run_lower := exec b4 lowerS
sym_block run_upper := exec b5 upperS
sym_block run_tableEnd := exec b6 tableEndS
sym_block run_repeat := exec b7 (epiS 208)
sym_block run_return := exec b8 (epiS 208)

@[expose] public section

abbrev lowerOut : SState := after b4 lowerS
abbrev upperOut : SState := after b5 upperS
abbrev tableEndOut : SState := after b6 tableEndS
abbrev limbEndOut : SState := after b1 limbEndS
abbrev entryOut : SState := after b0 entryS

abbrev loadWord (off : Nat) : Sym := .load 0 off 8
abbrev written (r o : Nat) (s : SState) (v : Sym) : Prop :=
  ∀ i < 8, findWrite r (o + i) s.mem = some (v, i)

abbrev limbNext : Sym := .bin .add .W64 (loadWord 8) (.lit 1)
abbrev nextMid : Sym := .bin .eor .W64 (loadWord 32) (loadWord 24)
abbrev writeEnd (t : Nat) : Sym := .bin .add .W64
  (.bin .mul .W64 (loadWord (72 + 16 * t)) (.lit 1536)) (loadWord (64 + 16 * t))

end

public theorem entry_run : exec b0 entryS = some (entryOut, .jump label_2) := by
  rw [entryOut, after_eq run_entry, run_entry]

public theorem entry_facts :
    entryOut.sp = .ptr 0 0 ∧
    (∀ p ∈ ScaledFill.slots, p.1 + 8 ≤ 208 ∧ written 0 p.1 entryOut (.reg p.2)) ∧
    (∀ w ∈ entryOut.mem, w.r = 0 ∧ w.off + w.n ≤ 208) ∧
    entryOut.reg .X8 = some (.lit 0) ∧ entryOut.reg .X9 = some (.load 1 8 8) ∧
    entryOut.reg .X13 = some (.lit 27) ∧ entryOut.reg .X14 = some (.lit 24) ∧
    written 0 0 entryOut (.ptr 0 64) ∧ written 0 24 entryOut (.load 1 16 8) ∧
    written 0 32 entryOut (.load 1 0 8) ∧
    (∀ t < 3, written 0 (64 + 16 * t) entryOut (mkBin .add .W64 (.reg .X0) (.lit (16896 * t))) ∧
      written 0 (72 + 16 * t) entryOut (.lit 11)) := by native_decide

public theorem limbEnd_run : exec b1 limbEndS = some (limbEndOut,
    .cond (.cmp .eq .W64 limbNext (.lit 3)) label_7) := by
  rw [limbEndOut, after_eq run_limbEnd, run_limbEnd]

public theorem limbEnd_facts :
    limbEndOut.sp = .ptr 0 0 ∧
    (∀ w ∈ limbEndOut.mem, w.r = 0 ∧ 24 ≤ w.off ∧ w.off + w.n ≤ 40) ∧
    limbEndOut.reg .X8 = some limbNext ∧ limbEndOut.reg .X9 = some nextMid ∧
    limbEndOut.reg .X13 = some (.reg .X13) ∧ limbEndOut.reg .X14 = some (.reg .X14) ∧
    written 0 24 limbEndOut (loadWord 16) ∧ written 0 32 limbEndOut (loadWord 24) := by native_decide

public theorem head_run {t : Nat} (ht : t < 3) :
    exec b2 (headS t) = some (after b2 (headS t), .cond (.cmp .eq .W64 (loadWord (72 + 16 * t)) (.lit 0)) label_1) := by
  interval_cases t
  · rw [after_eq run_head0, run_head0]
  · rw [after_eq run_head1, run_head1]
  · rw [after_eq run_head2, run_head2]

public theorem set_run {t : Nat} (ht : t < 3) :
    exec b3 (after b2 (headS t)) = some (headOut t, .fall) := by
  interval_cases t
  · rw [headOut, after_eq run_set0, run_set0]
  · rw [headOut, after_eq run_set1, run_set1]
  · rw [headOut, after_eq run_set2, run_set2]

public theorem head_facts (t : Nat) (ht : t < 3) :
    (headOut t).sp = .ptr 0 0 ∧
    (∀ w ∈ (headOut t).mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 48) ∧
    (headOut t).reg .X15 = some (loadWord (64 + 16 * t)) ∧
    (headOut t).reg .X17 = some (addLit (loadWord (64 + 16 * t)) 16) ∧
    (headOut t).reg .X3 = some (loadWord 32) ∧
    (headOut t).reg .X2 = some (.reg .X9) ∧ (headOut t).reg .X1 = some (loadWord 24) ∧
    (headOut t).reg .X13 = some (.reg .X13) ∧ (headOut t).reg .X14 = some (.reg .X14) ∧
    written 0 8 (headOut t) (.lit t) ∧ written 0 16 (headOut t) (.reg .X9) ∧
    written 0 40 (headOut t) (writeEnd t) := by
  interval_cases t <;> native_decide

public theorem head_monomial_kept (t : Nat) (ht : t < 3) :
    ∀ w ∈ (headOut t).mem, w.off + w.n ≤ 24 ∨ 40 ≤ w.off := by
  interval_cases t <;> native_decide

public theorem lower_run : exec b4 lowerS = some (lowerOut, .fall) := by
  rw [lowerOut, after_eq run_lower, run_lower]

set_option maxRecDepth 8192 in
public theorem lower_facts :
    lowerOut.sp = .sp ∧ (∀ w ∈ lowerOut.mem, w.r = 0 ∧ w.off + w.n ≤ 768) ∧
    lowerOut.reg .X2 = some (.ptr 0 16) ∧ lowerOut.reg .X15 = some (.ptr 0 0) ∧
    lowerOut.reg .X17 = some (.ptr 0 16) ∧ lowerOut.reg .X18 = some (.lit 0) ∧
    lowerOut.reg .X13 = some (.lit 27) ∧ lowerOut.reg .X14 = some (.lit 24) ∧
    (lowerOut.reg .X11).map (checkF 40 · (F .X3).2) = some true ∧
    (lowerOut.reg .X12).map (checkF 40 · (F .X2).2) = some true ∧
    (lowerOut.reg .X0).map (checkF 40 · (F .X1).2) = some true ∧
    (lowerOut.reg .X9).map (fun v => checkF 40 (asr63 v) (sarF (F .X3).2)) = some true ∧
    (lowerOut.reg .X10).map (fun v => checkF 40 (asr63 v) (sarF (F .X2).2)) = some true ∧
    (lowerOut.reg .X1).map (fun v => checkF 40 (asr63 v) (sarF (F .X1).2)) = some true ∧
    (∀ n < 32, wordOk lowerOut (24 * n) ((F .X3).1.getD n []) = true ∧
      wordOk lowerOut (24 * n + 8) ((F .X2).1.getD n []) = true ∧
      wordOk lowerOut (24 * n + 16) ((F .X1).1.getD n []) = true) := by
  rw [lowerOut, after_eq run_lower]
  native_decide

public theorem upper_run : exec b5 upperS = some (upperOut,
    .cond (.not (.cmp .eq .W64 nextIndex (.lit 32))) label_5) := by
  rw [upperOut, after_eq run_upper, run_upper]

public theorem upper_facts :
    upperOut.sp = .sp ∧ (∀ w ∈ upperOut.mem, w.r = 1 ∧ w.off + w.n ≤ 24) ∧
    upperOut.reg .X2 = some (.ptr 0 40) ∧ upperOut.reg .X18 = some nextIndex ∧
    (∀ r ∈ [XReg.X0, .X1, .X9, .X10, .X11, .X12, .X13, .X14, .X15, .X17],
      upperOut.reg r = upperS.reg r) ∧
    written 1 0 upperOut (.bin .eor .W64 (.load 0 0 8) (.reg .X11)) ∧
    written 1 8 upperOut (.bin .eor .W64 (.load 0 8 8) (.reg .X12)) ∧
    written 1 16 upperOut (.bin .eor .W64 (.load 0 16 8) (.reg .X0)) := by native_decide

public theorem tableEnd_run : exec b6 tableEndS = some (tableEndOut,
    .cond (.not (.cmp .eq .W64 (.bin .add .W64 (.reg .X15) (.lit 1536)) (loadWord 40))) label_4) := by
  rw [tableEndOut, after_eq run_tableEnd, run_tableEnd]

public theorem tableEnd_facts :
    tableEndOut.sp = .ptr 0 0 ∧ tableEndOut.mem = [] ∧
    tableEndOut.reg .X15 = some (.bin .add .W64 (.reg .X15) (.lit 1536)) ∧
    tableEndOut.reg .X17 = some (.bin .add .W64 (.reg .X17) (.lit 1536)) ∧
    tableEndOut.reg .X13 = some (.lit 27) ∧ tableEndOut.reg .X14 = some (.reg .X14) ∧
    tableEndOut.reg .X3 = some (doublePower .X11 .X9) ∧
    tableEndOut.reg .X2 = some (doublePower .X12 .X10) ∧
    tableEndOut.reg .X1 = some (doublePower .X0 .X1) := by native_decide

public theorem repeat_run : exec b7 (epiS 208) = some (after b7 (epiS 208), .jump label_1) := by
  rw [after_eq run_repeat, run_repeat]

public theorem repeat_state : after b7 (epiS 208) = epiS 208 := by
  rw [after_eq run_repeat]
  rfl

public theorem return_run : exec b8 (epiS 208) = some (after b8 (epiS 208), .ret) := by
  rw [after_eq run_return, run_return]

public theorem return_facts : (after b8 (epiS 208)).mem = [] ∧
    Arrays.restores ScaledFill.slots 208 (after b8 (epiS 208)) = true := by native_decide

end NativeRustcVmArm.Field.ScaledFill
