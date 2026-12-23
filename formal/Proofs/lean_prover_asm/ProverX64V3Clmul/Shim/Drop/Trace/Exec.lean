module

public import ProverX64V3Clmul.Shim.Drop.Run
public meta import ProverX64V3Clmul.Shim.Drop.Run
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceTraceTrace
public meta import Bridge.ProverX64V3Clmul.Code.Execute.TraceTraceTrace
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceTraceTrace2
public meta import Bridge.ProverX64V3Clmul.Code.Execute.TraceTraceTrace2
public import ProverAsm.Heavy

/-!
# `drop_glue::<Trace>`'s blocks, run by the symbolic executor (x86-64)

`core::ptr::drop_glue::<cpu::trace::Trace>` is ingested twice, as `Execute.TraceTraceTrace` and
`Execute.TraceTraceTrace2` (the same code, its labels named after each). `TCode` is either: its code,
its entry label and its local labels' names. The function pushes RBX and R12 to R15 (`tF`), keeps
the trace in RBX, and drops its six `Rows` (the row `j` at byte `32 j` of the trace) in turn, each
by the same 24 directives from `rs j`:

- the head (`rs j` to `+5`): R14 the chunks' buffer, R15 their count, the end if none (for row `0`
  it is the prologue's tail, directives `0` to `11`, which reads them through RDI);
- the setup (`+5`): R12 eight bytes into the first chunk, R13 `free`;
- per chunk, the test of its capacity (`+13`), the call of `free` on its buffer (`+16`) and the
  jump on (`+18`); the move to the next (`+9`), the end after the last;
- the end (`+19`): the test of the chunks' `Vec`'s capacity and the call of `free` on its buffer
  (`+22`), on to the next row.

Last, from directive `150`, the bytecode counts' `Vec`: its capacity's test, the tail call of
`free` on its buffer (`153`) or the return (`160`).

`Facts C` collects what each block's run does, from the states below; `facts1` and `facts2` check
them for the two instances (`decide +kernel`: no native axiom on the end theorem's path).
-/

namespace ProverX64V3Clmul.Shim.Drop.Trace

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The drop's frame: five pushes (RBX at `8`, R12 to R15 above it), no locals. -/
abbrev tF : Fr := ⟨40, 0, [(.rbx, 8), (.r12, 16), (.r13, 24), (.r14, 32), (.r15, 40)]⟩

/-- A compiled `drop_glue::<Trace>`: its code, its entry's label and its local labels' names by
number. -/
structure TCode where
  code : List Directive
  entry : Label
  lbl : Nat → Label

/-- The `n` directives of `code` from `a`. -/
def sl (code : List Directive) (a n : Nat) : List Directive := (code.drop a).take n

/-- The first directive of row `j`'s 24. -/
abbrev rs (j : Nat) : Nat := 6 + 24 * j

/-- Row `j`'s offset in the trace. -/
abbrev ro (j : Nat) : Nat := 32 * j

/-- The entry: region 0 the frame, region 1 the 208 bytes of the trace the drop reads, at RDI. -/
def eS : SState := init [56, 208] [(.rsp, .ptr 0 ((tF.P + 8 : Nat) : Int)), (.rdi, .ptr 1 0)]

/-- The trace's blocks: region 1 the trace, at RBX, region 2 `free`'s GOT slot. -/
def tS : SState :=
  (init [56, 208, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] [] [(.label "free@GOTPCREL", 2, 0)]).withKnownBytes
    2 0 8 (.label "free")

/-- A chunk: region 1 its `Vec`'s 24 bytes, R12 eight bytes into them, R13 `free`. -/
def lS : SState := init [56, 24] [(.rsp, .ptr 0 8), (.r12, .ptr 1 8), (.r13, .label "free")]

/-- No region but the frame. -/
def nS : SState := init [56] [(.rsp, .ptr 0 8)]

/-- `b` runs from `S` to a state and an exit satisfying `p`. -/
def Runs (b : List Directive) (S : SState) (p : SState → Exit → Prop) : Prop :=
  ∃ S' x, exec b S = some (S', x) ∧ p S' x

instance (b : List Directive) (S : SState) (p : SState → Exit → Prop) [∀ S x, Decidable (p S x)] :
    Decidable (Runs b S p) :=
  match h : exec b S with
  | some (S', x) => decidable_of_iff (p S' x)
      ⟨fun hp ↦ ⟨S', x, h, hp⟩, fun ⟨_, _, h', hp⟩ ↦ by rw [h] at h'; cases h'; exact hp⟩
  | none => isFalse fun ⟨_, _, h', _⟩ ↦ by rw [h] at h'; cases h'

/-- The registers `rs` as in `S0`, which knows them. -/
abbrev Same (rs : List Reg64) (S0 S' : SState) : Prop := ∀ r ∈ rs, S'.reg r = S0.reg r ∧ (S0.reg r).isSome = true

/-- The test of the 8 bytes at `o` of region 1 against zero, by `testq x, x`. -/
abbrev tz (o : Nat) : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 1 o 8) (.load 1 o 8)) (.lit 0)

/-- The test of the 8 bytes at `o` of region 1 against zero, by `cmpq $0`. -/
abbrev cz (o : Nat) : SBool := .cmp .eq .W64 (.load 1 o 8) (.lit 0)

/-- The registers the chunks' loop keeps. -/
abbrev lRegs : List Reg64 := [.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15]

/-- **Row `j`'s blocks** (`0 < j` for the head). -/
def RowChk (C : TCode) (j : Nat) : Prop :=
  rs j + 24 ≤ C.code.length ∧
  C.code[rs j + 9]? = some (.label (C.lbl (4 + 7 * j))) ∧
  C.code[rs j + 13]? = some (.label (C.lbl (2 + 7 * j))) ∧
  C.code[rs j + 19]? = some (.label (C.lbl (5 + 7 * j))) ∧
  C.code[rs j + 24]? = some (.label (C.lbl (7 + 7 * j))) ∧
  (0 < j → Runs (sl C.code (rs j) 5) tS fun S' x ↦ x = .cond (tz (ro j + 16)) (C.lbl (5 + 7 * j)) ∧
    S'.mem = [] ∧ Same [.rsp, .rbx, .rbp] tS S' ∧ S'.reg .r14 = some (.load 1 (ro j + 8) 8) ∧
    S'.reg .r15 = some (.load 1 (ro j + 16) 8)) ∧
  Runs (sl C.code (rs j + 5) 3) tS (fun S' x ↦ x = .jump (C.lbl (2 + 7 * j)) ∧ S'.mem = [] ∧
    Same [.rsp, .rbx, .rbp, .r14, .r15] tS S' ∧ S'.reg .r12 = some (.bin .add .W64 (.reg .r14) (.lit 8)) ∧
    S'.reg .r13 = some (.label "free")) ∧
  Runs (sl C.code (rs j + 13) 3) lS (fun S' x ↦ x = .cond (cz 0) (C.lbl (4 + 7 * j)) ∧ S'.mem = [] ∧
    Same lRegs lS S') ∧
  Runs (sl C.code (rs j + 16) 2) lS (fun S' x ↦ x = .call "free" ∧ S'.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    S'.reg .rsp = some (.ptr 0 0) ∧ keeps lS S' = true ∧ S'.reg .rdi = some (.load 1 8 8)) ∧
  Runs (sl C.code (rs j + 18) 1) nS (fun S' x ↦ x = .jump (C.lbl (4 + 7 * j)) ∧ S'.mem = [] ∧
    Same lRegs nS S') ∧
  Runs (sl C.code (rs j + 9) 4) nS (fun S' x ↦
    x = .cond (.cmp .eq .W64 (.bin .sub .W64 (.reg .r15) (.lit 1)) (.lit 0)) (C.lbl (5 + 7 * j)) ∧
    S'.mem = [] ∧ Same [.rsp, .rbx, .rbp, .r13, .r14] nS S' ∧
    S'.reg .r15 = some (.bin .sub .W64 (.reg .r15) (.lit 1)) ∧
    S'.reg .r12 = some (.bin .add .W64 (.lit 24) (.reg .r12))) ∧
  Runs (sl C.code (rs j + 19) 3) tS (fun S' x ↦ x = .cond (cz (ro j)) (C.lbl (7 + 7 * j)) ∧ S'.mem = [] ∧
    Same [.rsp, .rbx, .rbp, .r14] tS S') ∧
  Runs (sl C.code (rs j + 22) 2) tS (fun S' x ↦ x = .call "free" ∧ S'.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    S'.reg .rsp = some (.ptr 0 0) ∧ keeps tS S' = true ∧ S'.reg .rdi = some (.reg .r14))

/-- **The prologue and the end.** -/
def EndChk (C : TCode) : Prop :=
  C.code.length = 167 ∧ C.code[0]? = some (.label C.entry) ∧ C.code[160]? = some (.label (C.lbl 43)) ∧
  Runs (sl C.code 0 11) eS (fun S' x ↦ x = .cond (tz 16) (C.lbl 5) ∧
    (∀ x ∈ tF.saved, ∀ j < 8, findWrite 0 (x.2 + j) S'.mem = some (.reg x.1, j)) ∧
    (∀ w ∈ S'.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ tF.P + 8) ∧ S'.reg .rsp = some (.ptr 0 8) ∧
    S'.reg .rbx = some (.ptr 1 0) ∧ S'.reg .rbp = some (.reg .rbp) ∧ S'.reg .r14 = some (.load 1 8 8) ∧
    S'.reg .r15 = some (.load 1 16 8)) ∧
  Runs (sl C.code 150 3) tS (fun S' x ↦ x = .cond (cz 192) (C.lbl 43) ∧ S'.mem = [] ∧
    Same [.rsp, .rbx, .rbp] tS S') ∧
  Runs (sl C.code 153 7) tS (fun S' x ↦ x = .jump "free" ∧ S'.mem = [] ∧
    S'.reg .rsp = some (.ptr 0 ((tF.P + 8 + 0 : Nat) : Int)) ∧
    (∀ x ∈ tF.saved, S'.reg x.1 = some (.load 0 x.2 8)) ∧ S'.reg .rbp = some (.reg .rbp) ∧
    S'.reg .rdi = some (.load 1 200 8)) ∧
  Runs (sl C.code 160 7) tS (fun S' x ↦ x = .ret (.load 0 (tF.P + 8) 8) ∧ S'.mem = [] ∧
    S'.reg .rsp = some (.ptr 0 ((tF.P + 8 + 8 : Nat) : Int)) ∧
    (∀ x ∈ tF.saved, S'.reg x.1 = some (.load 0 x.2 8)) ∧ S'.reg .rbp = some (.reg .rbp))

/-- **What the proof needs of a `TCode`**: its rows' blocks and its prologue's and end's. -/
def Facts (C : TCode) : Prop := (∀ j < 6, RowChk C j) ∧ EndChk C

set_option synthInstance.maxSize 1024 in
instance (C : TCode) (j : Nat) : Decidable (RowChk C j) := by unfold RowChk; infer_instance

set_option synthInstance.maxSize 1024 in
instance (C : TCode) : Decidable (EndChk C) := by unfold EndChk; infer_instance

instance (C : TCode) : Decidable (Facts C) := by unfold Facts; infer_instance

/-- `Execute.TraceTraceTrace`'s local labels `0` to `43`, as literals: `toString` of a number does not
reduce in the kernel from a module. -/
def lbls1 : List Label :=
  [".LTraceTraceTrace_0", ".LTraceTraceTrace_1", ".LTraceTraceTrace_2", ".LTraceTraceTrace_3",
   ".LTraceTraceTrace_4", ".LTraceTraceTrace_5", ".LTraceTraceTrace_6", ".LTraceTraceTrace_7",
   ".LTraceTraceTrace_8", ".LTraceTraceTrace_9", ".LTraceTraceTrace_10", ".LTraceTraceTrace_11",
   ".LTraceTraceTrace_12", ".LTraceTraceTrace_13", ".LTraceTraceTrace_14", ".LTraceTraceTrace_15",
   ".LTraceTraceTrace_16", ".LTraceTraceTrace_17", ".LTraceTraceTrace_18", ".LTraceTraceTrace_19",
   ".LTraceTraceTrace_20", ".LTraceTraceTrace_21", ".LTraceTraceTrace_22", ".LTraceTraceTrace_23",
   ".LTraceTraceTrace_24", ".LTraceTraceTrace_25", ".LTraceTraceTrace_26", ".LTraceTraceTrace_27",
   ".LTraceTraceTrace_28", ".LTraceTraceTrace_29", ".LTraceTraceTrace_30", ".LTraceTraceTrace_31",
   ".LTraceTraceTrace_32", ".LTraceTraceTrace_33", ".LTraceTraceTrace_34", ".LTraceTraceTrace_35",
   ".LTraceTraceTrace_36", ".LTraceTraceTrace_37", ".LTraceTraceTrace_38", ".LTraceTraceTrace_39",
   ".LTraceTraceTrace_40", ".LTraceTraceTrace_41", ".LTraceTraceTrace_42", ".LTraceTraceTrace_43"]

/-- `Execute.TraceTraceTrace2`'s local labels `0` to `43`, as literals. -/
def lbls2 : List Label :=
  [".LTraceTraceTrace2_0", ".LTraceTraceTrace2_1", ".LTraceTraceTrace2_2", ".LTraceTraceTrace2_3",
   ".LTraceTraceTrace2_4", ".LTraceTraceTrace2_5", ".LTraceTraceTrace2_6", ".LTraceTraceTrace2_7",
   ".LTraceTraceTrace2_8", ".LTraceTraceTrace2_9", ".LTraceTraceTrace2_10", ".LTraceTraceTrace2_11",
   ".LTraceTraceTrace2_12", ".LTraceTraceTrace2_13", ".LTraceTraceTrace2_14", ".LTraceTraceTrace2_15",
   ".LTraceTraceTrace2_16", ".LTraceTraceTrace2_17", ".LTraceTraceTrace2_18", ".LTraceTraceTrace2_19",
   ".LTraceTraceTrace2_20", ".LTraceTraceTrace2_21", ".LTraceTraceTrace2_22", ".LTraceTraceTrace2_23",
   ".LTraceTraceTrace2_24", ".LTraceTraceTrace2_25", ".LTraceTraceTrace2_26", ".LTraceTraceTrace2_27",
   ".LTraceTraceTrace2_28", ".LTraceTraceTrace2_29", ".LTraceTraceTrace2_30", ".LTraceTraceTrace2_31",
   ".LTraceTraceTrace2_32", ".LTraceTraceTrace2_33", ".LTraceTraceTrace2_34", ".LTraceTraceTrace2_35",
   ".LTraceTraceTrace2_36", ".LTraceTraceTrace2_37", ".LTraceTraceTrace2_38", ".LTraceTraceTrace2_39",
   ".LTraceTraceTrace2_40", ".LTraceTraceTrace2_41", ".LTraceTraceTrace2_42", ".LTraceTraceTrace2_43"]

/-- `drop_glue::<Trace>` as `Execute.TraceTraceTrace`. -/
def code1 : TCode where
  code := ProverX64V3Clmul.Execute.TraceTraceTrace.code
  entry := ProverX64V3Clmul.Execute.TraceTraceTrace.entryLabel
  lbl n := lbls1.getD n ""

/-- `drop_glue::<Trace>` as `Execute.TraceTraceTrace2`. -/
def code2 : TCode where
  code := ProverX64V3Clmul.Execute.TraceTraceTrace2.code
  entry := ProverX64V3Clmul.Execute.TraceTraceTrace2.entryLabel
  lbl n := lbls2.getD n ""

end

public section

theorem facts1 : Facts code1 := by decide +kernel

theorem facts2 : Facts code2 := by decide +kernel

end

end ProverX64V3Clmul.Shim.Drop.Trace
