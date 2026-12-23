module

public import ProverX64V3Clmul.Shim.Drop.Run
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowSetRowSet

/-!
# `drop_glue::<RowSet>`'s blocks, run by the symbolic executor (x86-64)

`core::ptr::drop_glue::<cpu::trace::RowSet>`, ingested as `Execute.TraceRowSetRowSet`. It pushes
RBX and R12 to R15 (`tF`), keeps the `RowSet` in RBX, and drops its six `Rows` (row `j` at byte
`32 j`, a `Vec<Vec<T>>` first) in turn, each by the same 24 directives from `rs j`:

- the head (`rs j` to `+5`): R14 the chunks' buffer, R15 their count, the end if none (for row `0`
  it is the prologue's tail, directives `0` to `11`, which reads them through RDI);
- the setup (`+5`): R12 eight bytes into the first chunk, R13 `free`;
- per chunk, the test of its capacity (`+13`), the call of `free` on its buffer (`+16`) and the
  jump on (`+18`); the move to the next (`+9`), the end after the last;
- the end (`+19`): the test of the chunks' `Vec`'s capacity, then (rows `0` to `4`) the call of
  `free` on its buffer (`+22`), on to the next row at `nx j`.

Row `5`'s end tail-calls `free` on its buffer (`148`) or returns (`155`, at `nx 5`).

The layout, from the assembly of `.Lfunc_begin486`: row `j`'s chunks' `Vec` is `(cap, ptr, len)` at
`32 j` (`movq 8(%rdi), %r14`, `movq 16(%rdi), %r15`, `cmpq $0, (%rbx)`; row `1`'s `40(%rbx)`,
`48(%rbx)`, `32(%rbx)`, and so on to `160`, `168`, `176`); each chunk a `Vec` of 24 bytes
(`addq $24, %r12`), its capacity at `0` and buffer at `8` (`leaq 8(%r14), %r12`, `cmpq $0, -8(%r12)`,
`movq (%r12), %rdi`). The `RowSet` is 184 bytes, as `RowSetDropSpec` reads it.

`rows`, `outers` and `ends` check what each block's run does, by the kernel.
-/

namespace ProverX64V3Clmul.DropGlue.RowSet

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Shim.Drop
open ProverX64V3Clmul.Execute.TraceRowSetRowSet (entryLabel label_2 label_4 label_5 label_7 label_9 label_11
  label_12 label_14 label_16 label_18 label_19 label_21 label_23 label_25 label_26 label_28 label_30 label_32
  label_33 label_35 label_37 label_39 label_40 label_41)

@[expose] public section

/-- The drop's frame: five pushes (RBX at `8`, R12 to R15 above it), no locals. -/
abbrev tF : Fr := ⟨40, 0, [(.rbx, 8), (.r12, 16), (.r13, 24), (.r14, 32), (.r15, 40)]⟩

/-- Row `j`'s labels, from the ingested names: its chunks' test (`lTest`), the move to the next chunk
(`lMove`), its end (`lEnd`), and where its end goes on (`nx`), row `j + 1`'s head or, after row `5`, the
return (`.LBB486_2`, `_4`, `_5`, `_7` for row `0`, seven apart after). -/
def labs : Nat → Label × Label × Label × Label
  | 0 => (label_2, label_4, label_5, label_7)
  | 1 => (label_9, label_11, label_12, label_14)
  | 2 => (label_16, label_18, label_19, label_21)
  | 3 => (label_23, label_25, label_26, label_28)
  | 4 => (label_30, label_32, label_33, label_35)
  | _ => (label_37, label_39, label_40, label_41)

/-- Row `j`'s chunks' test. -/
abbrev lTest (j : Nat) : Label := (labs j).1

/-- Row `j`'s move to the next chunk. -/
abbrev lMove (j : Nat) : Label := (labs j).2.1

/-- Row `j`'s end. -/
abbrev lEnd (j : Nat) : Label := (labs j).2.2.1

/-- Where row `j`'s end goes on to. -/
abbrev nx (j : Nat) : Label := (labs j).2.2.2

/-- The function's code. -/
abbrev rsCode : List Directive := ProverX64V3Clmul.Execute.TraceRowSetRowSet.code

/-- The `n` directives of the code from `a`. -/
def sl (a n : Nat) : List Directive := (rsCode.drop a).take n

/-- The first directive of row `j`'s 24. -/
abbrev rs (j : Nat) : Nat := 6 + 24 * j

/-- Row `j`'s offset in the `RowSet`. -/
abbrev ro (j : Nat) : Nat := 32 * j

/-- The entry: region 0 the frame, region 1 the `RowSet`, at RDI. -/
def eS : SState := init [56, 184] [(.rsp, .ptr 0 ((tF.P + 8 : Nat) : Int)), (.rdi, .ptr 1 0)]

/-- The `RowSet`'s blocks: region 1 the `RowSet`, at RBX, region 2 `free`'s GOT slot. -/
def tS : SState :=
  (init [56, 184, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] [] [(.label "free@GOTPCREL", 2, 0)]).withKnownBytes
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

/-- **Row `j`'s blocks** (`0 < j` for the head) to its end's test. -/
abbrev RowChk (j : Nat) : Prop :=
  rs j + 24 ≤ rsCode.length ∧
  rsCode[rs j + 9]? = some (.label (lMove j)) ∧
  rsCode[rs j + 13]? = some (.label (lTest j)) ∧
  rsCode[rs j + 19]? = some (.label (lEnd j)) ∧
  (0 < j → Runs (sl (rs j) 5) tS fun S' x ↦ x = .cond (tz (ro j + 16)) (lEnd j) ∧
    S'.mem = [] ∧ Same [.rsp, .rbx, .rbp] tS S' ∧ S'.reg .r14 = some (.load 1 (ro j + 8) 8) ∧
    S'.reg .r15 = some (.load 1 (ro j + 16) 8)) ∧
  Runs (sl (rs j + 5) 3) tS (fun S' x ↦ x = .jump (lTest j) ∧ S'.mem = [] ∧
    Same [.rsp, .rbx, .rbp, .r14, .r15] tS S' ∧ S'.reg .r12 = some (.bin .add .W64 (.reg .r14) (.lit 8)) ∧
    S'.reg .r13 = some (.label "free")) ∧
  Runs (sl (rs j + 13) 3) lS (fun S' x ↦ x = .cond (cz 0) (lMove j) ∧ S'.mem = [] ∧
    Same lRegs lS S') ∧
  Runs (sl (rs j + 16) 2) lS (fun S' x ↦ x = .call "free" ∧ S'.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    S'.reg .rsp = some (.ptr 0 0) ∧ keeps lS S' = true ∧ S'.reg .rdi = some (.load 1 8 8)) ∧
  Runs (sl (rs j + 18) 1) nS (fun S' x ↦ x = .jump (lMove j) ∧ S'.mem = [] ∧
    Same lRegs nS S') ∧
  Runs (sl (rs j + 9) 4) nS (fun S' x ↦
    x = .cond (.cmp .eq .W64 (.bin .sub .W64 (.reg .r15) (.lit 1)) (.lit 0)) (lEnd j) ∧
    S'.mem = [] ∧ Same [.rsp, .rbx, .rbp, .r13, .r14] nS S' ∧
    S'.reg .r15 = some (.bin .sub .W64 (.reg .r15) (.lit 1)) ∧
    S'.reg .r12 = some (.bin .add .W64 (.lit 24) (.reg .r12))) ∧
  Runs (sl (rs j + 19) 3) tS (fun S' x ↦ x = .cond (cz (ro j)) (nx j) ∧ S'.mem = [] ∧
    Same [.rsp, .rbx, .rbp, .r14] tS S')

/-- **Row `j`'s end's call** (`j < 5`), on to the next row's head. -/
abbrev OuterChk (j : Nat) : Prop :=
  rsCode[rs j + 24]? = some (.label (nx j)) ∧
  Runs (sl (rs j + 22) 2) tS (fun S' x ↦ x = .call "free" ∧ S'.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    S'.reg .rsp = some (.ptr 0 0) ∧ keeps tS S' = true ∧ S'.reg .rdi = some (.reg .r14))

/-- **The prologue and the end.** -/
abbrev EndChk : Prop :=
  rsCode.length = 162 ∧ rsCode[0]? = some (.label entryLabel) ∧ rsCode[155]? = some (.label (nx 5)) ∧
  Runs (sl 0 11) eS (fun S' x ↦ x = .cond (tz 16) (lEnd 0) ∧
    (∀ x ∈ tF.saved, ∀ j < 8, findWrite 0 (x.2 + j) S'.mem = some (.reg x.1, j)) ∧
    (∀ w ∈ S'.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ tF.P + 8) ∧ S'.reg .rsp = some (.ptr 0 8) ∧
    S'.reg .rbx = some (.ptr 1 0) ∧ S'.reg .rbp = some (.reg .rbp) ∧ S'.reg .r14 = some (.load 1 8 8) ∧
    S'.reg .r15 = some (.load 1 16 8)) ∧
  Runs (sl 148 7) tS (fun S' x ↦ x = .jump "free" ∧ S'.mem = [] ∧
    S'.reg .rsp = some (.ptr 0 ((tF.P + 8 + 0 : Nat) : Int)) ∧
    (∀ x ∈ tF.saved, S'.reg x.1 = some (.load 0 x.2 8)) ∧ S'.reg .rbp = some (.reg .rbp) ∧
    S'.reg .rdi = some (.reg .r14)) ∧
  Runs (sl 155 7) tS (fun S' x ↦ x = .ret (.load 0 (tF.P + 8) 8) ∧ S'.mem = [] ∧
    S'.reg .rsp = some (.ptr 0 ((tF.P + 8 + 8 : Nat) : Int)) ∧
    (∀ x ∈ tF.saved, S'.reg x.1 = some (.load 0 x.2 8)) ∧ S'.reg .rbp = some (.reg .rbp))

end

public section

theorem row0 : RowChk 0 := by and_intros <;> decide +kernel
theorem row1 : RowChk 1 := by and_intros <;> decide +kernel
theorem row2 : RowChk 2 := by and_intros <;> decide +kernel
theorem row3 : RowChk 3 := by and_intros <;> decide +kernel
theorem row4 : RowChk 4 := by and_intros <;> decide +kernel
theorem row5 : RowChk 5 := by and_intros <;> decide +kernel

theorem outer0 : OuterChk 0 := by decide +kernel
theorem outer1 : OuterChk 1 := by decide +kernel
theorem outer2 : OuterChk 2 := by decide +kernel
theorem outer3 : OuterChk 3 := by decide +kernel
theorem outer4 : OuterChk 4 := by decide +kernel

theorem ends : EndChk := by and_intros <;> decide +kernel

theorem rows : ∀ j < 6, RowChk j
  | 0, _ => row0 | 1, _ => row1 | 2, _ => row2 | 3, _ => row3 | 4, _ => row4 | 5, _ => row5 | _ + 6, h => absurd h (by omega)

theorem outers : ∀ j < 5, OuterChk j
  | 0, _ => outer0 | 1, _ => outer1 | 2, _ => outer2 | 3, _ => outer3 | 4, _ => outer4 | _ + 5, h => absurd h (by omega)

end

end ProverX64V3Clmul.DropGlue.RowSet
