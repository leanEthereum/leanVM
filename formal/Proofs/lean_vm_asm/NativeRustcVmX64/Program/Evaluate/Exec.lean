module

public import NativeRustcVmX64.Program.Steps
public import Bridge.NativeRustcVmX64.Code.Vm.ProgramEvaluate
public import Bridge.NativeRustcVmX64.Code.Vm.FieldEqKernelScaled.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EqEvalFnOfProgramEvaluate.Names
public import Bridge.NativeRustcVmX64.Code.Vm.ProgramBlockValue.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.ProgramEvaluate
public meta import NativeRustcVmX64.Program.Steps
public meta import NativeRustcVmX64.Transcript.Glue
public meta import Bridge.NativeRustcVmX64.Code.Vm.EqEvalFnOfProgramEvaluate.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.FieldEqKernelScaled.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.ProgramBlockValue.Names

/-!
# `evaluate`'s templates and blocks, checked by the kernel (x86-64)

Region `0` is the frame (the return address of a callee at `0`, spills from `16` to `64`,
product at `72`, a value's copy at `96`, `block_value`'s result at `120`, the high weight at
`152`, and the six saved registers from `176` to `216`). Region `1` is `out`, `2` is the length
word of the prepared program, `3` holds the stack argument, `4` is `low`, and `5` the `Scaled`.
Variables `19`, `20`, `21` are the three limbs of the running total.

Each block's run from its template to the next one's is checked here once (`JOk`, `COk`), with its
links; `sw_*`: the changes of template at a block's start.
-/

namespace NativeRustcVmX64.Program.Evaluate

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Ring NativeRustcVmX64.Vm.ProgramEvaluate
open NativeRustcVmX64.Transcript (after)

@[expose] public section

/-- The writable regions: `out`, `low`, the `Scaled`. -/
def wr (r : Nat) : Bool := r == 1 || r == 4 || r == 5

def pushW : List Write :=
  [⟨0, 216, 8, .var 0⟩, ⟨0, 208, 8, .var 1⟩, ⟨0, 200, 8, .var 2⟩, ⟨0, 192, 8, .var 3⟩,
    ⟨0, 184, 8, .var 4⟩, ⟨0, 176, 8, .var 5⟩]
def sz : List Nat := [232, 32, 8, 8, 196608, 50688]
def al : List (Sym × Nat × Int) := [(.var 13, 1, 0), (.var 8, 2, -32), (.ptr 0 232, 3, 0), (.var 12, 4, 0)]
def baseR : List (Reg64 × Sym) := [(.rdi, .var 13), (.rsi, .var 8), (.rdx, .var 9), (.rcx, .var 10), (.r8, .var 11), (.r9, .var 12)]
def bt (regs : List (Reg64 × Sym)) (ws : List Write) : SState :=
  tpl sz ((.rsp, .ptr 0 8) :: regs) (ws ++ pushW) [] al
def tE : SState := tpl sz ((.rsp, .ptr 0 224) :: baseR) [] [] al
def wO : Write := ⟨0, 16, 8, .var 13⟩
def wNn : Write := ⟨0, 24, 8, .var 9⟩
def wL : Write := ⟨0, 32, 8, .var 12⟩
def wH : Write := ⟨0, 48, 8, .var 16⟩
def wW : Write := ⟨0, 56, 8, .var 8⟩
def wS : Write := ⟨0, 64, 8, .var 15⟩
def w0 : List Write := [wNn, wL]
def w2 : List Write := [wO, wNn, wL]
def wAll : List Write := [wO, wNn, wL, wH, wW, wS]
def t1 : SState := bt baseR w0
def t2 : SState := bt [(.rdi, .var 13), (.rsi, .var 8), (.r14, .var 11), (.r13, .var 10)] w0
def rLow : List (Reg64 × Sym) := [(.r13, .var 10), (.r14, .var 11), (.rbp, .var 14), (.rbx, .var 8)]
def t3 : SState := bt ((.rax, .var 6) :: (.rdx, .var 7) :: rLow) w2
def t4 : SState := bt rLow (wS :: w2)
def rLoop (b : Nat) : List (Reg64 × Sym) := [(.r15, .ptr 0 128), (.r14, .var 17),
  (.r13, .var b), (.r12, .var 19), (.rbx, .var 20), (.rbp, .var 21)]
def t5 : SState := bt (rLoop 18) wAll
def t8 : SState := bt (rLoop 23) wAll
def t10 : SState := bt [(.r12, .var 19), (.rbx, .var 20), (.rbp, .var 21)] wAll
def t12 : SState := bt [(.rdi, .var 13)] []
def t13 : SState := bt [] [wO]
def t14 : SState := bt [] []

/-- At the entry, before its aliases. -/
def tE0 : SState := tpl sz ((.rsp, .ptr 0 224) :: baseR) []

end

set_option Elab.async false

/-- `b0`. -/
public theorem f_b0 :
    JOk 224 b0 tE t1 (Exit.cond (SBool.not (SBool.cmp (CmpOp.ult) (Width.W64) (Sym.var 11) (Sym.lit 64))) NativeRustcVmX64.Vm.ProgramEvaluate.label_1) sz wr
      [(10, Sym.var 10), (9, Sym.var 9), (8, Sym.var 8), (13, Sym.var 13), (11, Sym.var 11), (12, Sym.var 12)]
      [(9, Sym.var 9), (12, Sym.var 12), (0, Sym.reg (Reg64.rbp)), (1, Sym.reg (Reg64.r15)), (2, Sym.reg
        (Reg64.r14)), (3, Sym.reg (Reg64.r13)), (4, Sym.reg (Reg64.r12)), (5, Sym.reg (Reg64.rbx))] = true := by
  native_decide

/-- `b1`. -/
public theorem f_b1 :
    JOk 224 b1 t1 t2 (Exit.cond (SBool.not (SBool.cmp (CmpOp.eq) (Width.W64) (Sym.load 2 0 8) (Sym.bin (BinOp.shl) (Width.W64) (Sym.lit 1) (Sym.un (UnOp.trunc) (Width.W32) (Sym.var 11))))) NativeRustcVmX64.Vm.ProgramEvaluate.label_1) sz wr
      [(8, Sym.var 8), (13, Sym.var 13), (10, Sym.var 10), (11, Sym.var 11)]
      [(9, Sym.var 9), (12, Sym.var 12), (0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4,
        Sym.var 4), (5, Sym.var 5)] = true := by
  native_decide

/-- `b2`. -/
public theorem f_b2 :
    COk 224 NativeRustcVmX64.Vm.FieldEqKernelScaled.entryLabel b2 t2 t3 sz wr
      [(8, Sym.var 8), (14, Sym.ite (SBool.cmp (CmpOp.ult) (Width.W64) (Sym.var 11) (Sym.lit 13)) (Sym.var 11)
        (Sym.lit 13)), (10, Sym.var 10), (11, Sym.var 11)]
      [(13, Sym.var 13), (9, Sym.var 9), (12, Sym.var 12), (0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3,
        Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  native_decide

/-- `b3`. -/
public theorem f_b3 :
    JOk 224 b3 t3 t4 (Exit.cond (SBool.cmp (CmpOp.eq) (Width.W8) (Sym.bin (BinOp.and) (Width.W8) (Sym.var 6) (Sym.lit 1)) (Sym.lit 0)) NativeRustcVmX64.Vm.ProgramEvaluate.label_5) sz wr
      [(8, Sym.var 8), (14, Sym.var 14), (10, Sym.var 10), (11, Sym.var 11)]
      [(15, Sym.var 7), (13, Sym.var 13), (9, Sym.var 9), (12, Sym.var 12), (0, Sym.var 0), (1, Sym.var 1), (2,
        Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  native_decide

/-- `b4`. -/
public theorem f_b4 :
    JOk 224 b4 t4 t5 (Exit.fall) sz wr
      [(20, Sym.lit 0), (21, Sym.lit 0), (19, Sym.lit 0), (18, Sym.lit 0), (17, Sym.bin (BinOp.sub) (Width.W64)
        (Sym.var 11) (Sym.var 14))]
      [(13, Sym.var 13), (9, Sym.var 9), (12, Sym.var 12), (16, Sym.bin (BinOp.add) (Width.W64) (Sym.var 10)
        (Sym.bin (BinOp.mul) (Width.W64) (Sym.un (UnOp.trunc) (Width.W32) (Sym.bin (BinOp.add) (Width.W64)
        (Sym.var 14) (Sym.bin (BinOp.mul) (Width.W64) (Sym.var 14) (Sym.lit 2)))) (Sym.lit 8))), (8, Sym.var 8),
        (15, Sym.var 15), (0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5,
        Sym.var 5)] = true := by
  native_decide

/-- `b5`. -/
public theorem f_b5 :
    COk 224 NativeRustcVmX64.Vm.EqEvalFnOfProgramEvaluate.entryLabel b5 t5 t5 sz wr
      [(20, Sym.var 20), (21, Sym.var 21), (19, Sym.var 19), (18, Sym.var 18), (17, Sym.var 17)]
      [(13, Sym.var 13), (9, Sym.var 9), (12, Sym.var 12), (16, Sym.var 16), (8, Sym.var 8), (15, Sym.var 15), (0,
        Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  native_decide

/-- `b6`. -/
public theorem f_b6 :
    COk 224 NativeRustcVmX64.Vm.ProgramBlockValue.entryLabel b6 t5 t5 sz wr
      [(20, Sym.var 20), (21, Sym.var 21), (19, Sym.var 19), (18, Sym.var 18), (17, Sym.var 17)]
      [(13, Sym.var 13), (9, Sym.var 9), (12, Sym.var 12), (16, Sym.var 16), (8, Sym.var 8), (15, Sym.var 15), (0,
        Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  native_decide

/-- `b7`. -/
public theorem f_b7 :
    JOk 224 b7 t5 t5 (Exit.cond (SBool.cmp (CmpOp.eq) (Width.W8) (Sym.load 0 120 1) (Sym.lit 0)) NativeRustcVmX64.Vm.ProgramEvaluate.label_5) sz wr
      [(20, Sym.var 20), (21, Sym.var 21), (19, Sym.var 19), (18, Sym.var 18), (17, Sym.var 17)]
      [(13, Sym.var 13), (9, Sym.var 9), (12, Sym.var 12), (16, Sym.var 16), (8, Sym.var 8), (15, Sym.var 15), (0,
        Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  native_decide

/-- `b8`. -/
public theorem f_b8 :
    COk 224 NativeRustcVmX64.Vm.EWMul.entryLabel b8 t5 t8 sz wr
      [(20, Sym.var 20), (21, Sym.var 21), (19, Sym.var 19), (23, Sym.bin (BinOp.add) (Width.W64) (Sym.var 18)
        (Sym.lit 1)), (17, Sym.var 17)]
      [(13, Sym.var 13), (9, Sym.var 9), (12, Sym.var 12), (16, Sym.var 16), (8, Sym.var 8), (15, Sym.var 15), (0,
        Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  native_decide

/-- `b9`. -/
public theorem f_b9 :
    JOk 224 b9 t8 t5 (Exit.cond (SBool.cmp (CmpOp.eq) (Width.W64) (Sym.bin (BinOp.and) (Width.W64) (Sym.bin (BinOp.shr) (Width.W64) (Sym.var 23) (Sym.un (UnOp.trunc) (Width.W32) (Sym.var 17))) (Sym.bin (BinOp.shr) (Width.W64) (Sym.var 23) (Sym.un (UnOp.trunc) (Width.W32) (Sym.var 17)))) (Sym.lit 0)) NativeRustcVmX64.Vm.ProgramEvaluate.label_7) sz wr
      [(20, Sym.bin (BinOp.xor) (Width.W64) (Sym.var 20) (Sym.load 0 80 8)), (21, Sym.bin (BinOp.xor) (Width.W64)
        (Sym.var 21) (Sym.load 0 88 8)), (19, Sym.bin (BinOp.xor) (Width.W64) (Sym.var 19) (Sym.load 0 72 8)),
        (18, Sym.var 23), (17, Sym.var 17)]
      [(13, Sym.var 13), (9, Sym.var 9), (12, Sym.var 12), (16, Sym.var 16), (8, Sym.var 8), (15, Sym.var 15), (0,
        Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  native_decide

/-- `b10`. -/
public theorem f_b10 :
    JOk 224 b10 t10 t10 (Exit.cond (SBool.not (SBool.cmp (CmpOp.eq) (Width.W64) (Sym.load 0 40 8) (Sym.var 9))) NativeRustcVmX64.Vm.ProgramEvaluate.label_5) sz wr
      [(20, Sym.var 20), (21, Sym.var 21), (19, Sym.var 19)]
      [(13, Sym.var 13), (9, Sym.var 9), (12, Sym.var 12), (16, Sym.var 16), (8, Sym.var 8), (15, Sym.var 15), (0,
        Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  native_decide

/-- `b11`. -/
public theorem f_b11 :
    JOk 224 b11 t10 t14 (Exit.jump NativeRustcVmX64.Vm.ProgramEvaluate.label_2) sz wr
      []
      [(0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  native_decide

/-- `b12`. -/
public theorem f_b12 :
    JOk 224 b12 t12 t14 (Exit.jump NativeRustcVmX64.Vm.ProgramEvaluate.label_2) sz wr
      []
      [(0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  native_decide

/-- `b13`. -/
public theorem f_b13 :
    JOk 224 b13 t13 t14 (Exit.fall) sz wr
      []
      [(0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  native_decide

public theorem sw_tE0_tE : SwOk tE0 tE = true := by native_decide
public theorem sw_t1_t12 : SwOk t1 t12 = true := by native_decide
public theorem sw_t2_t12 : SwOk t2 t12 = true := by native_decide
public theorem sw_t4_t13 : SwOk t4 t13 = true := by native_decide
public theorem sw_t5_t13 : SwOk t5 t13 = true := by native_decide
public theorem sw_t5_t10 : SwOk t5 t10 = true := by native_decide
public theorem sw_t10_t13 : SwOk t10 t13 = true := by native_decide


/-- `b11`, `b12`, `b13`'s stores into `out`: `some` total, `none`, `none`. -/
public theorem f_outW :
    (∀ i < 8, findWrite 1 i (after b11 t10).mem = some (.lit 1, i) ∧
      findWrite 1 (8 + i) (after b11 t10).mem = some (.var 19, i) ∧
      findWrite 1 (16 + i) (after b11 t10).mem = some (.var 20, i) ∧
      findWrite 1 (24 + i) (after b11 t10).mem = some (.var 21, i)) ∧
    (∀ i < 8, findWrite 1 i (after b12 t12).mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 1 i (after b13 t13).mem = some (.lit 0, i)) := by
  native_decide

/-- `b14`, the epilogue: the pushed registers restored, the return. -/
public theorem f_b14 :
    exec b14 t14 = some (after b14 t14, .ret (.load 0 224 8)) ∧
    (after b14 t14).mem.all (writeOk 224 sz wr) = true ∧
    (after b14 t14).reg .rsp = some (.ptr 0 232) ∧
    (after b14 t14).reg .rbx = some (.var 5) ∧ (after b14 t14).reg .rbp = some (.var 0) ∧
    (after b14 t14).reg .r12 = some (.var 4) ∧ (after b14 t14).reg .r13 = some (.var 3) ∧
    (after b14 t14).reg .r14 = some (.var 2) ∧ (after b14 t14).reg .r15 = some (.var 1) ∧
    (after b14 t14).mem.all (fun w ↦ w.r != 1) = true := by
  native_decide


/-! The calls' arguments and results. -/

public theorem a_b2 :
    (after b2 t2).reg .rdi = some (.var 10) ∧
    (after b2 t2).reg .rsi = some (.ite (.cmp .ult .W64 (.var 11) (.lit 13)) (.var 11) (.lit 13)) ∧
    (after b2 t2).reg .rdx = some (.var 12) ∧ (after b2 t2).reg .rcx = some (.load 3 0 8) ∧
    t3.reg .rax = some (.var 6) ∧ t3.reg .rdx = some (.var 7) := by
  native_decide

public theorem a_b5 :
    (after b5 t5).reg .rdi = some (.ptr 0 152) ∧ (after b5 t5).reg .rsi = some (.var 17) ∧
    (after b5 t5).reg .rdx = some (.var 18) ∧ (after b5 t5).reg .rcx = some (.var 16) ∧
    (after b5 t5).reg .r8 = some (.var 17) := by
  native_decide

public theorem a_b6 :
    (after b6 t5).reg .rdi = some (.ptr 0 120) ∧ (after b6 t5).reg .rsi = some (.var 8) ∧
    (after b6 t5).reg .rdx = some (.var 9) ∧ (after b6 t5).reg .rcx = some (.ptr 0 40) ∧
    (after b6 t5).reg .r8 = some (.var 12) ∧ (after b6 t5).reg .r9 = some (.var 15) := by
  native_decide

public theorem a_b8 :
    (after b8 t5).reg .rdi = some (.ptr 0 72) ∧ (after b8 t5).reg .rsi = some (.ptr 0 152) ∧
    (after b8 t5).reg .rdx = some (.ptr 0 96) := by
  native_decide

/-- The stores that copy `block_value`'s three limbs to `EW::mul`'s right operand. -/
public theorem copy_b8 : ∀ i < 8,
    findWrite 0 (96 + i) (after b8 t5).mem = some (.load 0 128 8, i) ∧
    findWrite 0 (104 + i) (after b8 t5).mem = some (.load 0 136 8, i) ∧
    findWrite 0 (112 + i) (after b8 t5).mem = some (.load 0 144 8, i) := by
  native_decide

/-- Blocks whose writes miss the cursor at `40`, product at `72`, result at `120` and weight at
`152`, as well as `low`. The right operand at `96` can be overwritten by `b8`. -/
@[expose] public def missK (S : SState) : Bool :=
  S.mem.all fun w ↦ w.r == 0 && (decide (w.off + w.n ≤ 40) || decide (48 ≤ w.off)) &&
    (decide (w.off + w.n ≤ 72) || decide (96 ≤ w.off)) &&
    (decide (w.off + w.n ≤ 120) || decide (176 ≤ w.off))

public theorem m_b3 : missK (after b3 t3) = true := by native_decide
public theorem m_b4 : (after b4 t4).mem.all (fun w ↦ w.r == 0) = true ∧
    ∀ i < 8, findWrite 0 (40 + i) (after b4 t4).mem = some (.lit 5, i) := by native_decide
public theorem m_b5 : missK (after b5 t5) = true := by native_decide
public theorem m_b6 : missK (after b6 t5) = true := by native_decide
public theorem m_b7 : missK (after b7 t5) = true := by native_decide
public theorem m_b8 : missK (after b8 t5) = true := by native_decide
public theorem m_b9 : missK (after b9 t8) = true := by native_decide

end NativeRustcVmX64.Program.Evaluate
