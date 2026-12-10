module

public import NativeRustcVmX64.Program.Steps
public import NativeRustcVmX64.Code.Vm.ProgramEvaluate
public import NativeRustcVmX64.Code.Vm.FieldEqKernelScaled.Names
public import NativeRustcVmX64.Code.Vm.EqEvalFnOfProgramEvaluate.Names
public import NativeRustcVmX64.Code.Vm.ProgramBlockValue.Names
public import NativeRustcVmX64.Code.Vm.EWMul.Names

/-!
# `evaluate`'s templates and blocks, checked by the kernel (x86-64)

Region `0` the 144-byte frame (the six pushes from `96`; the spills: `out` at `16`, the words'
count at `24`, `low` at `32`, the cursor at `40`, the high point at `48`, the words at `56`, `low`'s
length at `64`, `block_value`'s result at `72`; a callee's return address at `0`) and the return
address; region `1` `out`, `2` the words' word `4`, `3` the stack word (the `Scaled`'s address),
`4` `low`, `5` the `Scaled`. The variables: `0` to `5` the pushed registers, `6`, `7` a callee's
RAX, RDX, `8` the words' address, `9` their count, `10` the point's, `11` its length, `12` `low`'s
address, `13` `out`'s, `14` the low coordinates' count, `15` `low`'s length, `16` the high point's
address, `17` its length, `18` the block, `19`, `20` the total's limbs, `21`, `22` the weight's,
`23` the next block.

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
  [⟨0, 136, 8, .var 0⟩, ⟨0, 128, 8, .var 1⟩, ⟨0, 120, 8, .var 2⟩, ⟨0, 112, 8, .var 3⟩,
    ⟨0, 104, 8, .var 4⟩, ⟨0, 96, 8, .var 5⟩]
def sz : List Nat := [152, 24, 8, 8, 262144, 22528]
def al : List (Sym × Nat × Int) := [(.var 13, 1, 0), (.var 8, 2, -32), (.ptr 0 152, 3, 0), (.var 12, 4, 0)]
def baseR : List (Reg64 × Sym) := [(.rdi, .var 13), (.rsi, .var 8), (.rdx, .var 9), (.rcx, .var 10), (.r8, .var 11), (.r9, .var 12)]
def bt (regs : List (Reg64 × Sym)) (ws : List Write) : SState :=
  tpl sz ((.rsp, .ptr 0 8) :: regs) (ws ++ pushW) [] al
def tE : SState := tpl sz ((.rsp, .ptr 0 144) :: baseR) [] [] al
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
def t2 : SState := bt [(.rdi, .var 13), (.rsi, .var 8), (.r15, .var 11), (.rbx, .var 10)] w0
def t3 : SState := bt [(.rax, .var 6), (.rdx, .var 7), (.rbx, .var 10), (.r15, .var 11), (.rbp, .var 14), (.r14, .var 8)] w2
def t4 : SState := bt [(.rdx, .var 15), (.rbx, .var 10), (.r15, .var 11), (.rbp, .var 14), (.r14, .var 8)] (wS :: w2)
def t5 : SState := bt [(.rbx, .var 16), (.r15, .var 17), (.rbp, .var 18), (.r13, .var 19), (.r12, .var 20)] wAll
def t6 : SState := bt [(.rax, .var 6), (.rdx, .var 7), (.r14, .var 17), (.rbp, .var 18), (.r13, .var 19), (.r12, .var 20)] wAll
def t7 : SState := bt [(.r15, .var 21), (.rbx, .var 22), (.r14, .var 17), (.rbp, .var 18), (.r13, .var 19), (.r12, .var 20)] wAll
def t8 : SState := bt [(.rax, .var 6), (.rdx, .var 7), (.r14, .var 17), (.rbp, .var 23), (.r13, .var 19), (.r12, .var 20)] wAll
def t10 : SState := bt [(.r13, .var 19), (.r12, .var 20)] wAll
def t12 : SState := bt [(.rdi, .var 13)] []
def t13 : SState := bt [] [wO]
def t14 : SState := bt [] []
def t1f : SState := bt [(.rdi, .var 13)] []

/-- At the entry, before its aliases. -/
def tE0 : SState := tpl sz ((.rsp, .ptr 0 144) :: baseR) []

end

set_option Elab.async false

/-- `b0`. -/
public theorem f_b0 :
    JOk 144 b0 tE t1 (Exit.cond (SBool.not (SBool.cmp (CmpOp.ult) (Width.W64) (Sym.var 11) (Sym.lit 64))) NativeRustcVmX64.Vm.ProgramEvaluate.label_1) sz wr
      [(10, Sym.var 10), (9, Sym.var 9), (8, Sym.var 8), (13, Sym.var 13), (11, Sym.var 11), (12, Sym.var 12)]
      [(9, Sym.var 9), (12, Sym.var 12), (0, Sym.reg (Reg64.rbp)), (1, Sym.reg (Reg64.r15)), (2, Sym.reg (Reg64.r14)), (3, Sym.reg (Reg64.r13)), (4, Sym.reg (Reg64.r12)), (5, Sym.reg (Reg64.rbx))] = true := by
  decide +kernel

/-- `b1`. -/
public theorem f_b1 :
    JOk 144 b1 t1 t2 (Exit.cond (SBool.not (SBool.cmp (CmpOp.eq) (Width.W64) (Sym.load 2 0 8) (Sym.bin (BinOp.shl) (Width.W64) (Sym.lit 1) (Sym.un (UnOp.trunc) (Width.W32) (Sym.var 11))))) NativeRustcVmX64.Vm.ProgramEvaluate.label_1) sz wr
      [(10, Sym.var 10), (8, Sym.var 8), (13, Sym.var 13), (11, Sym.var 11)]
      [(9, Sym.var 9), (12, Sym.var 12), (0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b2`. -/
public theorem f_b2 :
    COk 144 NativeRustcVmX64.Vm.FieldEqKernelScaled.entryLabel b2 t2 t3 sz wr
      [(10, Sym.var 10), (14, Sym.ite (SBool.cmp (CmpOp.ult) (Width.W64) (Sym.var 11) (Sym.lit 14)) (Sym.var 11) (Sym.lit 14)), (8, Sym.var 8), (11, Sym.var 11)]
      [(13, Sym.var 13), (9, Sym.var 9), (12, Sym.var 12), (0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b3`. -/
public theorem f_b3 :
    JOk 144 b3 t3 t4 (Exit.cond (SBool.cmp (CmpOp.eq) (Width.W8) (Sym.bin (BinOp.and) (Width.W8) (Sym.var 6) (Sym.lit 1)) (Sym.lit 0)) NativeRustcVmX64.Vm.ProgramEvaluate.label_5) sz wr
      [(10, Sym.var 10), (15, Sym.var 7), (14, Sym.var 14), (8, Sym.var 8), (11, Sym.var 11)]
      [(15, Sym.var 7), (13, Sym.var 13), (9, Sym.var 9), (12, Sym.var 12), (0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b4`. -/
public theorem f_b4 :
    JOk 144 b4 t4 t5 (Exit.fall) sz wr
      [(16, Sym.bin (BinOp.add) (Width.W64) (Sym.bin (BinOp.shl) (Width.W32) (Sym.un (UnOp.trunc) (Width.W32) (Sym.var 14)) (Sym.lit 4)) (Sym.var 10)), (18, Sym.lit 0), (20, Sym.lit 0), (19, Sym.lit 0), (17, Sym.bin (BinOp.sub) (Width.W64) (Sym.var 11) (Sym.var 14))]
      [(13, Sym.var 13), (9, Sym.var 9), (12, Sym.var 12), (16, Sym.bin (BinOp.add) (Width.W64) (Sym.bin (BinOp.shl) (Width.W32) (Sym.un (UnOp.trunc) (Width.W32) (Sym.var 14)) (Sym.lit 4)) (Sym.var 10)), (8, Sym.var 8), (15, Sym.var 15), (0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b5`. -/
public theorem f_b5 :
    COk 144 NativeRustcVmX64.Vm.EqEvalFnOfProgramEvaluate.entryLabel b5 t5 t6 sz wr
      [(18, Sym.var 18), (20, Sym.var 20), (19, Sym.var 19), (17, Sym.var 17)]
      [(13, Sym.var 13), (9, Sym.var 9), (12, Sym.var 12), (16, Sym.var 16), (8, Sym.var 8), (15, Sym.var 15), (0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b6`. -/
public theorem f_b6 :
    COk 144 NativeRustcVmX64.Vm.ProgramBlockValue.entryLabel b6 t6 t7 sz wr
      [(22, Sym.var 7), (18, Sym.var 18), (20, Sym.var 20), (19, Sym.var 19), (17, Sym.var 17), (21, Sym.var 6)]
      [(13, Sym.var 13), (9, Sym.var 9), (12, Sym.var 12), (16, Sym.var 16), (8, Sym.var 8), (15, Sym.var 15), (0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b7`. -/
public theorem f_b7 :
    JOk 144 b7 t7 t7 (Exit.cond (SBool.cmp (CmpOp.eq) (Width.W8) (Sym.load 0 72 1) (Sym.lit 0)) NativeRustcVmX64.Vm.ProgramEvaluate.label_5) sz wr
      [(22, Sym.var 22), (18, Sym.var 18), (20, Sym.var 20), (19, Sym.var 19), (17, Sym.var 17), (21, Sym.var 21)]
      [(13, Sym.var 13), (9, Sym.var 9), (12, Sym.var 12), (16, Sym.var 16), (8, Sym.var 8), (15, Sym.var 15), (0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b8`. -/
public theorem f_b8 :
    COk 144 NativeRustcVmX64.Vm.EWMul.entryLabel b8 t7 t8 sz wr
      [(23, Sym.bin (BinOp.add) (Width.W64) (Sym.var 18) (Sym.lit 1)), (20, Sym.var 20), (19, Sym.var 19), (17, Sym.var 17)]
      [(13, Sym.var 13), (9, Sym.var 9), (12, Sym.var 12), (16, Sym.var 16), (8, Sym.var 8), (15, Sym.var 15), (0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b9`. -/
public theorem f_b9 :
    JOk 144 b9 t8 t5 (Exit.cond (SBool.cmp (CmpOp.eq) (Width.W64) (Sym.bin (BinOp.and) (Width.W64) (Sym.bin (BinOp.shr) (Width.W64) (Sym.var 23) (Sym.un (UnOp.trunc) (Width.W32) (Sym.var 17))) (Sym.bin (BinOp.shr) (Width.W64) (Sym.var 23) (Sym.un (UnOp.trunc) (Width.W32) (Sym.var 17)))) (Sym.lit 0)) NativeRustcVmX64.Vm.ProgramEvaluate.label_7) sz wr
      [(16, Sym.var 16), (18, Sym.var 23), (20, Sym.bin (BinOp.xor) (Width.W64) (Sym.var 20) (Sym.var 7)), (19, Sym.bin (BinOp.xor) (Width.W64) (Sym.var 19) (Sym.var 6)), (17, Sym.var 17)]
      [(13, Sym.var 13), (9, Sym.var 9), (12, Sym.var 12), (16, Sym.var 16), (8, Sym.var 8), (15, Sym.var 15), (0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b10`. -/
public theorem f_b10 :
    JOk 144 b10 t10 t10 (Exit.cond (SBool.not (SBool.cmp (CmpOp.eq) (Width.W64) (Sym.load 0 40 8) (Sym.var 9))) NativeRustcVmX64.Vm.ProgramEvaluate.label_5) sz wr
      [(20, Sym.var 20), (19, Sym.var 19)]
      [(13, Sym.var 13), (9, Sym.var 9), (12, Sym.var 12), (16, Sym.var 16), (8, Sym.var 8), (15, Sym.var 15), (0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b11`. -/
public theorem f_b11 :
    JOk 144 b11 t10 t14 (Exit.jump NativeRustcVmX64.Vm.ProgramEvaluate.label_2) sz wr
      []
      [(0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b12`. -/
public theorem f_b12 :
    JOk 144 b12 t12 t14 (Exit.jump NativeRustcVmX64.Vm.ProgramEvaluate.label_2) sz wr
      []
      [(0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b13`. -/
public theorem f_b13 :
    JOk 144 b13 t13 t14 (Exit.fall) sz wr
      []
      [(0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

public theorem sw_tE0_tE : SwOk tE0 tE = true := by decide +kernel
public theorem sw_t1_t12 : SwOk t1 t12 = true := by decide +kernel
public theorem sw_t2_t12 : SwOk t2 t12 = true := by decide +kernel
public theorem sw_t4_t13 : SwOk t4 t13 = true := by decide +kernel
public theorem sw_t7_t13 : SwOk t7 t13 = true := by decide +kernel
public theorem sw_t5_t10 : SwOk t5 t10 = true := by decide +kernel
public theorem sw_t10_t13 : SwOk t10 t13 = true := by decide +kernel


/-- `b11`, `b12`, `b13`'s stores into `out`: `some` total, `none`, `none`. -/
public theorem f_outW :
    (∀ i < 8, findWrite 1 i (after b11 t10).mem = some (.lit 1, i) ∧
      findWrite 1 (8 + i) (after b11 t10).mem = some (.var 19, i) ∧
      findWrite 1 (16 + i) (after b11 t10).mem = some (.var 20, i)) ∧
    (∀ i < 8, findWrite 1 i (after b12 t12).mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 1 i (after b13 t13).mem = some (.lit 0, i)) := by
  decide +kernel

/-- `b14`, the epilogue: the pushed registers restored, the return. -/
public theorem f_b14 :
    exec b14 t14 = some (after b14 t14, .ret (.load 0 144 8)) ∧
    (after b14 t14).mem.all (writeOk 144 sz wr) = true ∧
    (after b14 t14).reg .rsp = some (.ptr 0 152) ∧
    (after b14 t14).reg .rbx = some (.var 5) ∧ (after b14 t14).reg .rbp = some (.var 0) ∧
    (after b14 t14).reg .r12 = some (.var 4) ∧ (after b14 t14).reg .r13 = some (.var 3) ∧
    (after b14 t14).reg .r14 = some (.var 2) ∧ (after b14 t14).reg .r15 = some (.var 1) ∧
    (after b14 t14).mem.all (fun w ↦ w.r != 1) = true := by
  decide +kernel


/-! The calls' arguments and results. -/

public theorem a_b2 :
    (after b2 t2).reg .rdi = some (.var 10) ∧
    (after b2 t2).reg .rsi = some (.ite (.cmp .ult .W64 (.var 11) (.lit 14)) (.var 11) (.lit 14)) ∧
    (after b2 t2).reg .rdx = some (.var 12) ∧ (after b2 t2).reg .rcx = some (.lit 16384) ∧
    (after b2 t2).reg .r8 = some (.load 3 0 8) ∧
    t3.reg .rax = some (.var 6) ∧ t3.reg .rdx = some (.var 7) := by
  decide +kernel

public theorem a_b5 :
    (after b5 t5).reg .rdi = some (.var 17) ∧ (after b5 t5).reg .rsi = some (.var 18) ∧
    (after b5 t5).reg .rdx = some (.var 16) ∧ (after b5 t5).reg .rcx = some (.var 17) ∧
    t6.reg .rax = some (.var 6) ∧ t6.reg .rdx = some (.var 7) := by
  decide +kernel

public theorem a_b6 :
    (after b6 t6).reg .rdi = some (.ptr 0 72) ∧ (after b6 t6).reg .rsi = some (.var 8) ∧
    (after b6 t6).reg .rdx = some (.var 9) ∧ (after b6 t6).reg .rcx = some (.ptr 0 40) ∧
    (after b6 t6).reg .r8 = some (.var 12) ∧ (after b6 t6).reg .r9 = some (.var 15) ∧
    t7.reg .rax = some (.reg .rax) ∧ t7.reg .rdx = some (.reg .rdx) := by
  decide +kernel

public theorem a_b8 :
    (after b8 t7).reg .rdi = some (.var 21) ∧ (after b8 t7).reg .rsi = some (.var 22) ∧
    (after b8 t7).reg .rdx = some (.load 0 80 8) ∧ (after b8 t7).reg .rcx = some (.load 0 88 8) ∧
    t8.reg .rax = some (.var 6) ∧ t8.reg .rdx = some (.var 7) := by
  decide +kernel

/-- Blocks whose writes miss `low` (region `4`) and the frame's cursor and result slots (`40` to
`48`, `72` to `96`); `b4` stores the cursor `5`. -/
@[expose] public def missK (S : SState) : Bool :=
  S.mem.all fun w ↦ w.r == 0 && (decide (w.off + w.n ≤ 40) || decide (48 ≤ w.off)) &&
    (decide (w.off + w.n ≤ 72) || decide (96 ≤ w.off))

public theorem m_b3 : missK (after b3 t3) = true := by decide +kernel
public theorem m_b4 : (after b4 t4).mem.all (fun w ↦ w.r == 0) = true ∧
    ∀ i < 8, findWrite 0 (40 + i) (after b4 t4).mem = some (.lit 5, i) := by decide +kernel
public theorem m_b5 : missK (after b5 t5) = true := by decide +kernel
public theorem m_b6 : missK (after b6 t6) = true := by decide +kernel
public theorem m_b7 : missK (after b7 t7) = true := by decide +kernel
public theorem m_b8 : missK (after b8 t7) = true := by decide +kernel
public theorem m_b9 : missK (after b9 t8) = true := by decide +kernel
public theorem m_b10 : missK (after b10 t10) = true := by decide +kernel

end NativeRustcVmX64.Program.Evaluate
