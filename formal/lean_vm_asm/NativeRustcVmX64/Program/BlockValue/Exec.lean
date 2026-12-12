module

public import NativeRustcVmX64.Program.Steps
public import NativeRustcVmX64.Code.Vm.ProgramBlockValue
public import NativeRustcVmX64.Code.Vm.Kmul.Names

/-!
# `block_value`'s templates and blocks, checked by the kernel (x86-64)

Region `0` the 128-byte frame (the six pushes from `80`; the spills: `i` at `16`, `out` at `48`,
the words' address at `40`, `low`'s address at `32` and length at `24`, the count at `56`, the
block's limbs at `64` (limb `1`) and `72` (limb `0`); a callee's return address at `0`) and the
return address; region `1` the cursor `at` (RCX), region `2` the result `out` (RDI), region `3` a
window: the word at `at` (`wAddr`), the one after it (`wAddr8`), or `low`'s element (`lAddr`).
The variables: `0` to `5` the pushed registers, `6`, `7` `kmul`'s results (and the result's tag),
`8` the words' address, `9` their count, `10` the cursor's address, `11` `low`'s address, `12` its
length, `13` `out`, `14` `at`, `15` the block's count of values, `16` the values done, `17`, `18`
the block's limbs, `19` the value, `20` its positions left, `21`, `22` the sum's limbs, `23` the
packed positions, `24` the positions this word holds, `25` those left in it, `26` a position, `27`
the values done plus one.

Each block's run from its template to the next one's is checked here once (`JOk`, `COk`), with its
links; `sw_*`: the changes of template at a block's start.
-/

namespace NativeRustcVmX64.Program.BlockValue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Ring NativeRustcVmX64.Vm.ProgramBlockValue
open NativeRustcVmX64.Transcript (after)

@[expose] public section

/-- The writable regions: the cursor and `out`. -/
def wr (r : Nat) : Bool := r == 1 || r == 2

def pushW : List Write :=
  [⟨0, 120, 8, .var 0⟩, ⟨0, 112, 8, .var 1⟩, ⟨0, 104, 8, .var 2⟩, ⟨0, 96, 8, .var 3⟩,
    ⟨0, 88, 8, .var 4⟩, ⟨0, 80, 8, .var 5⟩]
def sz0 : List Nat := [136, 8, 24]
def szW : List Nat := [136, 8, 24, 8]
def szL : List Nat := [136, 8, 24, 16]
def alB : List (Sym × Nat × Int) := [(.var 10, 1, 0), (.var 13, 2, 0)]
def wAddr : Sym := .bin .add .W64 (.var 8) (.bin .mul .W64 (.var 14) (.lit 8))
def wAddr8 : Sym := .bin .add .W64 wAddr (.lit 8)
def lAddr : Sym := .bin .add .W64 (.var 11) (.bin .shl .W32 (.var 26) (.lit 4))
def baseR : List (Reg64 × Sym) := [(.rsi, .var 8), (.rdx, .var 9), (.rcx, .var 10), (.r8, .var 11), (.r9, .var 12), (.rdi, .var 13)]
def bt (sz : List Nat) (regs : List (Reg64 × Sym)) (ws : List Write) (al : List (Sym × Nat × Int)) : SState :=
  tpl sz ((.rsp, .ptr 0 8) :: regs) (ws ++ pushW) [] al
def wI : Write := ⟨0, 16, 8, .var 16⟩
def wC : Write := ⟨0, 56, 8, .var 15⟩
def wB1 : Write := ⟨0, 64, 8, .var 18⟩
def wB0 : Write := ⟨0, 72, 8, .var 17⟩
def wS : List Write := [wI, wC, wB1, wB0]
def wSp : List Write := [⟨0, 48, 8, .var 13⟩, ⟨0, 40, 8, .var 8⟩, ⟨0, 32, 8, .var 11⟩, ⟨0, 24, 8, .var 12⟩]
def rA : List (Reg64 × Sym) := baseR ++ [(.r13, .var 14)]
def r5 : List (Reg64 × Sym) := rA ++ [(.r11, .var 17), (.r14, .var 18)]
def r4 : List (Reg64 × Sym) := r5 ++ [(.rbx, .var 19), (.rax, .var 27)]
def r6 : List (Reg64 × Sym) := rA ++ [(.r10, .var 20), (.rbx, .var 19)]
def r13' : List (Reg64 × Sym) := r6 ++ [(.rax, .var 21), (.r14, .var 22)]
def r15 : List (Reg64 × Sym) := r13' ++ [(.r11, .var 23), (.r12, .var 24), (.rbp, .var 25)]
/-- At the entry, before its aliases. -/
def tE0 : SState := tpl sz0 ((.rsp, .ptr 0 128) :: baseR) []
def tE : SState := tpl sz0 ((.rsp, .ptr 0 128) :: baseR) [] [] alB
def tA0 : SState := bt sz0 rA [] alB
def tA1 : SState := bt szW rA [] ((wAddr, 3, 0) :: alB)
def tA2 : SState := bt szW (rA ++ [(.r10, .var 15)]) [] alB
def tA2' : SState := bt sz0 (rA ++ [(.r10, .var 15)]) [] alB
def tA20 : SState := bt sz0 rA [] alB
def t5 : SState := bt sz0 r5 [wI, wC] alB
def t4 : SState := bt szW r5 [wI, wC] ((wAddr, 3, 0) :: alB)
def t4' : SState := bt szW r4 [wI, wC] alB
def t5b : SState := bt szW r4 [wI, wC] ((wAddr8, 3, 0) :: alB)
def t6 : SState := bt szW r6 wS alB
def t6' : SState := bt sz0 r6 wS alB
def t13 : SState := bt sz0 r13' wS alB
def t8 : SState := bt szW r13' wS ((wAddr, 3, 0) :: alB)
def t15w : SState := bt szW r15 wS alB
def t15 : SState := bt sz0 r15 wS alB
def t9' : SState := bt sz0 (r15 ++ [(.r15, .var 26)]) wS alB
def t10 : SState := bt szL (r15 ++ [(.r15, .var 26)]) wS ((lAddr, 3, 0) :: alB)
def t15L : SState := bt szL r15 wS alB
def t11a : SState := bt sz0 (r13' ++ [(.r12, .var 24)]) wS alB
def t11 : SState := bt sz0 (rA ++ [(.rbx, .var 19), (.rax, .var 21), (.r14, .var 22)]) wS alB
def t15c : SState := bt sz0 [(.r13, .var 14), (.rbx, .var 19), (.rax, .var 6), (.r14, .var 22), (.rbp, .var 27), (.r12, .var 10), (.r15, .var 9)] (wS ++ wSp) alB
def t16 : SState := bt sz0 [(.r13, .var 14), (.rbx, .var 19), (.rax, .var 7), (.rbp, .var 27), (.r12, .var 10), (.r15, .var 9)] ([⟨0, 16, 8, .var 6⟩, wC, wB1, wB0] ++ wSp) alB
def t21 : SState := bt sz0 r5 [] alB
def t18 : SState := bt sz0 [(.rdi, .var 13)] [] alB
def t19 : SState := bt sz0 [(.rdi, .var 13), (.rax, .var 6)] [] alB

end

set_option Elab.async false

/-- `b0`. -/
public theorem f_b0 :
    JOk 128 b0 tE tA0 (Exit.cond (SBool.not (SBool.cmp (CmpOp.ult) (Width.W64) (Sym.load 1 0 8) (Sym.var 9))) NativeRustcVmX64.Vm.ProgramBlockValue.label_6) sz0 wr
      [(10, Sym.var 10), (9, Sym.var 9), (8, Sym.var 8), (13, Sym.var 13), (11, Sym.var 11), (12, Sym.var 12), (14, Sym.load 1 0 8)]
      [(0, Sym.reg (Reg64.rbp)), (1, Sym.reg (Reg64.r15)), (2, Sym.reg (Reg64.r14)), (3, Sym.reg (Reg64.r13)), (4, Sym.reg (Reg64.r12)), (5, Sym.reg (Reg64.rbx))] = true := by
  decide +kernel

/-- `b1`. -/
public theorem f_b1 :
    JOk 128 b1 tA1 tA2 (Exit.cond (SBool.cmp (CmpOp.eq) (Width.W64) (Sym.bin (BinOp.and) (Width.W64) (Sym.load 3 0 8) (Sym.load 3 0 8)) (Sym.lit 0)) NativeRustcVmX64.Vm.ProgramBlockValue.label_2) szW wr
      [(10, Sym.var 10), (9, Sym.var 9), (8, Sym.var 8), (13, Sym.var 13), (11, Sym.var 11), (12, Sym.var 12), (15, Sym.load 3 0 8), (14, Sym.bin (BinOp.add) (Width.W64) (Sym.var 14) (Sym.lit 1))]
      [(0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b2`. -/
public theorem f_b2 :
    JOk 128 b2 tA2' t5 (Exit.fall) sz0 wr
      [(10, Sym.var 10), (9, Sym.var 9), (8, Sym.var 8), (13, Sym.var 13), (11, Sym.var 11), (12, Sym.var 12), (17, Sym.lit 0), (14, Sym.var 14), (18, Sym.lit 0)]
      [(16, Sym.lit 0), (15, Sym.var 15), (0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b20`. -/
public theorem f_b20 :
    JOk 128 b20 tA20 t21 (Exit.fall) sz0 wr
      [(10, Sym.var 10), (9, Sym.var 9), (8, Sym.var 8), (13, Sym.var 13), (11, Sym.var 11), (12, Sym.var 12), (17, Sym.lit 0), (14, Sym.var 14), (18, Sym.lit 0)]
      [(0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b3`. -/
public theorem f_b3 :
    JOk 128 b3 t5 t5 (Exit.cond (SBool.not (SBool.cmp (CmpOp.ult) (Width.W64) (Sym.var 14) (Sym.var 9))) NativeRustcVmX64.Vm.ProgramBlockValue.label_6) sz0 wr
      [(10, Sym.var 10), (9, Sym.var 9), (8, Sym.var 8), (13, Sym.var 13), (11, Sym.var 11), (12, Sym.var 12), (17, Sym.var 17), (14, Sym.var 14), (18, Sym.var 18)]
      [(16, Sym.var 16), (15, Sym.var 15), (0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b4`. -/
public theorem f_b4 :
    JOk 128 b4 t4 t4' (Exit.cond (SBool.not (SBool.cmp (CmpOp.ult) (Width.W64) (Sym.bin (BinOp.add) (Width.W64) (Sym.var 14) (Sym.lit 1)) (Sym.var 9))) NativeRustcVmX64.Vm.ProgramBlockValue.label_6) szW wr
      [(27, Sym.bin (BinOp.add) (Width.W64) (Sym.var 14) (Sym.lit 1)), (19, Sym.load 3 0 8), (10, Sym.var 10), (9, Sym.var 9), (8, Sym.var 8), (13, Sym.var 13), (11, Sym.var 11), (12, Sym.var 12), (17, Sym.var 17), (14, Sym.var 14), (18, Sym.var 18)]
      [(16, Sym.var 16), (15, Sym.var 15), (0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b5`. -/
public theorem f_b5 :
    JOk 128 b5 t5b t6 (Exit.cond (SBool.cmp (CmpOp.eq) (Width.W64) (Sym.bin (BinOp.and) (Width.W64) (Sym.load 3 0 8) (Sym.load 3 0 8)) (Sym.lit 0)) NativeRustcVmX64.Vm.ProgramBlockValue.label_10) szW wr
      [(19, Sym.var 19), (10, Sym.var 10), (9, Sym.var 9), (8, Sym.var 8), (13, Sym.var 13), (11, Sym.var 11), (12, Sym.var 12), (20, Sym.load 3 0 8), (14, Sym.bin (BinOp.add) (Width.W64) (Sym.lit 2) (Sym.var 14))]
      [(16, Sym.var 16), (15, Sym.var 15), (18, Sym.var 18), (17, Sym.var 17), (0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b6`. -/
public theorem f_b6 :
    JOk 128 b6 t6' t13 (Exit.fall) sz0 wr
      [(21, Sym.lit 0), (19, Sym.var 19), (10, Sym.var 10), (9, Sym.var 9), (8, Sym.var 8), (13, Sym.var 13), (11, Sym.var 11), (12, Sym.var 12), (20, Sym.var 20), (14, Sym.var 14), (22, Sym.lit 0)]
      [(16, Sym.var 16), (15, Sym.var 15), (18, Sym.var 18), (17, Sym.var 17), (0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b13`. -/
public theorem f_b13 :
    JOk 128 b13 t6' t11 (Exit.fall) sz0 wr
      [(21, Sym.lit 0), (19, Sym.var 19), (10, Sym.var 10), (9, Sym.var 9), (8, Sym.var 8), (13, Sym.var 13), (11, Sym.var 11), (12, Sym.var 12), (14, Sym.var 14), (22, Sym.lit 0)]
      [(16, Sym.var 16), (15, Sym.var 15), (18, Sym.var 18), (17, Sym.var 17), (0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b7`. -/
public theorem f_b7 :
    JOk 128 b7 t13 t13 (Exit.cond (SBool.cmp (CmpOp.eq) (Width.W64) (Sym.var 14) (Sym.var 9)) NativeRustcVmX64.Vm.ProgramBlockValue.label_6) sz0 wr
      [(21, Sym.var 21), (19, Sym.var 19), (10, Sym.var 10), (9, Sym.var 9), (8, Sym.var 8), (13, Sym.var 13), (11, Sym.var 11), (12, Sym.var 12), (20, Sym.var 20), (14, Sym.var 14), (22, Sym.var 22)]
      [(16, Sym.var 16), (15, Sym.var 15), (18, Sym.var 18), (17, Sym.var 17), (0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b8`. -/
public theorem f_b8 :
    JOk 128 b8 t8 t15w (Exit.fall) szW wr
      [(21, Sym.var 21), (19, Sym.var 19), (10, Sym.var 10), (9, Sym.var 9), (8, Sym.var 8), (13, Sym.var 13), (25, Sym.ite (SBool.cmp (CmpOp.ult) (Width.W64) (Sym.var 20) (Sym.lit 4)) (Sym.var 20) (Sym.lit 4)), (11, Sym.var 11), (12, Sym.var 12), (20, Sym.var 20), (23, Sym.load 3 0 8), (24, Sym.ite (SBool.cmp (CmpOp.ult) (Width.W64) (Sym.var 20) (Sym.lit 4)) (Sym.var 20) (Sym.lit 4)), (14, Sym.bin (BinOp.add) (Width.W64) (Sym.var 14) (Sym.lit 1)), (22, Sym.var 22)]
      [(16, Sym.var 16), (15, Sym.var 15), (18, Sym.var 18), (17, Sym.var 17), (0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b9`. -/
public theorem f_b9 :
    JOk 128 b9 t15 t9' (Exit.cond (SBool.not (SBool.cmp (CmpOp.ult) (Width.W64) (Sym.un (UnOp.zext (Width.W16)) (Width.W32) (Sym.var 23)) (Sym.var 12))) NativeRustcVmX64.Vm.ProgramBlockValue.label_6) sz0 wr
      [(21, Sym.var 21), (19, Sym.var 19), (10, Sym.var 10), (9, Sym.var 9), (8, Sym.var 8), (13, Sym.var 13), (25, Sym.var 25), (11, Sym.var 11), (12, Sym.var 12), (20, Sym.var 20), (23, Sym.var 23), (24, Sym.var 24), (14, Sym.var 14), (22, Sym.var 22), (26, Sym.un (UnOp.zext (Width.W16)) (Width.W32) (Sym.var 23))]
      [(16, Sym.var 16), (15, Sym.var 15), (18, Sym.var 18), (17, Sym.var 17), (0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b10`. -/
public theorem f_b10 :
    JOk 128 b10 t10 t15L (Exit.cond (SBool.not (SBool.cmp (CmpOp.eq) (Width.W64) (Sym.bin (BinOp.sub) (Width.W64) (Sym.var 25) (Sym.lit 1)) (Sym.lit 0))) NativeRustcVmX64.Vm.ProgramBlockValue.label_15) szL wr
      [(21, Sym.bin (BinOp.xor) (Width.W64) (Sym.var 21) (Sym.load 3 0 8)), (19, Sym.var 19), (10, Sym.var 10), (9, Sym.var 9), (8, Sym.var 8), (13, Sym.var 13), (25, Sym.bin (BinOp.sub) (Width.W64) (Sym.var 25) (Sym.lit 1)), (11, Sym.var 11), (12, Sym.var 12), (20, Sym.var 20), (23, Sym.bin (BinOp.shr) (Width.W64) (Sym.var 23) (Sym.lit 16)), (24, Sym.var 24), (14, Sym.var 14), (22, Sym.bin (BinOp.xor) (Width.W64) (Sym.var 22) (Sym.load 3 8 8))]
      [(16, Sym.var 16), (15, Sym.var 15), (18, Sym.var 18), (17, Sym.var 17), (0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b11`. -/
public theorem f_b11 :
    JOk 128 b11 t11a t13 (Exit.cond (SBool.not (SBool.cmp (CmpOp.eq) (Width.W64) (Sym.var 20) (Sym.var 24))) NativeRustcVmX64.Vm.ProgramBlockValue.label_13) sz0 wr
      [(21, Sym.var 21), (19, Sym.var 19), (10, Sym.var 10), (9, Sym.var 9), (8, Sym.var 8), (13, Sym.var 13), (11, Sym.var 11), (12, Sym.var 12), (20, Sym.bin (BinOp.sub) (Width.W64) (Sym.var 20) (Sym.var 24)), (14, Sym.var 14), (22, Sym.var 22)]
      [(16, Sym.var 16), (15, Sym.var 15), (18, Sym.var 18), (17, Sym.var 17), (0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b12`. -/
public theorem f_b12 :
    JOk 128 b12 t13 t11 (Exit.jump NativeRustcVmX64.Vm.ProgramBlockValue.label_11) sz0 wr
      [(21, Sym.var 21), (19, Sym.var 19), (10, Sym.var 10), (9, Sym.var 9), (8, Sym.var 8), (13, Sym.var 13), (11, Sym.var 11), (12, Sym.var 12), (14, Sym.var 14), (22, Sym.var 22)]
      [(16, Sym.var 16), (15, Sym.var 15), (18, Sym.var 18), (17, Sym.var 17), (0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b14`. -/
public theorem f_b14 :
    COk 128 NativeRustcVmX64.Vm.Kmul.entryLabel b14 t11 t15c sz0 wr
      [(19, Sym.var 19), (27, Sym.bin (BinOp.add) (Width.W64) (Sym.var 16) (Sym.lit 1)), (10, Sym.var 10), (14, Sym.var 14), (22, Sym.var 22), (9, Sym.var 9)]
      [(16, Sym.var 16), (15, Sym.var 15), (18, Sym.var 18), (17, Sym.var 17), (13, Sym.var 13), (8, Sym.var 8), (11, Sym.var 11), (12, Sym.var 12), (0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b15`. -/
public theorem f_b15 :
    COk 128 NativeRustcVmX64.Vm.Kmul.entryLabel b15 t15c t16 sz0 wr
      [(19, Sym.var 19), (27, Sym.var 27), (10, Sym.var 10), (14, Sym.var 14), (9, Sym.var 9)]
      [(6, Sym.var 6), (15, Sym.var 15), (18, Sym.var 18), (17, Sym.var 17), (13, Sym.var 13), (8, Sym.var 8), (11, Sym.var 11), (12, Sym.var 12), (0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b16`. -/
public theorem f_b16 :
    JOk 128 b16 t16 t5 (Exit.cond (SBool.not (SBool.cmp (CmpOp.eq) (Width.W64) (Sym.var 27) (Sym.var 15))) NativeRustcVmX64.Vm.ProgramBlockValue.label_5) sz0 wr
      [(10, Sym.var 10), (9, Sym.var 9), (8, Sym.var 8), (13, Sym.var 13), (11, Sym.var 11), (12, Sym.var 12), (17, Sym.bin (BinOp.xor) (Width.W64) (Sym.var 17) (Sym.var 6)), (14, Sym.var 14), (18, Sym.bin (BinOp.xor) (Width.W64) (Sym.var 18) (Sym.var 7))]
      [(16, Sym.var 27), (15, Sym.var 15), (0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b17`. -/
public theorem f_b17 :
    JOk 128 b17 t5 t21 (Exit.jump NativeRustcVmX64.Vm.ProgramBlockValue.label_3) sz0 wr
      [(10, Sym.var 10), (9, Sym.var 9), (8, Sym.var 8), (13, Sym.var 13), (11, Sym.var 11), (12, Sym.var 12), (17, Sym.var 17), (14, Sym.var 14), (18, Sym.var 18)]
      [(0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b21`. -/
public theorem f_b21 :
    JOk 128 b21 t21 t19 (Exit.jump NativeRustcVmX64.Vm.ProgramBlockValue.label_7) sz0 wr
      [(6, Sym.lit 1), (13, Sym.var 13)]
      [(0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

/-- `b18`. -/
public theorem f_b18 :
    JOk 128 b18 t18 t19 (Exit.fall) sz0 wr
      [(6, Sym.lit 0), (13, Sym.var 13)]
      [(0, Sym.var 0), (1, Sym.var 1), (2, Sym.var 2), (3, Sym.var 3), (4, Sym.var 4), (5, Sym.var 5)] = true := by
  decide +kernel

public theorem sw_tE0_tE : SwOk tE0 tE = true := by decide +kernel
public theorem sw_tA0_tA1 : SwOk tA0 tA1 = true := by decide +kernel
public theorem sw_tA2_tA2p : SwOk tA2 tA2' = true := by decide +kernel
public theorem sw_tA2_tA20 : SwOk tA2 tA20 = true := by decide +kernel
public theorem sw_t5_t4 : SwOk t5 t4 = true := by decide +kernel
public theorem sw_t4p_t5b : SwOk t4' t5b = true := by decide +kernel
public theorem sw_t6_t6p : SwOk t6 t6' = true := by decide +kernel
public theorem sw_t13_t8 : SwOk t13 t8 = true := by decide +kernel
public theorem sw_t15w_t15 : SwOk t15w t15 = true := by decide +kernel
public theorem sw_t9p_t10 : SwOk t9' t10 = true := by decide +kernel
public theorem sw_t15L_t15 : SwOk t15L t15 = true := by decide +kernel
public theorem sw_t15L_t11a : SwOk t15L t11a = true := by decide +kernel
public theorem sw_tA0_t18 : SwOk tA0 t18 = true := by decide +kernel
public theorem sw_t5_t18 : SwOk t5 t18 = true := by decide +kernel
public theorem sw_t4p_t18 : SwOk t4' t18 = true := by decide +kernel
public theorem sw_t13_t18 : SwOk t13 t18 = true := by decide +kernel
public theorem sw_t9p_t18 : SwOk t9' t18 = true := by decide +kernel


/-! The blocks that leave the cursor alone. -/

public theorem nc_b0 : (after b0 tE).mem.all (fun w ↦ w.r != 1) = true := by
  decide +kernel
public theorem nc_b2 : (after b2 tA2').mem.all (fun w ↦ w.r != 1) = true := by
  decide +kernel
public theorem nc_b20 : (after b20 tA20).mem.all (fun w ↦ w.r != 1) = true := by
  decide +kernel
public theorem nc_b3 : (after b3 t5).mem.all (fun w ↦ w.r != 1) = true := by
  decide +kernel
public theorem nc_b6 : (after b6 t6').mem.all (fun w ↦ w.r != 1) = true := by
  decide +kernel
public theorem nc_b13 : (after b13 t6').mem.all (fun w ↦ w.r != 1) = true := by
  decide +kernel
public theorem nc_b7 : (after b7 t13).mem.all (fun w ↦ w.r != 1) = true := by
  decide +kernel
public theorem nc_b9 : (after b9 t15).mem.all (fun w ↦ w.r != 1) = true := by
  decide +kernel
public theorem nc_b10 : (after b10 t10).mem.all (fun w ↦ w.r != 1) = true := by
  decide +kernel
public theorem nc_b11 : (after b11 t11a).mem.all (fun w ↦ w.r != 1) = true := by
  decide +kernel
public theorem nc_b12 : (after b12 t13).mem.all (fun w ↦ w.r != 1) = true := by
  decide +kernel
public theorem nc_b14 : (after b14 t11).mem.all (fun w ↦ w.r != 1) = true := by
  decide +kernel
public theorem nc_b15 : (after b15 t15c).mem.all (fun w ↦ w.r != 1) = true := by
  decide +kernel
public theorem nc_b16 : (after b16 t16).mem.all (fun w ↦ w.r != 1) = true := by
  decide +kernel
public theorem nc_b17 : (after b17 t5).mem.all (fun w ↦ w.r != 1) = true := by
  decide +kernel
public theorem nc_b21 : (after b21 t21).mem.all (fun w ↦ w.r != 1) = true := by
  decide +kernel
public theorem nc_b18 : (after b18 t18).mem.all (fun w ↦ w.r != 1) = true := by
  decide +kernel

/-- The blocks that store the cursor: `at + 1` (`b1`, `b4`, `b8`), `at + 2` (`b5`). -/
public theorem f_cellW :
    (∀ i < 8, findWrite 1 i (after b1 tA1).mem = some (.bin .add .W64 (.var 14) (.lit 1), i)) ∧
    (∀ i < 8, findWrite 1 i (after b4 t4).mem = some (.bin .add .W64 (.var 14) (.lit 1), i)) ∧
    (∀ i < 8, findWrite 1 i (after b5 t5b).mem = some (.bin .add .W64 (.lit 2) (.var 14), i)) ∧
    (∀ i < 8, findWrite 1 i (after b8 t8).mem = some (.bin .add .W64 (.var 14) (.lit 1), i)) := by
  decide +kernel

/-- `b21` stores the block's limbs at `out + 8`, `out + 16`. -/
public theorem f_outW : ∀ i < 8,
    findWrite 2 (8 + i) (after b21 t21).mem = some (.var 17, i) ∧
      findWrite 2 (16 + i) (after b21 t21).mem = some (.var 18, i) := by
  decide +kernel

/-- `b19`, the epilogue: the tag stored, the pushed registers restored, the return. -/
public theorem f_b19 :
    exec b19 t19 = some (after b19 t19, .ret (.load 0 128 8)) ∧
    (after b19 t19).mem.all (writeOk 128 sz0 wr) = true ∧
    (after b19 t19).reg .rsp = some (.ptr 0 136) ∧
    (after b19 t19).reg .rbx = some (.var 5) ∧ (after b19 t19).reg .rbp = some (.var 0) ∧
    (after b19 t19).reg .r12 = some (.var 4) ∧ (after b19 t19).reg .r13 = some (.var 3) ∧
    (after b19 t19).reg .r14 = some (.var 2) ∧ (after b19 t19).reg .r15 = some (.var 1) ∧
    (∀ i < 8, findWrite 2 i (after b19 t19).mem = some (.var 6, i)) ∧
    (∀ j < 16, findWrite 2 (8 + j) (after b19 t19).mem = none) ∧
    (after b19 t19).mem.all (fun w ↦ w.r != 1) = true := by
  decide +kernel


/-- The arguments of `kmul` at `b14` (the value, the sum's limb `0`) and `b15` (limb `1`). -/
public theorem f_kmulArgs :
    (after b14 t11).reg .rdi = some (.var 19) ∧ (after b14 t11).reg .rsi = some (.var 21) ∧
    (after b15 t15c).reg .rdi = some (.var 19) ∧ (after b15 t15c).reg .rsi = some (.var 22) ∧
    t15c.reg .rdx = some (.reg .rdx) ∧ t16.reg .rdx = some (.reg .rdx) ∧
    t15c.reg .rax = some (.var 6) ∧ t16.reg .rax = some (.var 7) := by
  decide +kernel

end NativeRustcVmX64.Program.BlockValue
