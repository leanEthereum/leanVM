module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegG.Cuts
import ProverAsm.Heavy

/-!
# `layout_of`, directives 1047 to 1234: the checks of the calls
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Pairs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LayoutOf.Tail
open ProverAsm.Bus.X64.LayoutOf.Tail.Tree (ky shut)
open ProverAsm.Bus.X64.LayoutOf.Tail.Filter

public section

theorem ckA : calCk jG 8 [] c1047 o0 StackOffsets.stackOffsetsLabel
    [(.rdi, .ptr 0 24), (.rsi, .var 92), (.rdx, .lit 108)] [] reO [(0, 24, 56)] [] = true := by decide +kernel
theorem ckC : cstCk cs = true := by decide +kernel
theorem ckCw : csW.all (cstW cs s0) = true := by decide +kernel
theorem ckO1 : o1Ck = true := by decide +kernel
theorem ckK1 : o0.words.contains (sp 16 (.var 101)) = true := by decide +kernel
theorem ckK2 : o0.words.contains (sp 32 (.var 102)) = true := by decide +kernel
theorem rb0 : rebOk o1 cs bdA rgA wsB = true := by decide +kernel
theorem rb1 : rebOk f4 [] bdA [(.r13, .lit 108), (.r14, .lit 1728), (.rbp, .var 97)] ws1234 = true := by decide +kernel
theorem ckG : ((List.range 108).all fun i ↦ stFree (some (400 + i)) s1.S && stFree (some (700 + i)) s1.S) = true := by
  decide +kernel
theorem ckO : eN 10 [] s1 s2 s1.S [] = true := by decide +kernel
theorem ckK : s1.words.contains (sp 120 (.var 92)) = true := by decide +kernel
theorem ckM : malCk jG 10 s4 p0 93 1728 = true := by decide +kernel
theorem ckN : nulCk jG 10 p0 p1 93 = true := by decide +kernel
theorem ckP : eN 10 [] p1 p2 p1.S [] = true := by decide +kernel
theorem ckKp : p1.words.contains (sp 176 (.var 93)) = true := by decide +kernel
theorem ckF1 : calCk jG 10 [1222] p4 f1 "free" [(.rdi, .var 97)] [] [] [] noC = true := by decide +kernel
theorem ckF2 : calCk jG 10 [] f1 f2 "free" [(.rdi, .var 99)] [] [] [] [] = true := by decide +kernel
theorem ckF3 : calCk jG 10 [] f2 f3 sortLabel [(.rdi, .var 93), (.rsi, .lit 108)] [] [] [] [] = true := by
  decide +kernel
theorem ckF4 : oneCk jG 10 [1234] [] f3 f4 [] = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.Tail.Pairs
