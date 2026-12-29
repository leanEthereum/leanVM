module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegH.Cuts
import ProverAsm.Heavy

/-!
# `layout_of`, directives 1234 to 1479: the checks from the last leaf to the right border
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Tree

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LayoutOf.Tail

public section

theorem ckX : toCut [1357] (vC 9) x0 [(93, 8)] = true := by decide +kernel

theorem ckF : toCall [] x0 x1 "free" [(.rdi, .var 93)] [] [] [] [] = true := by decide +kernel

theorem ckM1 : toCall [] x1 y1 "memmove" [(.rdi, .ptr 18 48), (.rdx, .lit 0)] [] [] [] [] = true := by decide +kernel

theorem ckM2 : toCall [] y1 y2 "memmove" [(.rdi, .ptr 18 136), (.rdx, .lit 0)] [] [] [] [] = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.Tail.Tree
