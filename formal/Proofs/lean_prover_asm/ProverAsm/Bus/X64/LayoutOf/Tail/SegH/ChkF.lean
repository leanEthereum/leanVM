module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegH.Cuts
import ProverAsm.Heavy

/-!
# `layout_of`, directives 1234 to 1479: the checks of the copies
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Tree

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LayoutOf.Tail

public section

theorem ckC1 : copyCk y2 y3 8 110 (fun t ↦ .lit (ky (103 + t))) = true := by decide +kernel

theorem ckC2 : copyCk y3 y4 96 114 (fun t ↦ .var (303 + t)) = true := by decide +kernel

theorem ckS : toCall [] y4 z0 "free" [(.rdi, .var 92)] [] [] [] [] = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.Tail.Tree
