module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegH.Cuts
import ProverAsm.Heavy

/-!
# `layout_of`, directives 1234 to 1479: the checks of leaves 4 and 5
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Tree

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LayoutOf.Tail

public section

theorem ckL3 : leafCk 3 = true := by decide +kernel

theorem ckL4 : leafCk 4 = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.Tail.Tree
