module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegH.Cuts
import ProverAsm.Heavy

/-!
# `layout_of`, directives 1234 to 1479: the checks of leaves 8 and 9
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Tree

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LayoutOf.Tail

public section

theorem ckL7 : leafCk 7 = true := by decide +kernel

theorem ckL8 : leafCk 8 = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.Tail.Tree
