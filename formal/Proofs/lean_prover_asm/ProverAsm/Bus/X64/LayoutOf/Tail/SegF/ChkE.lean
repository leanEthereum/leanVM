module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegF.Cuts
import ProverAsm.Heavy

/-!
# `layout_of`, directives 763 to 1047: the checks of the searches 28 to 41
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Filter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LayoutOf.Tail
open ProverAsm.Bus.X64.LayoutOf.Tail.Tree (shut)

public section

theorem ckFE : ((List.range 14).all fun i ↦ findCk (28 + i)) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.Tail.Filter
