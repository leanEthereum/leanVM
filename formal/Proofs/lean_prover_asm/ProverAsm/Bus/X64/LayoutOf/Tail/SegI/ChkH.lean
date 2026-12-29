module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegI.Cuts
import ProverAsm.Heavy

/-!
# `layout_of`, directives 1479 to 1840: the checks of the columns 180 to 209
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Search

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LayoutOf.Tail
open ProverAsm.Bus.X64.LayoutOf.Tail.Tree (eF shut)
open ProverAsm.Model.Layout

public section

theorem ckRH : ((List.range 30).all fun i ↦ roundCk (180 + i)) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.Tail.Search
