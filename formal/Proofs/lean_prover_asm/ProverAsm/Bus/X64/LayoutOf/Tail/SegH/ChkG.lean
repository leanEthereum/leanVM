module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegH.Cuts
import ProverAsm.Heavy

/-!
# `layout_of`, directives 1234 to 1479: the checks of the end
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Tree

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LayoutOf.Tail

public section

theorem ckZ : (tree.all (fun p ↦ decide (z0.rs[p.2]?.map (·.1) = some p.1)) && eF (shut tree) z0 z1 z0.S []) =
    true := by decide +kernel

theorem ckE : toCut [] z1 c1479 [] = true := by decide +kernel

theorem ckT : (rootZ && (List.range 10).all leafZ) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.Tail.Tree
