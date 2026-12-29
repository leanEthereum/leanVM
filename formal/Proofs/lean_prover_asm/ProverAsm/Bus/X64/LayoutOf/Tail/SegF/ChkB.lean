module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegF.Cuts
import ProverAsm.Heavy

/-!
# `layout_of`, directives 763 to 1047: the checks of the sizes
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Filter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LayoutOf.Tail
open ProverAsm.Bus.X64.LayoutOf.Tail.Tree (shut)

public section

theorem ckMb : malCk jF 8 b0 b1 92 864 = true := by decide +kernel
theorem ckNb : nulCk jF 8 b1 b2 92 = true := by decide +kernel
theorem ckOb : eN 8 [] b2 b3 b2.S [] = true := by decide +kernel
theorem ckK8 : b2.words.contains (sp 8 (.var 90)) = true := by decide +kernel
theorem ckGb : ((List.range 210).all fun c ↦ stFree (some (400 + c)) b0.S) = true := by decide +kernel
theorem ckZb : ([(97, 8), (90, 9), (92, 10)].all fun p : Nat × Nat ↦
    decide (b4.rs[p.2]?.map (·.1) = some p.1)) = true := by decide +kernel
theorem ckWb : oneCk jF 8 [1047] (shut [(97, 8), (90, 9), (92, 10)]) b4 c1047 (idW ++ kpW ++ szW) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.Tail.Filter
