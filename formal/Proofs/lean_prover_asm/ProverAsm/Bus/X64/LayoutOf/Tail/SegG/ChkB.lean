module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegG.Cuts
import ProverAsm.Heavy

/-!
# `layout_of`, directives 1047 to 1234: the checks of the sum
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Pairs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LayoutOf.Tail
open ProverAsm.Bus.X64.LayoutOf.Tail.Tree (ky shut)
open ProverAsm.Bus.X64.LayoutOf.Tail.Filter

public section

theorem ckS : oneCk jG 10 [1146] sgS s3 s4 [] = true := by decide +kernel
theorem ckSm : sumCk = true := by decide +kernel
theorem ckZs : (([(92, 10)] : List (Nat × Nat)).all fun p ↦ decide (s3.rs[p.2]?.map (·.1) = some p.1)) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.Tail.Pairs
