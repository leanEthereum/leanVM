module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegG.Cuts
import ProverAsm.Heavy

/-!
# `layout_of`, directives 1047 to 1234: the checks of the pairs
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Pairs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LayoutOf.Tail
open ProverAsm.Bus.X64.LayoutOf.Tail.Tree (ky shut)
open ProverAsm.Bus.X64.LayoutOf.Tail.Filter

public section

theorem ckW : toCk jG 10 [1216] (shut [(97, 10), (99, 11), (93, 12)]) p3 p4 prCk = true := by decide +kernel
theorem ckZ : (([(97, 10), (99, 11), (93, 12)] : List (Nat × Nat)).all fun p ↦
    decide (p3.rs[p.2]?.map (·.1) = some p.1)) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.Tail.Pairs
