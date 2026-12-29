module

public import Elf.X64.Sym.Cfg.Div
public import ProverAsm.Bus.X64.LayoutOf.Tail.SegH.Cuts
import ProverAsm.Heavy

/-!
# `layout_of`, directives 1234 to 1479: the checks of the start and of leaves 0 to 3
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Tree

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LayoutOf.Tail

public section

theorem ky_eq : ((List.range 108).all fun i ↦ decide ((ProverAsm.Model.Layout.stackedBlocksRs 210).getD i 0 = ky i)) =
    true := by decide +kernel

theorem ckP : eF [] c1234 p0 c1234.S [] = true := by decide +kernel

theorem ckO : (toCall [] o0 m0 "malloc" [(.rdi, .lit 192)] [(.rax, 100)] [] [] [] && toNew m0 v0 100) = true := by
  decide +kernel

theorem ckV : (toCall [] v0 m1 "malloc" [(.rdi, .lit 288)] [(.rax, 96)] [] [] [] && toNew m1 v1 96) = true := by
  decide +kernel

theorem ckU : (toCall [1357] v1 (uC 1) "malloc" [(.rdi, .lit 192)] [(.rax, 101)] [] [] [] && toNew (uC 1) (vC 1) 101) =
    true := by decide +kernel

theorem ckG : ((List.range 108).all fun i ↦ stFree (some (200 + i)) c1234.S) = true := by decide +kernel

theorem ckL1 : leafCk 1 = true := by decide +kernel

theorem ckL2 : leafCk 2 = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.Tail.Tree
