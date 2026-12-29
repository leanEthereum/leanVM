module

public import Elf.X64.Sym.Cfg.Div
public import ProverAsm.Bus.X64.LayoutOf.Tail.SegI.Cuts
import ProverAsm.Heavy

/-!
# `layout_of`, directives 1479 to 1840: the checks of the start and of the end
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Search

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LayoutOf.Tail
open ProverAsm.Bus.X64.LayoutOf.Tail.Tree (eF shut)
open ProverAsm.Model.Layout

public section

theorem ckIx : ((List.range 210).all fun c ↦ decide (ix c =
    if c ∈ stackedBlocksRs 210 then some ((stackedBlocksRs 210).idxOf c) else none)) = true := by decide +kernel
theorem ckNeed : ((List.range 210).all fun c ↦ (need c).all low) = true := by decide +kernel
theorem ckGh : (gsI.all fun j ↦ decide (18 ≤ j) && c1479.rs.all (fun p ↦ decide (p.1 ≠ j)) && stFree (some j) c1479.S) =
    true := by decide +kernel
theorem ckHi : (gsI.all fun j ↦ decide (200 ≤ j)) = true := by decide +kernel
theorem ckMal : toMal = true := by decide +kernel
theorem ckNew : toNewI = true := by decide +kernel
theorem ckOp : eF [] a1 a2' a1.S [] = true := by decide +kernel
theorem ckS2 : (a2'.words.all fun w ↦ simple w.v) = true := by decide +kernel
theorem ckS3 : (a2.words.all fun w ↦ simple w.v) = true := by decide +kernel
theorem ckP1 : a1.words.contains (sp 16 (.var 96)) = true := by decide +kernel
theorem ckP2 : a1.words.contains (sp 672 (.var 96)) = true := by decide +kernel
theorem ckP3 : a1.words.contains (sp 8 (.var 90)) = true := by decide +kernel
theorem ckR1 : a1.S.reg .r12 = some (.var 90) := by decide +kernel
theorem ckR2 : a1.S.reg .rbx = some (.var 97) := by decide +kernel
theorem ckLoop : toLoop = true := by decide +kernel
theorem ckW2 : a2.words.all low = true := by decide +kernel
theorem ckEnd : (treeI.all (fun p ↦ decide ((pC (hd 210) a2.words).rs[p.2]?.map (·.1) = some p.1)) &&
    eF (shut treeI) (pC (hd 210) a2.words) c1840 (pC (hd 210) a2.words).S []) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.Tail.Search
