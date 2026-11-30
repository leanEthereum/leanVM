module

public import X86.Pilot.Tab19ImgProgram
public import X86.Pilot.SweepGF2Program

/-!
# `grind` for nonzero bits in the program, its tables from the image

`GrindN.PreImg'`: `GrindN.PreImg` (no round-constant table) with `grind_from`'s extras of `GrindN.Pre'` (the
single-thread ambient state among them), the mask tables' bytes from the loaded image and their alignment from
`ImageFacts2.Aligned`. `proverGrindNImg'` is `proverGrindN'` under it.
-/

namespace X86.Pilot.GrindN

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ProverTr
open X86.Pilot.KeccakF (rcL tbl)
open X86.Pilot.PermuteAvx2 (m0L m1L)

@[expose] public section

section

variable [AllocModel] [XHost]

/-- `Pre'` with no table: `PreImg`, `dispatch`'s `D` bytes within `K`, a passing nonce below `2 ^ 64 - 1`, no
registry entry at an address that is not data memory, the mask tables not wrapping and apart from the stack window,
the registry, the round constants and each other, the single-thread ambient state over the window. -/
structure PreImg' (K D : Nat) (m : MachineData) : Prop where
  pre : PreImg K m
  kG : D + 3696 ≤ K
  ex : ∃ n, n + 1 < 2 ^ 64 ∧ passes (tIn m) (bitsOf m) n
  reg0 : ∀ q, m.dmem.get? q = none → live m.dmem q = none
  rcG : Apart (tbl rcL) 192 base size
  m0Nw : NoWrap (tbl m0L) 32
  m1Nw : NoWrap (tbl m1L) 32
  m0W : Apart (tbl m0L) 32 (W (K + 32) m) (stack + K + 40)
  m1W : Apart (tbl m1L) 32 (W (K + 32) m) (stack + K + 40)
  m0G : Apart (tbl m0L) 32 base size
  m1G : Apart (tbl m1L) 32 base size
  rcM0 : Apart (tbl rcL) 192 (tbl m0L) 32
  rcM1 : Apart (tbl rcL) 192 (tbl m1L) 32
  m0M1 : Apart (tbl m0L) 32 (tbl m1L) 32
  amb : Amb (stack + (K + 32)) m

theorem PreImg'.toPre' {K D : Nat} {m : MachineData} (h : PreImg' K D m) (hal : ImageFacts2.Aligned) :
    Pre' K D m where
  pre := h.pre.toOld
  kG := h.kG
  ex := h.ex
  reg0 := h.reg0
  rcG := h.rcG
  m0At := (ImageFacts.permute_masks h.pre.img).1
  m0Nw := h.m0Nw
  m0Al := hal.m0
  m1At := (ImageFacts.permute_masks h.pre.img).2
  m1Nw := h.m1Nw
  m1Al := hal.m1
  m0W := h.m0W
  m1W := h.m1W
  m0G := h.m0G
  m1G := h.m1G
  rcM0 := h.rcM0
  rcM1 := h.rcM1
  m0M1 := h.m0M1
  amb := h.amb

end

/-- **`proverGrindN'`, its tables from the image**: `grind` for `0 < bits < 64` under `PreImg'`, given
`fold_reduce`'s contract, the pool task's label below `2 ^ 32` and the data labels' alignments. -/
theorem proverGrindNImg' [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {K D : Nat}
    (hD : 192 ≤ D) (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32)
    (hal : ImageFacts2.Aligned)
    (hFoldReduceX : ∀ (_ : Alloc.Libc) {D : Nat} (_ : DispatchKit.DispatchSpecI D), 192 ≤ D →
      Spec (Host.addrOf X86.Code.F.Stable_parallel_fold_reduce_e8bfc546.offset) (FoldReduce.Pre D) (GFr.FRPost D)) :
    Spec (Host.addrOf X86.Code.F.Grind_ce796b59.offset) (PreImg' K D) (Post K) :=
  (_root_.X86.Pilot.proverGrindN' (hFoldReduceX := hFoldReduceX) h hlibc hD hz).pre fun _ hm => hm.toPre' hal

end

end X86.Pilot.GrindN
