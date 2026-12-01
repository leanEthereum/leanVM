module

public import X86.Pilot.ExecClosureDefs

/-!
# `execute_scalars`' error closures: `ExecError::new`'s precondition at the call

At the call RSP is 80 below the entry, RDI `out`, RSI the program, RCX the fault's copy 64 below the entry; the walk
wrote only the 80 bytes below the entry (`At1`). `callPre` gives `ExecError::new`'s precondition there, its model
reading as at `view m pc` (`agree1`).
-/

namespace X86.Pilot.ExecClosure

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.ExecErrorNew (outOf progOf ctxOf pcOf fpOf cntOf nameP nameL slOf lineA SrcOk Zc)

@[expose] public section

variable [XHostV] [AllocModel]

/-- At `ExecError::new`'s entry: RSP 80 below the entry, the arguments, the 80 bytes below the entry the only ones
written. -/
structure At1 (pc : BitVec 64) (m m1 : MachineData) : Prop where
  sp : rspOf m1 = rspOf m - BitVec.ofNat 64 80
  di : reg m1 .rdi = outOf m
  si : reg m1 .rsi = progOf m
  pc : pcOf m1 = pc.toNat % 2 ^ 32
  cx : reg m1 .rcx = rspOf m - BitVec.ofNat 64 64
  fr : SameOutside m.dmem m1.dmem (InRange (rspOf m - BitVec.ofNat 64 80) 80)
  kept : Kept m.dmem m1.dmem
  df : m1.df = m.df

omit [XHostV] in
theorem wr64 {pc : BitVec 64} {m m1 : MachineData} (h1 : At1 pc m m1) : WR 64 m1 = WR 144 m := by
  unfold WR
  rw [h1.sp, BitVec.sub_sub, ← BitVec.ofNat_add, show 80 + (stack + 32 + 64) = stack + 32 + 144 by omega]

omit [XHostV] [AllocModel] in
theorem zc1 {pc : BitVec 64} {m m1 : MachineData} (h1 : At1 pc m m1) : Zc m1 = Zw m := by
  unfold Zc Zw
  rw [h1.sp, BitVec.sub_sub, ← BitVec.ofNat_add]

section
variable {pc box : BitVec 64} {m m1 : MachineData} (hpre : Pre pc box m) (h1 : At1 pc m m1)
include hpre h1

omit h1 in
/-- The stack's places as numbers. -/
theorem nums : (WR 144 m).toNat = (rspOf m).toNat - (stack + 176) ∧ stack + 176 ≤ (rspOf m).toNat ∧
    (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧ (Zw m).toNat = (rspOf m).toNat - 184 := by
  have hs := hpre.stk
  have := hs.sp
  have w := hs.wNw
  unfold NoWrap at w
  refine ⟨(hs.nat).1, by omega, by rw [(hs.nat).1] at w; omega, toNat_below hpre.zLo⟩

theorem Src.call {a : BitVec 64} {n : Nat} (h : Src m a n) : SrcOk m1 a n := by
  obtain ⟨hW, hs, hs8, hZ⟩ := nums hpre
  have hw := h.w
  have hz := h.z
  refine ⟨h.map.of_kept h1.kept, h.nw, ?_, ?_, h.g⟩
  · rw [wr64 h1]; exact hw.mono (Nat.le_refl _) (by omega)
  · rw [zc1 h1]; exact hz

omit h1 in
/-- A source's bytes are outside the frame. -/
theorem Src.out {a : BitVec 64} {n : Nat} (h : Src m a n) {x : BitVec 64} (hx : InRange a n x) :
    ¬InRange (rspOf m - BitVec.ofNat 64 80) 80 x := by
  obtain ⟨hW, hs, hs8, hZ⟩ := nums hpre
  have hw := h.w
  have hn := h.nw
  unfold Apart at hw
  unfold NoWrap at hn
  revert hx
  rw [inRange_iff hn, inRange_iff (by rw [toNat_below (by omega)]; omega), toNat_below (by omega)]
  omega

theorem agree1 : Agree m1 (view m pc) := by
  have hP := hpre.prog
  have hF := hpre.fns
  refine ⟨h1.si, h1.pc, hP.nw, hF.nw, fun hl => (hpre.line hl).1.nw, fun x hx => ?_⟩
  refine h1.fr x ?_
  rcases hx with hx | hx | ⟨hl, hx⟩
  · exact Src.out hpre hP hx
  · exact Src.out hpre hF hx
  · exact Src.out hpre (hpre.line hl).1 hx

/-- **`ExecError::new`'s precondition at the call.** -/
theorem callPre : ExecErrorNew.Pre m1 := by
  obtain ⟨hW, hs, hs8, hZ⟩ := nums hpre
  have hA := agree1 hpre h1
  have hk := hpre.stk
  have hsp : (rspOf m1).toNat = (rspOf m).toNat - 80 := by rw [h1.sp, toNat_below (by omega)]
  have hal := hpre.al
  have wM := hk.wMap
  have wN := hk.wNw
  have wG := hk.wG
  have oW := hpre.out.w
  unfold Apart at wG oW
  unfold NoWrap at wN
  have hcx : (ctxOf m1).toNat = (rspOf m).toNat - 64 := by
    unfold ctxOf; rw [h1.cx, toNat_below (by omega)]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsp]; omega
  · rw [wr64 h1]; exact (wM.mono (by omega)).of_kept h1.kept
  · rw [wr64 h1]; exact hk.wNw.mono (by omega)
  · rw [wr64 h1]; exact hk.wG.mono (by omega) (Nat.le_refl _)
  · rw [h1.df]; exact hk.df
  · rw [hsp]; omega
  · rw [hsp]; omega
  · rw [zc1 h1]; exact hpre.zMap.of_kept h1.kept
  · rw [zc1 h1]; exact hpre.zNw
  · rw [zc1 h1]; exact hpre.zG
  · unfold outOf; rw [h1.di]; exact Src.call hpre h1 hpre.out
  · rw [hA.prog]; exact Src.call hpre h1 hpre.prog
  · refine ⟨mapped_sub (wM.of_kept h1.kept) hk.wNw (by omega) (by omega), ?_, ?_, ?_, ?_⟩
    · unfold NoWrap; omega
    · rw [wr64 h1]; unfold Apart; omega
    · rw [zc1 h1]; unfold Apart; omega
    · unfold Apart; omega
  · unfold Apart; rw [hcx, show outOf m1 = outOf m from h1.di]; omega
  · rw [hA.fp, hA.cnt]; exact Src.call hpre h1 hpre.fns
  · rw [hA.cnt]; exact fun j hj => (hA.nameL hj).symm ▸ hpre.nLen j hj
  · rw [hA.cnt]; exact fun j hj => (hA.nameP hj).symm ▸ (hA.nameL hj).symm ▸ Src.call hpre h1 (hpre.names j hj)
  · exact Src.call hpre h1 hpre.anon
  · rw [hA.pc, hA.sl, hA.lineA, hA.prog]
    exact fun hl => ⟨Src.call hpre h1 (hpre.line hl).1, (hpre.line hl).2⟩

end

end

end X86.Pilot.ExecClosure
