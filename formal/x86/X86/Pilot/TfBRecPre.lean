module

public import X86.Pilot.TfBFreeStep

/-!
# `transform_block`: the recursive call's precondition

At the call for chunk `j` (RSP at `Bm`, the arguments pushed at 8..40): the callee's `Pre`, its depth `r - g`
(`recPre`). Every range of the callee is part of the caller's (`Ap.to`).
-/

namespace X86.Pilot.TfB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TransformCache X86.Pilot.LeafHash
open X86.Pilot.HashManyCall

@[expose] public section

section
variable [AllocModel] [XHostV]

omit [XHostV] in
/-- A read-only range of the caller is one of the callee, whose ranges are parts of the caller's. -/
theorem Ap.to {m m' : MachineData} {a : BitVec 64} {n : Nat} (h : Ap m a n) (hk : Kept m.dmem m'.dmem)
    (hb : (blkOf m).toNat ≤ (blkOf m').toNat ∧ (blkOf m').toNat + 8 * lenOf m' ≤ (blkOf m).toNat + 8 * lenOf m)
    (ho : (outOf m).toNat ≤ (outOf m').toNat ∧ (outOf m').toNat + oN m' ≤ (outOf m).toNat + oN m)
    (hw : (W m).toNat ≤ (W m').toNat ∧ (W m').toNat + wN m' ≤ (W m).toNat + wN m) : Ap m' a n :=
  ⟨h.map.of_kept hk, h.nw, apart_sub h.b (Nat.le_refl _) (Nat.le_refl _) hb.1 hb.2,
    apart_sub h.o (Nat.le_refl _) (Nat.le_refl _) ho.1 ho.2, apart_sub h.w (Nat.le_refl _) (Nat.le_refl _) hw.1 hw.2,
    h.g⟩

/-- **The recursive call's precondition**, for chunk `j`. -/
theorem recPre {m m' : MachineData} (hpre : Pre m) {j : Nat} (hj : j < cnt m) (hr1 : 1 ≤ rOf m)
    (hsp : rspOf m' = Bm m) (hdi : m'.regs.get64 .rdi = selfOf m)
    (hsi : m'.regs.get64 .rsi = blkAt m (j * subOf m)) (hdx : m'.regs.get64 .rdx = BitVec.ofNat 64 (subOf m))
    (hcx : m'.regs.get64 .rcx = outOf m + BitVec.ofNat 64 (32 * (j * rowsC m)))
    (h8 : m'.regs.get64 .r8 = BitVec.ofNat 64 (rowsC m)) (h9 : m'.regs.get64 .r9 = BitVec.ofNat 64 (nnOf m))
    (hw8 : X86.word m'.dmem (Bm m + BitVec.ofNat 64 8) = BitVec.ofNat 64 (layOf m + gOf m))
    (hw24 : X86.word m'.dmem (Bm m + BitVec.ofNat 64 24) = cloOf m)
    (hw32 : X86.word m'.dmem (Bm m + BitVec.ofNat 64 32) = vtOf m)
    (hf : SameOutside m.dmem m'.dmem (Fr m)) (hk : Kept m.dmem m'.dmem) (hdf : m'.df = m.df) :
    Pre m' ∧ rOf m' = rOf m - gOf m ∧ (1 ≤ rOf m - gOf m → layOf m' = layOf m + gOf m) := by
  have g := hpre.geo
  have gs := g.sp
  have gw := g.w
  have gb := g.b
  have gws := g.ws
  have gt := g.top
  have hsub := hpre.sub
  have hs1 := hsub.2.2.2.2
  have hlen := hpre.lenLt
  have hrl := hpre.rLt
  have hnn := hpre.nn1
  have hg1 : 1 ≤ gOf m := by unfold gOf; omega
  have hgr : gOf m ≤ rOf m := Nat.min_le_left _ _
  have hsl : subOf m * j + subOf m ≤ lenOf m := hpre.slot hj
  have hlenN : lenOf m' = subOf m := by show (m'.regs.get64 .rdx).toNat = _; rw [hdx]; exact toN (by omega)
  have hnnN : nnOf m' = nnOf m := by show (m'.regs.get64 .r9).toNat = _; rw [h9]; exact toN (BitVec.isLt _)
  have hr' : rOf m' = rOf m - gOf m := by
    show Nat.log2 (lenOf m' / nnOf m') = _
    rw [hlenN, hnnN]; unfold subOf
    rw [Nat.mul_div_cancel_left _ (by omega), Nat.log2_two_pow]
  have hpw : 2 ^ (rOf m - gOf m) * 2 ^ gOf m = 2 ^ rOf m := by rw [← Nat.pow_add]; congr 1; omega
  have hrc : rowsC m * cnt m = 2 ^ rOf m := hpw
  have hjr : j * rowsC m + rowsC m ≤ 2 ^ rOf m := by
    rw [← hrc, ← Nat.succ_mul, Nat.mul_comm (rowsC m)]; exact Nat.mul_le_mul_right _ hj
  have hrc1 : 1 ≤ rowsC m := Nat.two_pow_pos _
  have hpr : 2 ^ rOf m < 2 ^ 60 := Nat.pow_lt_pow_right (by omega) hrl
  have hoN' : oN m' = 32 * rowsC m := by unfold oN; rw [hr']; rfl
  have hol : olOf m' = rowsC m := by show (m'.regs.get64 .r8).toNat = _; rw [h8]; exact toN (by omega)
  have hbN := hpre.bNw
  have hoNw := hpre.oNw
  unfold NoWrap at hbN hoNw
  have hoNm : oN m = 32 * 2 ^ rOf m := rfl
  have hb' : (blkOf m').toNat = (blkOf m).toNat + 8 * (j * subOf m) := by
    show (m'.regs.get64 .rsi).toNat = _
    rw [hsi]; unfold blkAt; rw [toNat_add_ofNat _ _ (by rw [Nat.mul_comm j]; omega)]
  have ho' : (outOf m').toNat = (outOf m).toNat + 32 * (j * rowsC m) := by
    show (m'.regs.get64 .rcx).toNat = _
    rw [hcx, toNat_add_ofNat _ _ (by omega)]
  have hwsz : wsz m' + 176 ≤ wsz m := by unfold wsz; rw [hr']; omega
  have hspN : (rspOf m').toNat = (rspOf m).toNat - 176 := by rw [hsp, gb]
  have hW' : (W m').toNat = (rspOf m).toNat - 176 - wsz m' := by
    unfold W; rw [toNat_below (by rw [hspN]; omega), hspN]
  have hBk : (blkOf m).toNat ≤ (blkOf m').toNat ∧ (blkOf m').toNat + 8 * lenOf m' ≤ (blkOf m).toNat + 8 * lenOf m :=
    ⟨by omega, by rw [hb', hlenN, Nat.mul_comm j]; omega⟩
  have hOk : (outOf m).toNat ≤ (outOf m').toNat ∧ (outOf m').toNat + oN m' ≤ (outOf m).toNat + oN m :=
    ⟨by omega, by rw [ho', hoN']; unfold oN; omega⟩
  have hWk : (W m).toNat ≤ (W m').toNat ∧ (W m').toNat + wN m' ≤ (W m).toNat + wN m :=
    ⟨by omega, by rw [hW']; unfold wN; omega⟩
  have hapt : ∀ {a : BitVec 64} {n : Nat}, Ap m a n → Ap m' a n := fun h => h.to hk hBk hOk hWk
  have hself : selfOf m' = selfOf m := hdi
  have hly : 1 ≤ rOf m - gOf m → layOf m' = layOf m + gOf m := fun h1 => by
    have hb := hpre.rowLy (rOf m - 1) (by omega)
    have := (X86.word m.dmem (selfOf m + BitVec.ofNat 64 16) - startAt m.dmem (selfOf m)
      (layOf m + (rOf m - 1))).isLt
    show (X86.word m'.dmem (rspOf m' + 8#64)).toNat = _
    rw [hsp, hw8]; exact toN (by omega)
  have hclo : cloOf m' = cloOf m := by show X86.word m'.dmem (rspOf m' + 24#64) = _; rw [hsp]; exact hw24
  have hvt : vtOf m' = vtOf m := by show X86.word m'.dmem (rspOf m' + 32#64) = _; rw [hsp]; exact hw32
  have hhs : hsOf m' = hsOf m := by unfold hsOf; rw [hclo]; exact hpre.clo.word0 hpre hf (by omega)
  have hst := self_words hpre hf
  have hrb : rbOf m'.dmem (hsOf m) = 8 * nnOf m := by
    unfold rbOf; rw [hpre.hs.word hpre hf (o := 200) (by omega)]; exact hpre.rb
  have him : imOf m'.dmem (hsOf m) = imOf m.dmem (hsOf m) := by
    unfold imOf; rw [hpre.hs.word hpre hf (o := 208) (by omega)]
  have hle : 2 ^ (rOf m - gOf m) ≤ 2 ^ rOf m := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hpre.top, hdf.trans hpre.df, ?_, ?_, ?_, ?_, hapt hpre.tb,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hpre.tabsKeep hf, hpre.tW.mono hWk.1 hWk.2, hpre.tO.mono hOk.1 hOk.2,
    hpre.tB.mono hBk.1 hBk.2, hpre.tG⟩, hr', hly⟩
  · rw [hnnN]; exact hnn
  · rw [hlenN, hnnN, hr']; rfl
  · rw [hlenN]; omega
  · rw [hol, hr']; rfl
  · exact (mapped_sub hpre.bMap hpre.bNw hBk.1 hBk.2).of_kept hk
  · unfold NoWrap; omega
  · exact (mapped_sub hpre.oMap hpre.oNw hOk.1 hOk.2).of_kept hk
  · unfold NoWrap; omega
  · exact apart_sub hpre.bo hBk.1 hBk.2 hOk.1 hOk.2
  · rw [hspN]; omega
  · rw [hspN]; have := hpre.al; omega
  · exact (mapped_sub hpre.wMap hpre.wNw hWk.1 hWk.2).of_kept hk
  · have := hpre.wNw; unfold NoWrap at this ⊢; omega
  · exact apart_sub hpre.wG hWk.1 hWk.2 (Nat.le_refl _) (Nat.le_refl _)
  · exact apart_sub hpre.bW hBk.1 hBk.2 hWk.1 hWk.2
  · exact apart_sub hpre.oW hOk.1 hOk.2 hWk.1 hWk.2
  · exact apart_sub hpre.bG hBk.1 hBk.2 (Nat.le_refl _) (Nat.le_refl _)
  · exact apart_sub hpre.oG hOk.1 hOk.2 (Nat.le_refl _) (Nat.le_refl _)
  · rw [hself]; exact hapt hpre.self
  · intro i hi
    rw [hr'] at hi
    rw [hself, hly (by omega), (hst (layOf m + gOf m + i)).2.1, Nat.add_assoc]
    exact hapt (hpre.rows (gOf m + i) (by omega))
  · intro i hi
    rw [hr'] at hi
    rw [hself, hly (by omega), (hst (layOf m + gOf m + i)).1, (hst (layOf m + gOf m + i)).2.2, Nat.add_assoc]
    exact hpre.rowSt (gOf m + i) (by omega)
  · intro i hi
    rw [hr'] at hi
    rw [hself, hly (by omega), (hst (layOf m + gOf m + i)).1, (hst (layOf m + gOf m + i)).2.2, Nat.add_assoc]
    exact hpre.rowLy (gOf m + i) (by omega)
  · rw [hpre.tb.word0 hpre hf (by omega)]; exact hpre.g0
  · rw [hpre.tb.word hpre hf (o := 8) (by omega)]; exact hpre.g1
  · rw [hclo]; exact hapt hpre.clo
  · rw [hvt]; exact hapt hpre.vt
  · rw [hvt]; exact (hpre.vt.word hpre hf (o := 40) (by omega)).trans hpre.vcl
  · rw [hhs]; exact hapt hpre.hs
  · rw [hhs, hrb, hnnN]
  · rw [hhs, hrb, him]; exact hpre.rb ▸ hpre.rbI
  · rw [hhs, him, hr']
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hle) hpre.l63
  · rw [hoN']; have := hpre.o63; rw [hoNm] at this
    have : rowsC m ≤ 2 ^ rOf m := hle
    omega

end

end

end X86.Pilot.TfB
