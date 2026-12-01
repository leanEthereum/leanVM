module

public import X86.Pilot.TWPCPre

/-!
# `write_pairs`' task semantics from `pair_values`: `pair_values`' precondition at a call (`pre_of`)
-/

namespace X86.Pilot.TWPC

open X86 X86.Sym X86.Pilot.PairValuesModel

@[expose] public section

variable [XHostV] {c c0 : MachineData}

/-- **`pair_values`' precondition** at a call `c` as the call `c0`, in its frame. -/
theorem pre_of (hS : Same c c0) (hR : Req c0) (hF : Frame c c0) : Pre c := by
  have kN := hF.kN
  have oN := hF.oN
  have kw := hF.kNw
  have r0 := hF.r0
  have sp := hF.sp
  unfold NoWrap at kw
  have hO : outP c = rspOf c + BitVec.ofNat 64 184 := hF.rdi
  have hin : ∀ {a : BitVec 64} {n j : Nat}, NoWrap a n → j < n → InRange a n (a + BitVec.ofNat 64 j) :=
    fun hnw hj => inR hj (by unfold NoWrap at hnw; omega)
  have rnw := hF.rNw
  refine ⟨hF.sp, fun j hj => hF.kMap j (by omega), by unfold NoWrap Wb; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [e_src hS]; exact roOf hS hR hF m_src (by decide), by rw [e_sm hS]; exact roOf hS hR hF m_sm (by decide),
    by rw [e_sm hS, hS.word m_sm (by decide)]; exact hR.wLo,
    by rw [e_sm hS, hS.word0 m_sm (by decide)]; exact roOf hS hR hF m_wts (by decide),
    fun j hj => (hS.get m_t1 (by simpa using hj)).trans (hR.t1At j hj), roOf hS hR hF m_t1 (by decide), hR.t1Al,
    fun j hj => (hS.get m_t2 (by simpa using hj)).trans (hR.t2At j hj), roOf hS hR hF m_t2 (by decide), hR.t12,
    roOf hS hR hF m_tg (by decide), by rw [hS.word0 m_tg (by decide)]; exact hR.tg0,
    by rw [hS.word m_tg (by decide)]; exact hR.tg1, ?_, ?_, ?_, ?_, hF.df⟩
  · rw [hO]
    intro j hj
    rw [show rspOf c + BitVec.ofNat 64 184 + BitVec.ofNat 64 j =
      rspOf c - BitVec.ofNat 64 12224 + BitVec.ofNat 64 (12408 + j) by bv_omega]
    exact hF.kMap _ (by omega)
  · rw [hO]
    unfold NoWrap
    omega
  · rw [hO]
    unfold Apart Wb
    omega
  · rw [e_rowsP hS, e_rowsN hS]
    exact hF.rMap
  · rw [e_rowsP hS, e_rowsN hS]
    exact rnw
  · rw [e_rowsP hS, e_rowsN hS]
    exact apart_of_notIn (by omega) (by decide) rnw fun j hj hw => hF.kOut _ (hin rnw hj) (wb_in hw)
  · rw [e_rowsP hS, e_rowsN hS, hO]
    exact apart_of_notIn (by omega) (by decide) rnw fun j hj hw => hF.kOut _ (hin rnw hj) (Frame.out_in hF hw)
  · intro htc
    have ht := (e_tab hS).mp htc
    have hb := hR.bound ht
    exact ⟨by rw [e_tblP hS, e_tblN hS]; exact roOf hS hR hF (m_tbl ht) (by omega),
      by rw [e_pN hS, e_rowsN hS, e_tblN hS]; exact hb, by rw [e_src hS]; exact hR.al ht⟩
  · intro htc
    have ht : ¬IsTab c0 := fun h => htc ((e_tab hS).mpr h)
    exact ⟨by rw [e_layP hS]; exact roOf hS hR hF (m_lay ht) (by decide),
      by rw [e_l0 hS ht]; exact roOf hS hR hF (m_hdr ht) (by decide),
      by rw [e_src hS, e_layP hS]; exact hR.sl ht, by rw [e_src hS, e_l0 hS ht]; exact hR.sh ht,
      by rw [e_layP hS, e_l0 hS ht]; exact hR.lh ht, by rw [e_nb hS ht]; exact hR.nb0 ht,
      by rw [e_foldP hS]; exact roOf hS hR hF (m_fold ht) (by decide)⟩
  · intro htc hs hw
    have ht : ¬IsTab c0 := fun h => htc ((e_tab hS).mpr h)
    rw [e_seg hS ht, e_segs hS ht] at hs
    rw [e_gI hS ht, e_wrt hS ht] at hw
    exact ⟨by rw [e_gI hS ht, e_lw hS ht (o := 16) (by decide)]; exact hR.hi ht hs hw,
      by rw [e_lw hS ht (o := 8) (by decide), e_gI hS ht]; exact roOf hS hR hF (m_elem ht hs hw) (by decide),
      by
        rw [e_elW hS ht hs hw (o := 16) (by decide), e_seg hS ht, e_lw hS ht (o := 32) (by decide), e_l1 hS ht]
        exact hR.ho ht hs hw,
      by
        rw [e_elW hS ht hs hw (o := 16) (by decide), e_seg hS ht, e_lw hS ht (o := 32) (by decide), e_l1 hS ht]
        exact hR.hr ht hs hw,
      by rw [e_blkP hS ht hs hw]; exact roOf hS hR hF (m_blk ht hs hw) (by decide),
      by rw [e_rowsN hS]; exact hR.rows ht hs hw⟩
  · intro htc hs hw
    have ht : ¬IsTab c0 := fun h => htc ((e_tab hS).mpr h)
    rw [e_seg hS ht, e_segs hS ht] at hs
    rw [e_gI hS ht, e_wrt hS ht] at hw
    have hl := hR.lt ht hs hw
    exact ⟨by rw [e_seg hS ht, e_padN hS]; exact hl,
      by rw [e_padP hS, e_padN hS]; exact roOf hS hR hF (m_arr ht hs hw) (by omega),
      by rw [e_src hS, e_padP hS, e_padN hS]; exact hR.sp ht hs hw,
      by rw [e_pvN hS hR ht hs hw, e_rowsN hS]; exact hR.len ht hs hw,
      by rw [e_pvP hS hR ht hs hw, e_rowsN hS]; exact roOf hS hR hF (m_pvr ht hs hw) (by omega)⟩

end

end X86.Pilot.TWPC
