module

public import X86.Pilot.LayoutOfMidKit

/-!
# `cpu::layout::layout_of`: the first `table_blocks` call as the calls' state

`TB1` (the flushes' and the count columns' state at the first call) as `TBc` with no side done (`tb1c`): the body's
blocks read through `YM` (their bytes data memory at the turn's base, so off the row and the `Vec<Vec<Coord>>`
buffers, which are fresh at it), the three `Vec<Vec<Coord>>`s as `VVY`.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (nCc)

@[expose] public section

variable [XHost] [AllocModel]

omit [XHost] [AllocModel] in
theorem hv_hs3 (m : MachineData) {d : DataMem} {p : BitVec 64} {n : Nat}
    (h144 : word d (F m + 144#64) = BitVec.ofNat 64 n) (h152 : word d (F m + 152#64) = p)
    (h504 : word d (F m + 504#64) = BitVec.ofNat 64 n) (h512 : word d (F m + 512#64) = p) :
    ∀ i < 3, ∃ h ∈ hs3 m, capAt d h = capAt d (hv m i) ∧ ptrAt d h = ptrAt d (hv m i) := by
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact ⟨F m + 32#64, by simp [hs3], rfl, rfl⟩
  · exact ⟨F m + 80#64, by simp [hs3], rfl, rfl⟩
  · refine ⟨F m + 504#64, by simp [hs3], ?_, ?_⟩
    · unfold capAt; rw [h504]; exact (congrArg BitVec.toNat h144).symm
    · show word d (F m + 504#64 + BitVec.ofNat 64 8) = word d (F m + BitVec.ofNat 64 144 + BitVec.ofNat 64 8)
      rw [off2, off2]
      exact h512.trans h152.symm

theorem css_vv {m : MachineData} {t : Nat} {d0 : DataMem} {p : BitVec 64} {k : Nat} {st : MachineState}
    (h : TB1 k m t d0 p st) : ∀ i < 3, VVAt m d0 st.data.dmem (hs3 m) (hv m i) (css m t i) := by
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact h.fs.push
  · exact h.fs.pull
  · exact h.cnt

/-- **The first call as the calls' state.** -/
theorem tb1c {k : Nat} {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {p : BitVec 64}
    {st : MachineState} (h : TB1 k m t d0 p st) : TBc k m t d0 0 st := by
  have fx := h.fs.fx
  have hk0 := fx.k0
  have hmiss := miss_Xk hpre fx.bd hk0
  have hhd := hdr_keep hpre fx.fr hmiss
  have hd0 : ∀ x, (m.dmem.get? x).isSome ∨ (∃ v ∈ vH m, capAt d0 v ≠ 0 ∧ x = ptrAt d0 v) → (d0.get? x).isSome :=
    fun x hx => by
      rcases hx with hx | ⟨v, hv', hc, rfl⟩
      · exact hk0 x hx
      · obtain ⟨-, -, -, hb4⟩ := fx.bd.buf v hv'
        obtain ⟨-, -, hm, -, -, -⟩ := hb4 hc
        have := hm 0 (by omega); rwa [BitVec.add_zero] at this
  have hbd : Body m st.data.dmem t := Body.keep hpre fx.bd fx.fr hmiss fx.cf.kept fun x hx => fx.lv x (hd0 x hx)
  have hvv := css_vv h
  have hhs := hv_hs3 m h.w144 h.w152 h.w504 h.w512
  -- The `Vec<Block>` buffers: as at `d0`, data memory there.
  have hbm : ∀ i < 3, capAt st.data.dmem (vo m i) ≠ 0 →
      Mapped d0 (ptrAt st.data.dmem (vo m i)) (capAt st.data.dmem (vo m i) * 80) := fun i hi hc => by
    have e := hhd _ (vo_vH m hi)
    rw [e.1] at hc
    rw [e.1, e.2]
    obtain ⟨-, -, -, hb4⟩ := fx.bd.buf _ (vo_vH m hi)
    exact (hb4 hc).2.2.1
  have hvf : ∀ i < 3, capAt st.data.dmem (hv m i) ≠ 0 →
      ∀ j < capAt st.data.dmem (hv m i) * 24, d0.get? (ptrAt st.data.dmem (hv m i) + BitVec.ofNat 64 j) = none :=
    fun i hi hc => ((hvv i hi).own hc).2.2.2.2.2
  have hYn : ∀ a, Yn m d0 st.data.dmem (hs3 m) a → YM m 0 st.data.dmem a := fun a ⟨y1, y2, y3, y4, y5⟩ =>
    ⟨fresh_of_kept hk0 y1, y2, y3, y4, fun i hi hc => notIn_fresh (hbm i hi hc) y1, fun i hi _ hc => by
      obtain ⟨h', hh', e1, e2⟩ := hhs i hi
      rw [← e1, ← e2]
      exact y5 h' hh' (by rw [e1]; exact hc)⟩
  have hYc : ∀ a, Yc m d0 a → YM m 0 st.data.dmem a := fun a ⟨y1, y2, y3, y4⟩ => by
    have hx : ¬Xk m d0 a := fun hx => (hmiss a hx).1 ⟨y1, y2, y3, y4⟩
    have hs : (st.data.dmem.get? a).isSome := by rw [fx.fr a hx]; exact y2
    refine ⟨y1, hs, y3, notIn_some h.fs.row.f0 y2, fun i hi hc => ?_, fun i hi _ hc => notIn_some (hvf i hi hc) y2⟩
    have e := hhd _ (vo_vH m hi)
    rw [e.1] at hc
    rw [e.1, e.2]
    exact y4 _ (vo_vH m hi) hc
  have hbl : ∀ i < 3, BlocksAt st.data.dmem (YM m 0 st.data.dmem) (vo m i) (sideB m t 0 i) := by
    intro i hi
    rw [sideB_zero]
    have hb0 : BlocksAt d0 (Yc m d0) (vo m i) (oldB m t i) := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · exact fx.bd.push
      · exact fx.bd.pull
      · exact fx.bd.count
    obtain ⟨hl, hb⟩ := hb0
    obtain ⟨⟨hl', -⟩, -⟩ := (⟨hbd.push, hbd.pull, hbd.count⟩ : _ ∧ _ ∧ _)
    have hlen : lenAt st.data.dmem (vo m i) = lenAt d0 (vo m i) := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · exact hbd.push.1.trans fx.bd.push.1.symm
      · exact hbd.pull.1.trans fx.bd.pull.1.symm
      · exact hbd.count.1.trans fx.bd.count.1.symm
    clear hl'
    refine ⟨hlen.trans hl, fun j hj => ?_⟩
    rw [(hhd _ (vo_vH m hi)).2]
    refine BlockAt.keep fx.fr (hb j hj) (fun o ho hx => ?_) (fun a ha hx => (hmiss a hx).1 ha) hYc
    have hc0 : capAt d0 (vo m i) ≠ 0 := fun e => by
      obtain ⟨b1, -⟩ := fx.bd.buf _ (vo_vH m hi); rw [← hl] at hj; omega
    obtain ⟨b1, -, -, b4⟩ := fx.bd.buf _ (vo_vH m hi)
    obtain ⟨-, -, -, hnw, -, -⟩ := b4 hc0
    unfold NoWrap at hnw
    refine (hmiss _ hx).2.2.1 _ (vo_vH m hi) hc0 ?_
    rw [off2, inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
    omega
  have hrow := h.fs.row
  have hr0 : 0 < rowC m st.data.dmem * 8 := by have := hrow.cap; have := widths_pos h.fs.t6; omega
  have hn := nCc_pos h.fs.t6
  have c2 : capAt st.data.dmem (hv m 2) = nCc t := by
    show (word st.data.dmem (F m + 144#64)).toNat = _
    rw [h.w144]; exact lt64 (by omega)
  have p2 : ptrAt st.data.dmem (hv m 2) = p := by
    unfold PushKit.ptrAt; rw [show hv m 2 = F m + 144#64 from rfl, off2]; exact h.w152
  have a01 := h.fs.ap
  have a2 : ∀ i < 2, capAt st.data.dmem (hv m i) ≠ 0 → Apart (ptrAt st.data.dmem (hv m i))
      (capAt st.data.dmem (hv m i) * 24) (ptrAt st.data.dmem (hv m 2)) (capAt st.data.dmem (hv m 2) * 24) := by
    intro i hi hc
    rw [c2, p2, Nat.mul_comm (nCc t)]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact h.ap.1 (F m + 32#64) (by simp [hs1]) hc
    · exact h.ap.1 (F m + 80#64) (by simp [hs1]) hc
  have hvn : ∀ i < 3, capAt st.data.dmem (hv m i) ≠ 0 →
      NoWrap (ptrAt st.data.dmem (hv m i)) (capAt st.data.dmem (hv m i) * 24) := fun i hi hc =>
    ((hvv i hi).own hc).2.2.2.1
  refine ⟨h.ok, by omega, h.rsp, fx.cf, fx.fw, fx.od, ⟨h.fs.r13, h.rbp, h.r12, h.rbx, h.r14, h.r15⟩, h.w0, h.rdi,
    h.rsi, h.rdx, h.rcx, h.r8, h.r9, ⟨h.fs.t6, by omega, hbl, fun i hi => hbd.buf _ (vo_vH m hi),
      fun i hi j hj hij hc hc' => hbd.ap _ (vo_vH m hi) _ (vo_vH m hj) ?_ hc hc', fun i hi _ => ?_, ?_,
      fun i hi j hj _ hc hc' => fresh_ap (hvf i hi hc) (hvn i hi hc) (by omega) (hbm j hj hc') (by omega), hrow,
      fun i hi _ hc => ?_, fun j hj hc => fresh_ap hrow.f0 hrow.nw hr0 (hbm j hj hc) (by omega),
      (fx.bd.fr.trans fx.fr).mono fun a ha => ha.elim id fun hx => (hmiss a hx).2.2.2, fx.cf.kept,
      fun q hq => (fx.lv q (hk0 q hq)).trans (fx.bd.lv q hq), hk0⟩⟩
  · intro e
    apply hij
    have hF := (geo hpre).2.1
    have h4 := (geo hpre).2.2.2.2.1
    have := congrArg BitVec.toNat e
    unfold vo at this
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
    omega
  · obtain ⟨l1, l2, l3, -, l5, l6⟩ := hvv i hi
    refine ⟨l1, l2, l3, l5, fun j hj => ?_⟩
    obtain ⟨c1, c2', -, c4, c5, c6, c7⟩ := l6 j hj
    exact ⟨c1, c2', c4, c5, fun x hx => hYn _ (c6 x hx), fun x hx => (c7 x hx).mono hYn⟩
  · intro i hi j hj _ _ hij hc hc'
    rcases (show (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i < 2 ∧ j = 2) ∨ (i = 2 ∧ j < 2) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hi2, rfl⟩ | ⟨rfl, hj2⟩
    · exact a01 hc hc'
    · exact apart_symm (a01 hc' hc)
    · exact a2 i hi2 hc
    · exact apart_symm (a2 j hj2 hc')
  · rcases (show i < 2 ∨ i = 2 by omega) with hi2 | rfl
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact h.fs.rp (F m + 32#64) (by simp [hs1]) hc
      · exact h.fs.rp (F m + 80#64) (by simp [hs1]) hc
    · rw [c2, p2, Nat.mul_comm]; exact h.ap.2

end

end X86.Pilot.LayoutOf
