module

public import X86.Pilot.ADFam0

/-!
# `aggregate_deferred_claims`'s dot products: a range's entry

On a range's entry the closure, `width` and the slice read as at `dispatch`'s entry (`same`), and the task's
precondition holds (`pre_of`).
-/

namespace X86.Pilot.ADFam

open X86 X86.Sym X86.Pilot.DispatchKit

@[expose] public section

section
variable [XHostV] {a : Addr} {dv : Nat → BitVec 128} {m m1 : MachineData} {s e : Nat}

/-- **What the task reads**, on a range's entry. -/
structure Same (a : Addr) (m1 : MachineData) (s e : Nat) : Prop where
  clo : DotRowsTask.clOf m1 = a.C
  rows : DotRowsTask.rowsOf m1 = a.R
  rlen : DotRowsTask.rlenOf m1 = BitVec.ofNat 64 (1024 * a.nr)
  wp : DotRowsTask.wpOf m1 = a.Wd
  hdr : DotRowsTask.hdrOf m1 = a.Hd
  outB : DotRowsTask.outBOf m1 = a.P
  w : DotRowsTask.wOf m1 = BitVec.ofNat 64 1024
  wtp : DotRowsTask.wtpOf m1 = a.Lp
  wl : DotRowsTask.wlOf m1 = BitVec.ofNat 64 1024
  n : DotRowsTask.nOf m1 = 1024
  s : DotRowsTask.sOf m1 = s
  e : DotRowsTask.eOf m1 = e

omit [XHostV] in
theorem same (h : DAt a m) (hi : TaskIn (fam a dv) m s e m1) (hs : s < e) (he : e ≤ a.nr) : Same a m1 s e := by
  have ag : ∀ p, RO a p → m1.dmem.get? p = m.dmem.get? p := fun p hp => hi.shared p (.inl hp)
  have hc : DotRowsTask.clOf m1 = a.C := hi.data.trans h.rd
  have cw : ∀ o, o + 8 ≤ 40 → word m1.dmem (a.C + BitVec.ofNat 64 o) = word m.dmem (a.C + BitVec.ofNat 64 o) :=
    fun o ho => word_of_agree h.cN ho fun p hp => ag p (.inl hp)
  have c0 := cw 0 (by decide)
  rw [BitVec.add_zero] at c0
  have hw := word_of_agree (o := 0) h.wN (by decide) fun p hp => ag p (.inr (.inl hp))
  have hh0 := word_of_agree (o := 0) h.hN (by decide) fun p hp => ag p (.inr (.inr (.inl hp)))
  have hh8 := word_of_agree (o := 8) h.hN (by decide) fun p hp => ag p (.inr (.inr (.inl hp)))
  rw [BitVec.add_zero] at hw hh0
  have hnr := h.nr
  have rw' : DotRowsTask.wpOf m1 = a.Wd := by
    unfold DotRowsTask.wpOf; rw [hc, cw 16 (by decide), h.c16]
  have rh : DotRowsTask.hdrOf m1 = a.Hd := by
    unfold DotRowsTask.hdrOf; rw [hc, cw 24 (by decide), h.c24]
  have rwo : DotRowsTask.wOf m1 = BitVec.ofNat 64 1024 := by unfold DotRowsTask.wOf; rw [rw', hw, h.w0]
  have rwl : DotRowsTask.wlOf m1 = BitVec.ofNat 64 1024 := by unfold DotRowsTask.wlOf; rw [rh, hh8, h.h8]
  have hst := hi.start
  have hsp := hi.stop
  refine ⟨hc, ?_, ?_, rw', rh, ?_, rwo, ?_, rwl, ?_, ?_, ?_⟩
  · unfold DotRowsTask.rowsOf; rw [hc, c0, h.c0]
  · unfold DotRowsTask.rlenOf; rw [hc, cw 8 (by decide), h.c8]
  · unfold DotRowsTask.outBOf; rw [hc, cw 32 (by decide), h.c32]
  · unfold DotRowsTask.wtpOf; rw [rh, hh0, h.h0]
  · unfold DotRowsTask.nOf; rw [rwo, rwl]; rfl
  · unfold DotRowsTask.sOf; rw [show m1.regs.get64 .rsi = _ from hst, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show s < 2 ^ 64 by omega)
  · unfold DotRowsTask.eOf; rw [show m1.regs.get64 .rdx = _ from hsp, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show e < 2 ^ 64 by omega)

omit [XHostV] in
/-- A sub-range of the output apart from what the output is apart from. -/
theorem out_apart (h : DAt a m) (hs : s < e) (he : e ≤ a.nr) {b : BitVec 64} {k : Nat}
    (hA : Apart a.P (16 * a.nr) b k) : Apart (a.P + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) b k := by
  obtain ⟨e1, -⟩ := out_sub h hs he
  unfold Apart at hA ⊢
  rw [e1]
  omega

omit [XHostV] in
/-- **The task's precondition** on a range's entry. -/
theorem pre_of (h : DAt a m) (hi : TaskIn (fam a dv) m s e m1) (hs : s < e) (he : e ≤ a.nr) :
    DotRowsTask.Pre m1 := by
  have hS := same h hi hs he
  have ag : ∀ p, RO a p → m1.dmem.get? p = m.dmem.get? p := fun p hp => hi.shared p (.inl hp)
  have agO : ∀ p, InRange (a.P + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) p → m1.dmem.get? p = m.dmem.get? p :=
    fun p hp => hi.shared p (.inr hp)
  have hk := hi.stack
  have knw := stack_nw hk
  obtain ⟨klo, -, kmap⟩ := hk
  have kA : ∀ (b : BitVec 64) (n : Nat), 0 < n → (∀ p, InRange b n p → RO a p ∨
      InRange (a.P + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) p) → Apart (DotRowsTask.G m1) 208 b n :=
    fun b n hn0 hin => apart_of_notIn (by decide) hn0 fun p hp hb => hi.apart p hp (hin p hb)
  obtain ⟨e1, onw⟩ := out_sub h hs he
  have hout : DotRowsTask.outR m1 = a.P + BitVec.ofNat 64 (16 * s) := by
    unfold DotRowsTask.outR DotRowsTask.outAt; rw [hS.outB, hS.s]
  have hoN : DotRowsTask.oN m1 = 16 * (e - s) := by unfold DotRowsTask.oN; rw [hS.s, hS.e]
  have hnr := h.nr
  have hR8 : 8 * (DotRowsTask.rlenOf m1).toNat = 8192 * a.nr := by
    rw [hS.rlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 1024 * a.nr < 2 ^ 64 by omega)]; omega
  have h16 : 16 * DotRowsTask.nOf m1 = 16384 := by rw [hS.n]
  have hs0 : 0 < 16 * (e - s) := by omega
  refine ⟨fun i h1 h2 => ?_, klo, hi.align, kmap, knw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS.s] at h1; rw [hS.e] at h2
    rw [hS.w, hS.rlen, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 1024 * a.nr < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 1024 < 2 ^ 64 by decide)]
    have : i + 1 ≤ a.nr := by omega
    have := Nat.mul_le_mul_left 1024 this
    omega
  · rw [hS.clo]; exact mapped_of_agree h.cM h.cN fun p hp => ag p (.inl hp)
  · rw [hS.clo]; exact h.cN
  · rw [hS.clo]; exact kA _ _ (by decide) fun p hp => .inl (.inl hp)
  · rw [hS.wp]; exact mapped_of_agree h.wM h.wN fun p hp => ag p (.inr (.inl hp))
  · rw [hS.wp]; exact h.wN
  · rw [hS.wp]; exact kA _ _ (by decide) fun p hp => .inl (.inr (.inl hp))
  · rw [hS.hdr]; exact mapped_of_agree h.hM h.hN fun p hp => ag p (.inr (.inr (.inl hp)))
  · rw [hS.hdr]; exact h.hN
  · rw [hS.hdr]; exact kA _ _ (by decide) fun p hp => .inl (.inr (.inr (.inl hp)))
  · rw [hS.wp, hS.hdr]; exact h.wh
  · rw [hS.wtp, h16]; exact mapped_of_agree h.lM h.lN fun p hp => ag p (.inr (.inr (.inr (.inl hp))))
  · rw [hS.wtp, h16]; exact h.lN
  · rw [hS.wtp, h16]; exact kA _ _ (by decide) fun p hp => .inl (.inr (.inr (.inr (.inl hp))))
  · rw [hS.rows, hR8]; exact mapped_of_agree h.rM h.rN fun p hp => ag p (.inr (.inr (.inr (.inr hp))))
  · rw [hS.rows, hR8]; exact h.rN
  · rw [hS.rows, hR8]; exact kA _ _ (by omega) fun p hp => .inl (.inr (.inr (.inr (.inr hp))))
  · rw [hS.wtp, h16, hS.rows, hR8]; exact h.lr
  · rw [hout, hoN]
    refine mapped_of_agree (fun i hi' => ?_) onw agO
    have := h.oM (16 * s + i) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [hout, hoN]; exact onw
  · rw [hout, hoN]; exact kA _ _ hs0 fun p hp => .inr hp
  · rw [hout, hoN, hS.wp]; exact out_apart h hs he h.oW
  · rw [hout, hoN, hS.hdr]; exact out_apart h hs he h.oH
  · rw [hout, hoN, hS.wtp, h16]; exact out_apart h hs he h.oL
  · rw [hout, hoN, hS.rows, hR8]; exact out_apart h hs he h.oR

end

end

end X86.Pilot.ADFam
