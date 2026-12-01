module

public import X86.Pilot.TWPCVals

/-!
# `write_pairs`' task semantics from `pair_values`: `pair_values`' precondition at a call

`pre_of`: at a call `c` with `Same c c0` and `Req c0`, its frame (12224 bytes below RSP to the result's end, 248 past
RSP) mapped and not wrapping, the result at RSP + 184, the rows mapped, not wrapping and outside the frame, and
`c0`'s objects outside the frame and the rows, `pair_values`' precondition holds.
-/

namespace X86.Pilot.TWPC

open X86 X86.Sym X86.Pilot.PairValuesModel

@[expose] public section

/-- Two ranges with no common byte, both nonempty, are apart. -/
theorem apart_of_notIn {a b : BitVec 64} {n k : Nat} (hn : 0 < n) (hk : 0 < k) (ha : NoWrap a n)
    (h : ∀ i < n, ¬InRange b k (a + BitVec.ofNat 64 i)) : Apart a n b k := by
  unfold NoWrap at ha
  unfold Apart
  refine Classical.byContradiction fun hc => ?_
  simp only [not_or, Nat.not_le] at hc
  rcases Nat.lt_or_ge a.toNat b.toNat with hab | hab
  · refine h (b.toNat - a.toNat) (by omega) ?_
    unfold InRange
    rw [show a + BitVec.ofNat 64 (b.toNat - a.toNat) = b by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega]
    simp only [BitVec.sub_self, BitVec.toNat_zero]
    exact hk
  · refine h 0 hn ?_
    unfold InRange
    rw [BitVec.add_zero, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hab)]
    omega

variable [XHostV] {c c0 : MachineData}

/-- **The call's frame facts.** -/
structure Frame (c c0 : MachineData) : Prop where
  sp : 12224 ≤ (rspOf c).toNat
  kMap : Mapped c.dmem (rspOf c - BitVec.ofNat 64 12224) 12472
  kNw : NoWrap (rspOf c - BitVec.ofNat 64 12224) 12472
  rdi : c.regs.get64 .rdi = rspOf c + BitVec.ofNat 64 184
  rMap : Mapped c.dmem (rowsP c0) (16 * rowsN c0)
  rNw : NoWrap (rowsP c0) (16 * rowsN c0)
  r0 : 0 < rowsN c0
  kOut : ∀ p, InRange (rowsP c0) (16 * rowsN c0) p → ¬InRange (rspOf c - BitVec.ofNat 64 12224) 12472 p
  ro : ∀ o ∈ objs c0, ∀ p, InRange o.1 o.2 p →
    ¬InRange (rspOf c - BitVec.ofNat 64 12224) 12472 p ∧ ¬InRange (rowsP c0) (16 * rowsN c0) p
  df : c.df = false

theorem Frame.kN (hF : Frame c c0) : (rspOf c - BitVec.ofNat 64 12224).toNat = (rspOf c).toNat - 12224 :=
  toNat_below hF.sp

theorem Frame.oN (hF : Frame c c0) : (rspOf c + BitVec.ofNat 64 184).toNat = (rspOf c).toNat + 184 := by
  have := hF.kN
  have := hF.kNw
  unfold NoWrap at this
  exact toNat_add_ofNat _ _ (by omega)

omit [XHostV] in
theorem wb_in {p : BitVec 64} (h : InRange (Wb c) 12248 p) :
    InRange (rspOf c - BitVec.ofNat 64 12224) 12472 p := by
  unfold Wb at h
  unfold InRange at h ⊢
  omega

theorem Frame.out_in (hF : Frame c c0) {p : BitVec 64} (h : InRange (rspOf c + BitVec.ofNat 64 184) 64 p) :
    InRange (rspOf c - BitVec.ofNat 64 12224) 12472 p := by
  have kN := hF.kN
  have oN := hF.oN
  have kw := hF.kNw
  unfold NoWrap at kw
  rw [inRange_iff (by omega), oN] at h
  rw [inRange_iff kw, kN]
  omega

section
variable (hS : Same c c0) (hR : Req c0) (hF : Frame c c0)
include hS hR hF

/-- **An object of `c0` is a read-only object at `c`.** -/
theorem roOf {a : BitVec 64} {n : Nat} (ho : (a, n) ∈ objs c0) (hn : 0 < n) : RO c a n := by
  have hnw : NoWrap a n := (hR.ok _ ho).2
  have h64 : ∀ j < n, j < 2 ^ 64 := fun j hj => by unfold NoWrap at hnw; omega
  have hin : ∀ j < n, InRange a n (a + BitVec.ofNat 64 j) := fun j hj => inR hj (h64 j hj)
  refine ⟨fun j hj => ?_, hnw, apart_of_notIn hn (by decide) hnw fun j hj hw => ?_, ?_, ?_⟩
  · rw [hS.get ho hj]
    exact (hR.ok _ ho).1 j hj
  · exact (hF.ro _ ho _ (hin j hj)).1 (wb_in hw)
  · rw [e_rowsP hS, e_rowsN hS]
    exact apart_of_notIn hn (by have := hF.r0; omega) hnw fun j hj hw => (hF.ro _ ho _ (hin j hj)).2 hw
  · unfold outP
    rw [hF.rdi]
    exact apart_of_notIn hn (by decide) hnw fun j hj hw => (hF.ro _ ho _ (hin j hj)).1 (Frame.out_in hF hw)

end

end

end X86.Pilot.TWPC
