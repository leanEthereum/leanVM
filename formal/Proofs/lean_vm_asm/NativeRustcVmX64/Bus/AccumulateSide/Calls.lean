module

public import NativeRustcVmX64.Bus.AccumulateSide.Kit

namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm.Bus.AccumulateSide

@[expose] public section

abbrev cA (SL : BusLayoutW) (m0 : MachineData) : Nat := min (nA m0) SL.framework.size
abbrev knA (SL : BusLayoutW) (m0 : MachineData) (i : Nat) : EW :=
  knownN SL (ptA m0) (fpsA m0) (betaA m0) i
abbrev fpl (SL : BusLayoutW) (i : Nat) := SL.framework.getD i default
abbrev tpl (SL : BusLayoutW) (j : Nat) := SL.tables.getD j default

theorem apart_sub {a b : BitVec 64} {n N o l : Nat} (h : Apart a n b N)
    (hb : NativeRustcVm.NoWrap b N) (hol : o + l ≤ N) (hl : 0 < l) : Apart a n (off b o) l := by
  unfold NativeRustcVm.NoWrap at hb
  unfold Apart at h ⊢
  rw [toNat_off (by omega)]
  omega

theorem not_inRange_nil {a q : BitVec 64} : ¬ NativeRustcVm.InRange a 0 q := fun h ↦ by
  unfold NativeRustcVm.InRange at h; omega

variable [Labels] {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}
  {Fm : Array (Array FormW)} {SL : BusLayoutW} {m0 : MachineData}

section Local
variable {O : BitVec 64 → Prop} {V : Nat → UInt64} {D : List (Sym × Nat)} {m : MachineData}

theorem St.stackOk (h : Pre L rows bl Fm SL m0) (hst : St m0 O V D 0 m) {Nc : Nat}
    (hle : F + Nc ≤ N) : StackOk m Nc :=
  stackOk_callee h.stack hst.fr.kept (by rw [hst.fr.sp, off_zero]) hle

theorem St.sb8 (h : Pre L rows bl Fm SL m0) (hst : St m0 O V D 0 m) {Nc : Nat}
    (hle : F + Nc + 8 ≤ N) : 8 ≤ (stackBelow m Nc).toNat := by
  rw [stackBelow_callee (by rw [hst.fr.sp, off_zero]) (by have := h.spN; omega),
    stackBelow_toNat (by have := h.spN; omega)]
  have := h.spN
  omega

theorem St.inOk (h : Pre L rows bl Fm SL m0) (hst : St m0 O V D 0 m) {Nc : Nat}
    (hle : F + Nc ≤ N) {a : BitVec 64} {n : Nat} (hi : InOk m0 a n N) : InOk m a n Nc :=
  ⟨⟨Mapped.keeps hi.1.1 hst.fr.kept, hi.1.2⟩,
    apart_callee hi.2 (by rw [hst.fr.sp, off_zero]) h.spN hle⟩

theorem St.sliceOk (h : Pre L rows bl Fm SL m0) (hst : St m0 O V D 0 m) {Nc : Nat}
    (hle : F + Nc ≤ N) {a n : BitVec 64} (hs : SliceOk m0 a n N) : SliceOk m a n Nc :=
  hst.inOk h hle hs

theorem St.slice_eq (h : Pre L rows bl Fm SL m0) {o : Nat} (hst : St m0 O V D o m)
    (hO : ∀ q, O q → outs m0 q) {a n : BitVec 64} (hi : In m0 a (24 * n.toNat)) :
    slice m a n = slice m0 a n :=
  congrArg List.toArray (NativeRustcVm.ewsOf_congr fun _ hi' ↦ In.keep h hst hO hi hi')

theorem St.pt (h : Pre L rows bl Fm SL m0) {o : Nat} (hst : St m0 O V D o m)
    (hO : ∀ q, O q → outs m0 q) : slice m (stackArg m0 7) (stackArg m0 8) = ptA m0 :=
  hst.slice_eq h hO h.pt

theorem St.ew_eq (h : Pre L rows bl Fm SL m0) {o : Nat} (hst : St m0 O V D o m)
    (hO : ∀ q, O q → outs m0 q) {a : BitVec 64} (hi : In m0 a 24) :
    NativeRustcVm.ewOf m.dmem a = NativeRustcVm.ewOf m0.dmem a :=
  NativeRustcVm.ewOf_congr fun _ hj ↦ In.keep h hst hO hi hj

theorem St.slotArg (h : Pre L rows bl Fm SL m0) (hst : St m0 O V D 0 m) {Nc j : Nat}
    (hle : F + Nc ≤ N) (h8 : 8 ≤ j) (hj : j + 24 ≤ F) : EWArgOk m (off (fb m0) j) Nc := by
  have hsp : rspOf m = fb m0 := by rw [hst.fr.sp, off_zero]
  have hg := h.spN
  have hFN := le_F
  have hoff : (off (fb m0) j).toNat = (rspOf m0).toNat - F + j := by
    have hn := h.frame_nw
    unfold NativeRustcVm.NoWrap at hn
    rw [toNat_off (by omega), h.fbN]
  refine ⟨mapped_off (Mapped.keeps (frame_mapped h.stack le_F) hst.fr.kept) (by omega), ?_, ?_⟩
  · change (off (fb m0) j).toNat + 24 ≤ 2 ^ 64
    rw [hoff]
    have := h.sp8
    omega
  · apply Or.inr
    rw [stackBelow_callee hsp (by omega), stackBelow_toNat (by omega), hoff]
    omega

theorem Pre.slotSliceApart (h : Pre L rows bl Fm SL m0) {a : BitVec 64} {n j : Nat}
    (hi : InOk m0 a n N) (hj : j + 24 ≤ F) : Apart (off (fb m0) j) 24 a n :=
  Apart.symm' (apart_sub (o := j) (l := 24) (apart_frame hi.2 h.spN le_F)
    h.frame_nw (by omega) (by decide))

end Local

theorem Pre.fw (h : Pre L rows bl Fm SL m0) : SL.framework.size ≤ 3 ∧
    NativeRustcVm.WordAt m0.dmem (off (stackArg m0 1) 8) SL.framework.size.toUInt64 :=
  ⟨h.sl.framework.1, h.sl.framework.2.1⟩

theorem Pre.tb (h : Pre L rows bl Fm SL m0) : SL.tables.size ≤ 56 ∧
    NativeRustcVm.WordAt m0.dmem (off (stackArg m0 1) 64) SL.tables.size.toUInt64 :=
  ⟨h.sl.tables.1, h.sl.tables.2.1⟩

theorem fw_place (h : Pre L rows bl Fm SL m0) {i : Nat} (hi : i < SL.framework.size) :
    NativeRustcVm.Bus.PlacementAt m0.dmem (off (stackArg m0 1) (16 + 16 * i)) (fpl SL i) := by
  have hplace := h.sl.framework.2.2 i hi
  rw [off_off, show 8 + (8 + NativeRustcVm.Bus.placementBytes * i) = 16 + 16 * i by
    unfold NativeRustcVm.Bus.placementBytes; omega] at hplace
  simpa [fpl, Array.getD_eq_getD_getElem?, hi] using hplace

theorem tb_place (h : Pre L rows bl Fm SL m0) {j : Nat} (hj : j < SL.tables.size) :
    NativeRustcVm.Bus.PlacementAt m0.dmem (off (stackArg m0 1) (72 + 16 * j)) (tpl SL j) := by
  have hplace := h.sl.tables.2.2 j hj
  rw [off_off, show 64 + (8 + NativeRustcVm.Bus.placementBytes * j) = 72 + 16 * j by
    unfold NativeRustcVm.Bus.placementBytes; omega] at hplace
  simpa [tpl, Array.getD_eq_getD_getElem?, hj] using hplace

end
end NativeRustcVmX64.Bus.AccumulateSide
