module

public import X86.Pilot.LayoutOfMidPre2

/-!
# `cpu::layout::layout_of`: what a `table_blocks` call did

`table_blocks`' postcondition at a call (`TBc`, side `s`) read in the turn's terms (`TBX`): every data byte off the
side's old `Vec<Block>` buffer (`OBs`) and its `Vec<Vec<Coord>>` buffer (`VB`), fresh at the entry or a frame byte
outside the side's header, kept; data memory and the registry's entries there kept; the side's `Vec<Block>` its old
elements then one per flush; its new buffer's bytes outside the old one not data memory before. Then the frame's
bytes outside the header (`TBX.frame`) and the headers the turn reads (`TBX.hdr`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

/-- Side `s`'s old `Vec<Block>` buffer, its `Vec<Vec<Coord>>` buffer. -/
def OBs (m : MachineData) (s : Nat) (d : DataMem) (a : BitVec 64) : Prop :=
  InRange (ptrAt d (vo m s)) (blkAt d (vo m s) 80) a
def VB (m : MachineData) (s : Nat) (d : DataMem) (a : BitVec 64) : Prop :=
  InRange (ptrAt d (hv m s)) (blkAt d (hv m s) 24) a

section
variable [XHost] [AllocModel]

/-- **A `table_blocks` call on side `s`** from `md` to memory `d'`, the paddings at `ps`. -/
structure TBX (m md : MachineData) (t s : Nat) (d' : DataMem) (ps : Nat → BitVec 64) : Prop where
  keep : ∀ a, (md.dmem.get? a).isSome →
    (m.dmem.get? a = none ∨ ¬InRange (W m) (wN + 8) a ∨
      ((F m).toNat ≤ a.toNat ∧ a.toNat < (F m).toNat + 944 ∧ ¬InRange (vo m s) 24 a)) →
    ¬OBs m s md.dmem a → ¬VB m s md.dmem a → ¬InRange base size a → d'.get? a = md.dmem.get? a
  data : ∀ a, (md.dmem.get? a).isSome → ¬OBs m s md.dmem a → ¬VB m s md.dmem a → (d'.get? a).isSome
  live : ∀ q, (md.dmem.get? q).isSome → ¬OBs m s md.dmem q → ¬VB m s md.dmem q → live d' q = live md.dmem q
  vec : VecAt d' (vo m s) 80
  len : lenAt d' (vo m s) = lenAt md.dmem (vo m s) + (css m t s).length
  el : elems d' (ptrAt d' (vo m s)) 10 (lenAt md.dmem (vo m s) + (css m t s).length) =
    elems md.dmem (ptrAt md.dmem (vo m s)) 10 (lenAt md.dmem (vo m s)) ++
      (List.range (css m t s).length).map fun i => TableBlocks.blockW md i (ps i)
  pads : TableBlocks.Pads md d' ps (css m t s).length
  padB : ∀ i < (css m t s).length, TableBlocks.hlen md i ≠ 0 →
    Apart (ps i) (8 * TableBlocks.hlen md i) (ptrAt d' (vo m s)) (capAt d' (vo m s) * 80)
  fresh : ∀ i < capAt d' (vo m s) * 80, ¬OBs m s md.dmem (ptrAt d' (vo m s) + BitVec.ofNat 64 i) →
    md.dmem.get? (ptrAt d' (vo m s) + BitVec.ofNat 64 i) = none

/-- **`table_blocks`' postcondition at a call** in the turn's terms. -/
theorem tbx {k : Nat} {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {s : Nat} {st : MachineState}
    (h : TBc k m t d0 s st) {m' : MachineData} (hq : TableBlocks.PostC 8 st.data m') :
    ∃ ps, TBX m st.data t s m'.dmem ps := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨vO, -, -, vF, vC, vPt, vn, -⟩ := tbView h
  obtain ⟨ps, hvec, hlen, hel, hpads, hpb, hfr, -, -, hlv, hsame, hsv⟩ := hq
  have ePM : TableBlocks.ptrM st.data = ptrAt st.data.dmem (vo m s) := by unfold TableBlocks.ptrM; rw [vO]
  have eBM : TableBlocks.blkM st.data = blkAt st.data.dmem (vo m s) 80 := by unfold TableBlocks.blkM; rw [vO]
  have eFB : TableBlocks.fblk st.data = blkAt st.data.dmem (hv m s) 24 := by
    unfold TableBlocks.fblk blkAt; rw [vC]
  have eLM : TableBlocks.lenM st.data = lenAt st.data.dmem (vo m s) := by unfold TableBlocks.lenM; rw [vO]
  have hrs : (rspOf st.data).toNat = (F m).toNat - 8 := by
    rw [h.rsp, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_below (by omega_only [g1, g3, g5])]
  have hX : (TableBlocks.X 8 st.data).toNat = (F m).toNat - 8 - (stack + 936) := by
    unfold TableBlocks.X
    have xlo8 : TableBlocks.xlo 8 = stack + 936 := by unfold TableBlocks.xlo; omega_only []
    rw [toNat_below (by rw [hrs, xlo8]; omega_only [g1, g3, g5]), hrs, xlo8]
  have xlo8 : TableBlocks.xlo 8 = stack + 936 := by unfold TableBlocks.xlo; omega_only []
  have hXm : ∀ a, InRange (TableBlocks.X 8 st.data) (TableBlocks.xlo 8) a → InRange (W m) (wN + 8) a ∧
      a.toNat < (F m).toNat := fun a ha => by
    have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
    unfold NoWrap at hwn
    rw [inRange_iff (by rw [hX, xlo8]; omega_only [g1, g3, g4, g5]), hX, xlo8] at ha
    refine ⟨by rw [inRange_iff hwn]; omega_only [ha, g0, g1, g3, g5], by omega_only [ha, g1, g3, g5]⟩
  unfold TableBlocks.xsOf at hel
  rw [vO] at hvec hlen hel hpb hfr
  rw [eLM, vn] at hlen
  rw [ePM, eLM, vn] at hel
  rw [vn] at hpads hpb
  rw [ePM, eBM] at hfr
  rw [ePM, eBM, vPt, eFB] at hlv hsv
  refine ⟨ps, ⟨fun a ha hz hO hV hg => hsame a fun hw => ?_, fun a ha hO hV => hsv.2.1 a (fun h => h.elim hO hV) ha,
    fun q hq hO hV => hlv q hq hO hV, hvec, hlen, hel, hpads, hpb, hfr⟩⟩
  rcases hw with h1 | h1 | h1 | ⟨i, hi, h1⟩ | h1 | h1 | h1
  · rw [vO] at h1
    rcases hz with hz | hz | ⟨-, -, hz⟩
    · exact notIn_fresh (frM hpre (o := 272 + 24 * s) (n := 24) (by have := h.s3; omega_only [this])) hz h1
    · apply hz
      have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
      unfold NoWrap at hwn
      have hs := h.s3
      have e : (vo m s).toNat = (F m).toNat + (272 + 24 * s) := toNat_add_ofNat _ _ (by omega_only [g1, g4, hs])
      rw [inRange_iff (by rw [e]; omega_only [g1, g4, hs]), e] at h1
      rw [inRange_iff hwn]
      omega_only [h1, g0, g1, g3, g5, hs]
    · exact hz h1
  · rw [ePM, eBM] at h1; exact hO h1
  · rw [vO] at h1
    obtain ⟨i, hi, rfl⟩ := in_off' h1
    rw [hfr i hi hO] at ha
    exact absurd ha (by decide)
  · rw [vn] at hi
    by_cases hz0 : TableBlocks.hlen st.data i = 0
    · unfold InRange at h1; rw [hz0] at h1; omega_only [h1]
    · obtain ⟨-, hF, -, -⟩ := (hpads.1 i hi).2 hz0
      obtain ⟨hl, he⟩ := TableBlocks.off_of_in h1
      have := hF.2.1 _ hl
      rw [he, ePM, eBM] at this
      rw [this hO] at ha
      exact absurd ha (by decide)
  · rw [vPt, eFB] at h1; exact hV h1
  · exact hg h1
  · obtain ⟨hW, hlt⟩ := hXm a h1
    rcases hz with hz | hz | ⟨hz, -⟩
    · obtain ⟨i, hi, rfl⟩ := in_off' hW
      have := hpre.wMap i hi
      rw [hz] at this
      exact absurd this (by decide)
    · exact hz hW
    · omega_only [hz, hlt]

end

end

end X86.Pilot.LayoutOf
