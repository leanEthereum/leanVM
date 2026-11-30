module

public import X86.Pilot.LayoutOfMidKeep

/-!
# `cpu::layout::layout_of`: a `table_blocks` call (`stepTB`)

From the call (`TBc`, side `s`) back at the next pc (`Mid`, side `s` done): `table_blocks`' contract with trees of
depth at most 8; the caller's words, the body's words and the table order kept (frame bytes outside side `s`'s
header, `TBX.fb`); the callee-saved registers kept.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (tbL)

@[expose] public section

variable [XHost] [AllocModel]

/-- **A frame byte outside side `s`'s header** kept. -/
theorem TBX.fb {m md : MachineData} {t : Nat} {d0 : DataMem} {s : Nat} {d' : DataMem} {ps : Nat → BitVec 64}
    (hpre : Pre m) (hms : MS m t d0 s md.dmem) (hs : s < 3) (hx : TBX m md t s d' ps) {o : Nat} (ho : o < 944)
    (hd : o < 272 + 24 * s ∨ 296 + 24 * s ≤ o) :
    d'.get? (F m + BitVec.ofNat 64 o) = md.dmem.get? (F m + BitVec.ofNat 64 o) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hm : (m.dmem.get? (F m + BitVec.ofNat 64 o)).isSome := by
    have := frM hpre (o := o) (n := 1) (by omega_only [ho]) 0 (by decide)
    rwa [BitVec.add_zero] at this
  have hT : (F m + BitVec.ofNat 64 o).toNat = (F m).toNat + o := toNat_add_ofNat _ _ (by omega_only [g1, g4, ho])
  have hvT : (vo m s).toNat = (F m).toNat + (272 + 24 * s) := toNat_add_ofNat _ _ (by omega_only [g1, g4, hs])
  obtain ⟨hO, hV⟩ := hms.mOff hs hm
  have hr : ¬InRange base size (F m + BitVec.ofNat 64 o) := by
    have hwG := hpre.wG
    have hbw := AllocModel.base_nw
    unfold Apart at hwG
    unfold NoWrap at hbw
    rw [inRange_iff hbw, hT]
    omega_only [hwG, g0, g1, g3, g5, ho]
  refine hx.keep _ (hms.kp _ hm) (.inr (.inr ⟨by omega_only [hT], by omega_only [hT, ho], fun hin => ?_⟩)) hO hV hr
  rw [inRange_iff (by rw [hvT]; omega_only [g1, g4, hs]), hvT, hT] at hin
  omega_only [hin, hd]

omit [XHost] [AllocModel] in
theorem fws_hdr (m : MachineData) : ∀ p ∈ fws m, p.1 + 8 ≤ 272 ∨ 344 ≤ p.1 := by
  intro p hp
  have : p.1 ∈ (fws m).map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
  rw [fws_fst] at this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  omega

/-- **A `table_blocks` call**: side `s` done. -/
theorem stepTB {k : Nat} (htb : Spec (Labels.label tbL) (TableBlocks.Pre 8) (TableBlocks.PostC 8)) {m : MachineData}
    (hpre : Pre m) (htp : TPre m) {t : Nat} {d0 : DataMem} {s : Nat} (st : MachineState) (h : TBc k m t d0 s st) :
    Eventually stepX (Mid k m t d0 (s + 1)) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨env, hpc⟩ := h.ok
  have hms := h.ms
  have hs := h.s3
  refine call_leaf hpc htb (tbPre hpre htp h) fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨ps, hx⟩ := tbx hpre h hq
  have hms2 := msS hpre htp h hx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsv⟩ := hq
  have hwk : ∀ p : Nat × BitVec 64, 8 ≤ p.1 → p.1 + 8 ≤ 944 → (p.1 + 8 ≤ 272 ∨ 344 ≤ p.1) →
      word st2.data.dmem (F m + BitVec.ofNat 64 p.1) = word st.data.dmem (F m + BitVec.ofNat 64 p.1) :=
    fun p h1 h2 h3 => hx.wk hpre hms hs h2 (by omega_only [h3, hs])
  have hcs : ∀ r, calleeSaved r = true → reg st2.data r = reg st.data r := hsv.1
  obtain ⟨r1, -, -⟩ := hx.rowH hpre hms hs
  refine ⟨hpc2, by omega_only [], ?_, ⟨fun p hp => (hwk p (by have := ws_off m p hp; omega_only [this])
      (ws_off m p hp).2 (.inr (by have := ws_off m p hp; omega_only [this]))).trans (h.cf.words p hp),
    hsv.2.2.trans h.cf.df, hms2.kp⟩, fun p hp => (hwk p (by have := fws_off m p hp; omega_only [this])
      (by have := fws_off m p hp; omega_only [this]) (fws_hdr m p hp)).trans (h.fw p hp),
    fun i hi => (hx.fb hpre hms hs (o := 440 + i) (by omega_only [hi]) (.inr (by omega_only [hi, hs]))).trans
      (h.od i hi), ⟨(hcs .r13 rfl).trans h.mr.r13, (hcs .rbp rfl).trans h.mr.rbp, (hcs .r12 rfl).trans h.mr.r12,
      (hcs .rbx rfl).trans h.mr.rbx, by rw [r1]; exact (hcs .r14 rfl).trans h.mr.r14,
      (hcs .r15 rfl).trans h.mr.r15⟩, hms2⟩
  rw [hsp2, h.rsp, BitVec.sub_add_cancel]

end

end X86.Pilot.LayoutOf
