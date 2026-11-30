module

public import X86.Pilot.LayoutOfFinRetKit
import all X86.Pilot.LayoutOfFinWalks
import all X86.Pilot.LayoutOfFinWalks2

/-!
# `cpu::layout::layout_of`: the shape, the result, the return

Back from the last `free` (483): `mu` and `n_lanes`, the result's 26 words (the three `Vec<Block>` headers, the
placements' header, the shape, `taus`, `rows`), the pops and the return (`stepD483`, to `Ret`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfFinWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

theorem mu_eq (m : MachineData) : mu (ksOf m) = max (lgOf m).toNat 16 := by
  unfold mu lgOf minStackedLog; rfl

theorem nLanes_eq (m : MachineData) : nLanes (ksOf m) = max (((placed (committed (ksOf m))).toNat +
    2 ^ (max (lgOf m).toNat 16 - 6) - 1) / 2 ^ (max (lgOf m).toNat 16 - 6)) 1 := by
  unfold nLanes logBatch; rw [mu_eq]

variable [XHost] [AllocModel]

/-- **The shape, the result and the return.** -/
theorem stepD483 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {d0 : DataMem} {pb : BitVec 64}
    (st : MachineState) (h : D483 k m d0 pb st) : Eventually (stepX) (Ret m) st := by
  obtain ⟨hpc, hrs, hb⟩ := h
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk := hb.ke.cf.kept
  have hk0 := hb.ke.k0
  obtain ⟨hFm, hFn⟩ := frameM hpre hk
  have hom : Mapped st.data.dmem (outOf m) 208 := hpre.oMap.of_kept hk
  have hrm : Mapped st.data.dmem (rowsP m) 48 := hpre.rMap.of_kept hk
  have hon0 := hpre.oNw
  have hon := hpre.oNw
  have hrn := hpre.rNw
  have a1 := hpre.oW
  have a2 := hpre.rW
  have a3 := hpre.rO
  unfold Apart at a1 a2 a3
  unfold NoWrap at hon hrn hFn
  let E := Env.ofMachine st.data [(Fb m, 960), (outOf m, 208), (rowsP m, 48)] (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨hFm, hFn⟩, ⟨hom, hon⟩, ⟨hrm, hrn⟩] [a1, a2, a3, g0, g2, g3, g5, hon, hrn, hFn]
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, hrs, fb16]
  have hal := fb_al hpre
  have hfw := hb.ke.fw
  have ld : ∀ {o : Nat}, o + 8 ≤ 944 → E.load 0 (o + 16) 8 = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun ho => by rw [load_eq (r := 0) rfl hFm (by omega), Fb_add]
  have l240 : E.load 0 240 8 = outOf m :=
    (ld (o := 224) (by omega)).trans (hfw (224, outOf m) (by simp [fwsE]))
  have l144 : E.load 0 144 8 = rowsP m :=
    (ld (o := 128) (by omega)).trans (hfw (128, rowsP m) (by simp [fwsE]))
  have hm : Match E S483 st.data := by match_with using [S483] [hrsp, l240, l144] [hal]
  walk_open hp f483 hwf hpc hm [] [] as st1 hm1 hc1 hpc1
  ok_split f483_ok with a1pops a1sp a1out a1ww a1rg
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have f1 := frR hm1 hwf a1ww (r := 1) rfl (by decide)
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (outOf m) 208) := f1.mono fun a ⟨p, hp', h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    subst hp'; dsimp only at h1 h2
    rw [inRange_iff (by omega)]; omega
  have hlo : ∀ p ∈ outW, loadSym f483.S0.mem 1 p.1 8 = p.2 := fun p hp' =>
    beq_iff_eq.mp (List.all_eq_true.mp a1out p hp')
  have hwo : ∀ o, o + 8 ≤ 208 →
      word st1.data.dmem (outOf m + BitVec.ofNat 64 o) = (loadSym f483.S0.mem 1 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 1) (sz := 208) (by rw [a1rg]; rfl) rfl ho
  have hFo : ∀ o, o + 8 ≤ 944 →
      word st1.data.dmem (F m + BitVec.ofNat 64 o) = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho => hf1.word fun i hi hx => by
      rw [inRange_iff (by omega), off2, toNat_add_ofNat _ _ (by omega)] at hx; omega
  have hmst : SameOutside m.dmem st.data.dmem (Wr m) :=
    (hb.ke.bd.fr.trans hb.ke.fr).mono fun a ha => ha.elim id (xk_wr hpre hk0)
  have hm1st : SameOutside m.dmem st1.data.dmem (Wr m) := (hmst.trans hf1).mono fun a ha => ha.elim id .inl
  have hlv1 : ∀ x, live st1.data.dmem x = live st.data.dmem x := MallocKit.live_eq hf1 fun i hi hx =>
    not_inRange_of_apart hpre.oG.symm AllocModel.base_nw hon0 hi hx
  have hd0 : ∀ x, (m.dmem.get? x).isSome ∨ (∃ v ∈ vH m, capAt d0 v ≠ 0 ∧ x = ptrAt d0 v) → (d0.get? x).isSome :=
    fun x hx => by
      rcases hx with hx | ⟨v, hv, hc, rfl⟩
      · exact hk0 x hx
      · obtain ⟨-, -, -, hb4⟩ := hb.ke.bd.buf v hv
        obtain ⟨-, -, hm', -, -, -⟩ := hb4 hc
        have := hm' 0 (by omega); rwa [BitVec.add_zero] at this
  have hbd1 : Body m st1.data.dmem 6 := Body.keep hpre hb.ke.bd (hb.ke.fr.trans hf1) (miss_out hpre hb.ke.bd hk0)
    (hk.trans hk1) fun x hx => (hlv1 x).trans (hb.ke.lv x (hd0 x hx))
  have hall : ∀ o ∈ [0, 8, 16, 24, 32, 40, 48, 56, 64], (o, Sym.load 0 (288 + o) 8) ∈ outW := by decide
  have hcp : ∀ o ∈ [0, 8, 16, 24, 32, 40, 48, 56, 64],
      word st1.data.dmem (outOf m + BitVec.ofNat 64 o) = word st1.data.dmem (F m + BitVec.ofNat 64 (272 + o)) :=
    fun o ho => by
      have ho' : o + 8 ≤ 72 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega
      rw [hwo o (by omega), hlo _ (hall o ho), hFo _ (by omega), show 288 + o = 272 + o + 16 by omega]
      exact ld (o := 272 + o) (by omega)
  have e0 : HdrEq st1.data.dmem (outOf m) (F m + 272#64) := hdrEq_of fun o ho => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rw [off2]; exact hcp o (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  have e1 : HdrEq st1.data.dmem (outOf m + 24#64) (F m + 296#64) := hdrEq_of fun o ho => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rw [off2, off2, show 296 + o = 272 + (24 + o) by omega]
    exact hcp (24 + o) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  have e2 : HdrEq st1.data.dmem (outOf m + 48#64) (F m + 320#64) := hdrEq_of fun o ho => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rw [off2, off2, show 320 + o = 272 + (48 + o) by omega]
    exact hcp (48 + o) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  have po := post_out hbd1 e0 e1 e2
  have hpw0 : PW st.data.dmem pb (placements (ksOf m)) 158 := hb.pw
  have hpw1 : PW st1.data.dmem pb (placements (ksOf m)) 158 := hpw0.keep hf1 (by decide) fun i hi hx => by
    obtain ⟨j, hj, he⟩ := in_off' hx
    have := (hpre.oMap.of_kept hk0) j hj
    rw [← he, hb.pf0 i hi] at this; exact absurd this (by decide)
  have h80 : word st1.data.dmem (outOf m + 72#64 + 8#64) = pb := by
    rw [off2]
    refine (hwo 80 (by omega)).trans ?_
    rw [hlo (80, .load 0 264 8) (by simp [outW])]
    exact (ld (o := 248) (by omega)).trans hb.w248
  have hpl : PlacementsAt st1.data.dmem (outOf m + 72#64) (placements (ksOf m)) := by
    refine post_place (by rw [placements_length, ks_len]; rfl) hpw1 h80 ?_
    · rw [off2]
      refine (hwo 88 (by omega)).trans ?_
      rw [hlo (88, .load 0 272 8) (by simp [outW])]
      exact (ld (o := 256) (by omega)).trans hb.w256
  have hrbx : E.regs .rbx = lgOf m := hb.rbx
  have hP : E.load 0 32 8 = placed (committed (ksOf m)) := (ld (o := 16) (by omega)).trans hb.w16
  have hmu : word st1.data.dmem (outOf m + 96#64) = BitVec.ofNat 64 (mu (ksOf m)) := by
    refine (hwo 96 (by omega)).trans ?_
    rw [hlo (96, muS) (by simp [outW]), mu_eq]
    exact muS_eval hrbx
  have hln : word st1.data.dmem (outOf m + 104#64) = BitVec.ofNat 64 (nLanes (ksOf m)) := by
    refine (hwo 104 (by omega)).trans ?_
    rw [hlo (104, lanesS) (by simp [outW]), nLanes_eq]
    exact lanesS_eval hrbx hP (log2Ceil_le _)
  have htau : ∀ t < 6, word st1.data.dmem (outOf m + BitVec.ofNat 64 (112 + 8 * t)) =
      BitVec.ofNat 64 (tauOf m t) := fun t ht => by
    refine (hwo _ (by omega)).trans ?_
    have e1 : word st.data.dmem (F m + BitVec.ofNat 64 (456 + 8 * t)) = BitVec.ofNat 64 (tauOf m t) :=
      hfw (456 + 8 * t, BitVec.ofNat 64 (tauOf m t)) (tau_mem m ht)
    rw [beq_iff_eq.mp (List.all_eq_true.mp f483_taus t (List.mem_range.mpr ht)),
      show 472 + 8 * t = (456 + 8 * t) + 16 by omega]
    show E.load 0 (456 + 8 * t + 16) 8 = _
    rw [ld (o := 456 + 8 * t) (by omega)]
    exact e1
  have hrow : ∀ t < 6, word st1.data.dmem (outOf m + BitVec.ofNat 64 (160 + 8 * t)) = rowW m t := fun t ht => by
    refine (hwo _ (by omega)).trans ?_
    rw [beq_iff_eq.mp (List.all_eq_true.mp f483_rows t (List.mem_range.mpr ht))]
    show E.load 2 (8 * t) 8 = _
    rw [load_eq (r := 2) rfl hrm (by omega)]
    exact rows_keep hpre hmst ht
  have hw952 : word st.data.dmem (Fb m + BitVec.ofNat 64 952) = word m.dmem (rspOf m) := by
    rw [show (952 : Nat) = 936 + 16 from rfl, Fb_add]
    exact hb.ke.cf.words (936, word m.dmem (rspOf m)) (by simp [ws])
  have hFb : Fb m + BitVec.ofNat 64 960 = rspOf m + 8#64 := by
    unfold Fb F
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
    congr 1
  refine .done _ ⟨exit_ret (r := 0) rfl hFm (o := 952) (by decide) hw952 hpc1,
    exit_rsp hm1 rfl a1sp (k := 960) hFb, po.1, po.2.1, po.2.2.1, hpl, hmu, hln, htau, hrow,
    ⟨po.2.2.2.1, po.2.2.2.2.1, ?_⟩, hm1st,
    fun x hx => (hlv1 x).trans ((hb.ke.lv x (hk0 x hx)).trans (hb.ke.bd.lv x hx)),
    exit_saved hm1 rfl hFm a1pops (fun p hp' => ?_) (fun r hr hr' => ?_), hk.trans hk1,
    hm1.df.trans hb.ke.cf.df⟩
  · have hpb : PushKit.ptrAt st1.data.dmem (outOf m + 72#64) = pb := h80
    rw [hpb]
    refine ⟨hb.pne, (hlv1 pb).trans hb.plv, hb.pmap.of_kept hk1, hb.pnw, hb.prg, fun i hi => ?_, fun v hv hc => ?_⟩
    · cases hx : m.dmem.get? (pb + BitVec.ofNat 64 i) with
      | none => rfl
      | some y => have := hk0 _ (by rw [hx]; rfl); rw [hb.pf0 i hi] at this; exact absurd this (by decide)
    · obtain ⟨w, hw, c1, c2, -⟩ := po.2.2.2.2.2 v hv
      obtain ⟨d1, d2⟩ := hdr_keep hpre (hb.ke.fr.trans hf1) (miss_out hpre hb.ke.bd hk0) w hw
      rw [c1, d1] at hc ⊢
      rw [c2, d2]
      obtain ⟨-, -, -, hb4⟩ := hb.ke.bd.buf w hw
      obtain ⟨-, -, hm0, -, -, -⟩ := hb4 hc
      exact fresh_ap hb.pf0 hb.pnw (by decide) hm0 (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      rw [show (904 : Nat) = 888 + 16 from rfl, Fb_add]; exact hb.ke.cf.words (888, reg m .rbx) (by simp [ws])
    · refine ⟨by decide, ?_⟩
      rw [show (912 : Nat) = 896 + 16 from rfl, Fb_add]; exact hb.ke.cf.words (896, reg m .r12) (by simp [ws])
    · refine ⟨by decide, ?_⟩
      rw [show (920 : Nat) = 904 + 16 from rfl, Fb_add]; exact hb.ke.cf.words (904, reg m .r13) (by simp [ws])
    · refine ⟨by decide, ?_⟩
      rw [show (928 : Nat) = 912 + 16 from rfl, Fb_add]; exact hb.ke.cf.words (912, reg m .r14) (by simp [ws])
    · refine ⟨by decide, ?_⟩
      rw [show (936 : Nat) = 920 + 16 from rfl, Fb_add]; exact hb.ke.cf.words (920, reg m .r15) (by simp [ws])
    · refine ⟨by decide, ?_⟩
      rw [show (944 : Nat) = 928 + 16 from rfl, Fb_add]; exact hb.ke.cf.words (928, reg m .rbp) (by simp [ws])
  · have := calleeSaved_mem hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp) hr'

end

end X86.Pilot.LayoutOf
