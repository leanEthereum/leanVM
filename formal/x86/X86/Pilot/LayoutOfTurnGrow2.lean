module

public import X86.Pilot.LayoutOfTurnGrowP

/-!
# `cpu::layout::layout_of`: a flush's `grow_one`, the call

`growVV`: from the walk to the call (writing only the return slot) on the full `Vec<Vec<Coord>>` at frame `hv`, back
with the loop's state, room for one more, the frame's bytes outside the header's capacity and pointer kept.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.GrowKit
open X86.Pilot.LayoutOfTurnWalks

@[expose] public section

variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
theorem fws_fst' (m : MachineData) : (fws m).map Prod.fst = [224, 128, 72, 232, 456, 464, 472, 480, 488, 496] := by
  simp [fws, List.range_succ]

/-- **A flush's `grow_one`** on the full `Vec<Vec<Coord>>` at frame `hv`. -/
theorem growVV {k : Nat} (hgo : Spec (Labels.label go18L) (GrowOne.PreNN 8 24) (GrowOne.Post 8 24))
    {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {ip iq : Nat} {st st1 : MachineState}
    (h : FS m t d0 ip iq st) {hv : Nat} (hhv : hv = 104 ∨ hv = 32)
    (hfull : lenAt st.data.dmem (F m + BitVec.ofNat 64 hv) = capAt st.data.dmem (F m + BitVec.ofNat 64 hv))
    (hcb : capAt st.data.dmem (F m + BitVec.ofNat 64 hv) ≤ 28)
    {S : SState} {vars : Nat → BitVec 64} {ret : BitVec 64} {r : Nat}
    (hm1 : Match (Env.ofMachine st.data [(Fb m, 960)] vars ret) S st1.data)
    (hwf : (Env.ofMachine st.data [(Fb m, 960)] vars ret).WF) (hww : writesWithin S [(0, 8, 16)] = true)
    (hsp : S.reg .rsp = some (.ptr 0 8)) (h13s : S.reg .r13 = some (.ptr 0 176))
    (hdi : S.reg .rdi = some (.ptr 0 ((hv + 16 : Nat) : Int)))
    (hpc1 : Stop.Ok (Env.ofMachine st.data [(Fb m, 960)] vars ret) k st1 (.call go18L r))
    {Q : MachineState → Prop}
    (cont : ∀ st2, st2.pc = Host.addrOf (k + r) → FS m t d0 ip iq st2 →
      lenAt st2.data.dmem (F m + BitVec.ofNat 64 hv) < capAt st2.data.dmem (F m + BitVec.ofNat 64 hv) →
      (∀ o < 944, (o < hv ∨ hv + 16 ≤ o) →
        st2.data.dmem.get? (F m + BitVec.ofNat 64 o) = st.data.dmem.get? (F m + BitVec.ofNat 64 o)) →
      (∀ q, calleeSaved q = true → st2.data.regs.get64 q = st1.data.regs.get64 q) →
      (∀ cs, VCAt m d0 st.data.dmem (hs0 m) (F m + 80#64) cs → VCAt m d0 st2.data.dmem (hs0 m) (F m + 80#64) cs) →
      Eventually stepX Q st2) : Eventually stepX Q st1 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk0 := h.fx.k0
  have hfx1 : TFix m t d0 st1 := TFix.walkR hpre h.fx rfl hm1 hwf hww (by decide)
    (by simp [wordsAvoid, wsh, ws]) (by simp [wordsAvoid, wsh, fws]; intro x hx; omega) (by decide)
  have hk1 := hfx1.cf.kept
  have hkw : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have f1 := frR hm1 hwf hww (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = F m - 8#64 := ((reg_of hm1 hsp).trans (eval_ptr rfl 8)).trans (fb8 hpre)
  have hs1 : (rspOf st1.data).toNat = (F m).toNat - 8 := by
    rw [hsp1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_below (by omega)]
  have hdi1 : GrowOne.selfOf st1.data = F m + BitVec.ofNat 64 hv :=
    ((reg_of hm1 hdi).trans (eval_ptr rfl (hv + 16))).trans (Fb_add m hv)
  have hwG := hpre.wG
  have hbw := AllocModel.base_nw
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold Apart at hwG
  unfold NoWrap at hbw hwn
  have tF : ∀ o, o < 944 → (F m + BitVec.ofNat 64 o).toNat = (F m).toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by omega)
  have hhv' : hv + 24 ≤ 128 := by omega
  -- The walk's bytes: below the frame, data memory at `d0`.
  have hlim : ∀ a : BitVec 64, (∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat))], (Fb m).toNat + p.2.1 ≤ a.toNat ∧
      a.toNat < (Fb m).toNat + p.2.2) → (F m).toNat - 8 ≤ a.toNat ∧ a.toNat < (F m).toNat := by
    intro a ⟨p, hp, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    dsimp only at h1 h2
    omega
  have kb1 : ∀ o < 944, st1.data.dmem.get? (F m + BitVec.ofNat 64 o) = st.data.dmem.get? (F m + BitVec.ofNat 64 o) :=
    fun o ho => f1 _ fun hx => by have := hlim _ hx; rw [tF o ho] at this; omega
  have keepw : ∀ o, o + 8 ≤ 944 →
      word st1.data.dmem (F m + BitVec.ofNat 64 o) = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho => word_congr fun j hj => by rw [off2]; exact kb1 _ (by omega)
  have hcapE : GrowOne.capOf st1.data = capAt st.data.dmem (F m + BitVec.ofNat 64 hv) := by
    unfold GrowOne.capOf capAt; rw [hdi1, keepw hv (by omega)]
  have hptrE : GrowOne.ptrOf st1.data = ptrAt st.data.dmem (F m + BitVec.ofNat 64 hv) := by
    unfold GrowOne.ptrOf PushKit.ptrAt; rw [hdi1, off2]; exact keepw (hv + 8) (by omega)
  obtain ⟨cv, hvv⟩ : ∃ css, VVAt m d0 st.data.dmem (hs0 m) (F m + BitVec.ofNat 64 hv) css := by
    rcases hhv with rfl | rfl
    · exact ⟨_, h.push⟩
    · exact ⟨_, h.pull⟩
  have hWg : (GrowOne.W st1.data).toNat = (W m).toNat + 2936 := by
    unfold GrowOne.W; rw [toNat_below (by omega), hs1]; omega
  have hWe : GrowOne.W st1.data = W m + BitVec.ofNat 64 2936 :=
    BitVec.eq_of_toNat_eq (by rw [hWg, toNat_add_ofNat _ _ (by omega)])
  have hWm0 : Mapped d0 (GrowOne.W st1.data) (stack + 224) := by
    rw [hWe]; exact (hpre.wMap.shift (by omega)).of_kept hk0
  have hFv : (F m + BitVec.ofNat 64 hv).toNat = (F m).toNat + hv := tF hv (by omega)
  have hSm : ∀ {d : DataMem}, Kept m.dmem d → Mapped d (F m + BitVec.ofNat 64 hv) 16 := fun hkd => by
    rw [← Fb_add m hv]
    exact (frameM hpre hkd).1.shift (by omega)
  have hlv1 : ∀ x, live st1.data.dmem x = live st.data.dmem x := MallocKit.live_eq f1 fun i hi hx => by
    have := hlim _ hx
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega
  have hP : GrowOne.PreNN 8 24 st1.data := by
    refine ⟨⟨by rw [hcapE]; exact hvv.c63, by omega, by rw [hs1]; have := fb_al hpre; omega, ?_,
      by unfold NoWrap; omega, by unfold Apart; omega, by rw [hdi1]; exact hSm hk1, by rw [hdi1]; unfold NoWrap; omega,
      by rw [hdi1]; unfold Apart; omega, by rw [hdi1]; unfold Apart; omega, fun hc0 => ?_,
      hfx1.cf.df.trans hpre.df⟩, ?_⟩
    · rw [hWe]; exact (hpre.wMap.shift (by omega)).of_kept hk1
    · rw [hcapE] at hc0 ⊢
      rw [hptrE, hdi1]
      obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hvv.own hc0
      exact ⟨o1, (hlv1 _).trans o2, o3.of_kept hkw, o4, o5,
        fresh_ap o6 o4 (by omega) hWm0 (by omega), fresh_ap o6 o4 (by omega) (hSm hk0) (by omega)⟩
    · show max (GrowAmortized.minNZ 24) (max (2 * GrowOne.capOf st1.data) (GrowOne.capOf st1.data + 1)) * 24 ≤
        2 ^ 63 - 8
      rw [show GrowAmortized.minNZ 24 = 4 from rfl, hcapE]
      omega
  -- The old block's bytes: fresh at `d0`, in the buffer.
  have hold' : ∀ a, InRange (GrowOne.ptrOf st1.data) (GrowOne.osz 24 st1.data) a →
      capAt st.data.dmem (F m + BitVec.ofNat 64 hv) ≠ 0 ∧
      InRange (ptrAt st.data.dmem (F m + BitVec.ofNat 64 hv)) (capAt st.data.dmem (F m + BitVec.ofNat 64 hv) * 24) a :=
    fun a ha => by
      unfold GrowOne.osz at ha
      split at ha
      · exact absurd ha (by simp [InRange])
      · rename_i hc0
        rw [hcapE] at hc0 ha
        rw [hptrE] at ha
        exact ⟨hc0, ha⟩
  have hold : ∀ a, InRange (GrowOne.ptrOf st1.data) (GrowOne.osz 24 st1.data) a → d0.get? a = none := fun a ha => by
    obtain ⟨hc0, ha⟩ := hold' a ha
    obtain ⟨i, hi, rfl⟩ := in_off' ha
    exact (hvv.own hc0).2.2.2.2.2 i hi
  have hW1 : (GrowOne.W st1.data).toNat + (stack + 216) ≤ (F m).toNat - 8 := by omega
  let X : BitVec 64 → Prop := fun a => InRange (F m + BitVec.ofNat 64 hv) 16 a ∨
    InRange (GrowOne.ptrOf st1.data) (GrowOne.osz 24 st1.data) a ∨ st1.data.dmem.get? a = none ∨
    InRange base size a ∨ InRange (GrowOne.W st1.data) (stack + 216) a
  have hXb : ∀ o < 944, (o < hv ∨ hv + 16 ≤ o) → ¬X (F m + BitVec.ofNat 64 o) := fun o ho hoo hx => by
    have hs := frame_some hpre hk0 (o := o) (j := 0) (by omega)
    rw [BitVec.add_zero] at hs
    rcases hx with hx | hx | hx | hx | hx
    · rw [inRange_iff (by omega), hFv, tF o ho] at hx; omega
    · rw [hold _ hx] at hs; exact absurd hs (by decide)
    · have := frame_some hpre hk1 (o := o) (j := 0) (by omega); rw [BitVec.add_zero, hx] at this
      exact absurd this (by decide)
    · rw [inRange_iff hbw, tF o ho] at hx; omega
    · rw [inRange_iff (by omega), tF o ho] at hx; omega
  refine CallFrame.free hfx1.cf hpc1 hgo hP (X := X)
    (Rf := InRange (GrowOne.ptrOf st1.data) (GrowOne.osz 24 st1.data))
    (fun d' hq => ⟨hq.2.2.1.mono fun a ha => ?_, hq.2.2.2⟩)
    (fun x hx i hi => by
      rw [off2]; exact hXb _ (by have := ws_off m x hx; omega) (.inr (by have := ws_off m x hx; omega)))
    fun st2 hpc2 hsp2 hq hcfo hcs2 => ?_
  · rcases ha with ha | ha | ha | ha | ha
    · exact .inl (by rwa [hdi1] at ha)
    · exact .inr (.inl ha)
    · obtain ⟨i, hi, rfl⟩ := in_off' ha
      by_cases hin : InRange (GrowOne.ptrOf st1.data) (GrowOne.osz 24 st1.data) (word d'.dmem
          (GrowOne.selfOf st1.data + BitVec.ofNat 64 8) + BitVec.ofNat 64 i)
      · exact .inr (.inl hin)
      · exact .inr (.inr (.inl (hq.2.1.2.2.2.2.2.2.1 i hi hin)))
    · exact .inr (.inr (.inr (.inl ha)))
    · exact .inr (.inr (.inr (.inr ha)))
  obtain ⟨hcapw, hmv, hso, hsvo⟩ := hq
  generalize hp' : word st2.data.dmem (GrowOne.selfOf st1.data + BitVec.ofNat 64 8) = p' at hmv hso
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11⟩ := hmv
  have hf2 : SameOutside st1.data.dmem st2.data.dmem X := hso.mono fun a ha => by
    rcases ha with ha | ha | ha | ha | ha
    · exact .inl (by rwa [hdi1] at ha)
    · exact .inr (.inl ha)
    · obtain ⟨i, hi, rfl⟩ := in_off' ha
      by_cases hin : InRange (GrowOne.ptrOf st1.data) (GrowOne.osz 24 st1.data) (p' + BitVec.ofNat 64 i)
      · exact .inr (.inl hin)
      · exact .inr (.inr (.inl (m7 i hi hin)))
    · exact .inr (.inr (.inr (.inl ha)))
    · exact .inr (.inr (.inr (.inr ha)))
  have hd0old : ∀ x, (d0.get? x).isSome → ¬InRange (GrowOne.ptrOf st1.data) (GrowOne.osz 24 st1.data) x :=
    fun x hx hin => by rw [hold x hin] at hx; exact absurd hx (by decide)
  have hnewd0 : ∀ i < GrowOne.newCap 24 st1.data * 24, d0.get? (p' + BitVec.ofNat 64 i) = none := fun i hi => by
    by_cases hin : InRange (GrowOne.ptrOf st1.data) (GrowOne.osz 24 st1.data) (p' + BitVec.ofNat 64 i)
    · exact hold _ hin
    · exact fresh0 hpre hfx1.fr hk1 (not_inRange_of_apart m4 m2 hbw hi) (m7 i hi hin)
  have hnc4 : 4 ≤ GrowOne.newCap 24 st1.data := by
    show 4 ≤ max (GrowAmortized.minNZ 24) (max (2 * GrowOne.capOf st1.data) (GrowOne.capOf st1.data + 1))
    rw [show GrowAmortized.minNZ 24 = 4 from rfl]; omega
  -- A byte of `st1` off the old block is off the new one, and neither block's address.
  have hnb : ∀ x, (st1.data.dmem.get? x).isSome → ¬InRange (GrowOne.ptrOf st1.data) (GrowOne.osz 24 st1.data) x →
      ¬InRange p' (GrowOne.newCap 24 st1.data * 24) x := fun x hx ho hin => by
    obtain ⟨i, hi, rfl⟩ := in_off' hin
    rw [m7 i hi ho] at hx; exact absurd hx (by decide)
  have hlvx : ∀ x, (st1.data.dmem.get? x).isSome →
      ¬InRange (GrowOne.ptrOf st1.data) (GrowOne.osz 24 st1.data) x →
      live st2.data.dmem x = live st1.data.dmem x := fun x hx ho => by
    refine m11 x (fun hn e => ho ?_) fun e => hnb x hx ho ?_
    · rw [e]; unfold InRange; rw [BitVec.sub_self]; simp; omega
    · rw [e]; unfold InRange; rw [BitVec.sub_self]; simp; omega
  have hkm2 : Kept m.dmem st2.data.dmem := fun x hx => hcfo.kept x (hd0old x (hk0 x hx)) hx
  have hcf2 : CallFrame m (F m) (ws m) st2.data := CallFrame.rebase hcfo rfl hkm2
  have hfw2 : WordsAt st2.data.dmem (F m) (fws m) := hfx1.fw.keep hf2 fun x hx j hj => by
    have h1 : x.1 ∈ (fws m).map Prod.fst := List.mem_map.mpr ⟨x, hx, rfl⟩
    rw [fws_fst'] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rw [off2]
    exact hXb _ (by omega) (by omega)
  have hlv2 : ∀ x, (d0.get? x).isSome → live st2.data.dmem x = live st1.data.dmem x := fun x hx =>
    hlvx x (hfx1.kd x hx) (hd0old x hx)
  have hfx2 : TFix m t d0 st2 := TFix.stepD hpre hfx1 hcf2 hfw2 hf2 (fun a ha => by
      rcases ha with ha | ha | ha | ha | ha
      · refine .inl (.inl ?_)
        rw [inRange_iff (by omega), hFv] at ha
        rw [inRange_iff (by omega)]; omega
      · exact .inl (.inr (.inr (.inr (hold a ha))))
      · exact .inr ha
      · exact .inl (.inr (.inr (.inl ha)))
      · exact .inl (xk_win hpre d0 (by omega) (by omega) ha))
    (fun i hi => hXb _ (by omega) (by omega)) hlv2 (fun x hx => hsvo.2.1 x (hd0old x hx) (hfx1.kd x hx))
  have hrsp2 : rspOf st2.data = F m := by rw [hsp2, hsp1]; exact BitVec.sub_add_cancel _ _
  -- Frame bytes and words kept.
  have kb2 : ∀ o < 944, (o < hv ∨ hv + 16 ≤ o) →
      st2.data.dmem.get? (F m + BitVec.ofNat 64 o) = st.data.dmem.get? (F m + BitVec.ofNat 64 o) :=
    fun o ho hoo => (hf2 _ (hXb o ho hoo)).trans (kb1 o ho)
  -- The walk's and the callee's changes together.
  have hmissL : ∀ a : BitVec 64, d0.get? a = none → ¬∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat))],
      (Fb m).toNat + p.2.1 ≤ a.toNat ∧ a.toNat < (Fb m).toNat + p.2.2 := fun a h0 hx => by
    have := hlim a hx
    have hs := win_some hpre (a := a) (by rw [inRange_iff (by omega)]; omega)
    have := hk0 a hs; rw [h0] at this; exact absurd this (by decide)
  have hmissX : ∀ a, d0.get? a = none → ¬InRange base size a → (st.data.dmem.get? a).isSome →
      ¬InRange (GrowOne.ptrOf st1.data) (GrowOne.osz 24 st1.data) a → ¬X a := fun a h0 hg hs ho hx => by
    rcases hx with hx | hx | hx | hx | hx
    · obtain ⟨i, hi, rfl⟩ := in_off' hx
      have := frame_some hpre hk0 (o := hv) (j := i) (by omega); rw [h0] at this; exact absurd this (by decide)
    · exact ho hx
    · have := hkw a hs; rw [hx] at this; exact absurd this (by decide)
    · exact hg hx
    · rw [inRange_iff (by omega)] at hx
      have hs' := win_some hpre (a := a) (by rw [inRange_iff (by omega)]; omega)
      have := hk0 a hs'; rw [h0] at this; exact absurd this (by decide)
  have hX12f : ∀ o < 944, (o < hv ∨ hv + 16 ≤ o) → ¬((∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat))],
      (Fb m).toNat + p.2.1 ≤ (F m + BitVec.ofNat 64 o).toNat ∧
      (F m + BitVec.ofNat 64 o).toNat < (Fb m).toNat + p.2.2) ∨
      X (F m + BitVec.ofNat 64 o)) :=
    fun o ho hoo hx => hx.elim (fun hl => by have := hlim _ hl; rw [tF o ho] at this; omega) (hXb o ho hoo)
  have hnc : GrowOne.newCap 24 st1.data * 24 ≤ 2 ^ 63 - 8 := hP.fit
  have hcap2 : capAt st2.data.dmem (F m + BitVec.ofNat 64 hv) = GrowOne.newCap 24 st1.data := by
    unfold capAt; rw [← hdi1, hcapw, lt64 (by omega)]
  have hptr2 : ptrAt st2.data.dmem (F m + BitVec.ofNat 64 hv) = p' := by
    unfold PushKit.ptrAt; rw [← hdi1]; exact hp'
  have hncge : capAt st.data.dmem (F m + BitVec.ofNat 64 hv) ≤ GrowOne.newCap 24 st1.data := by
    rw [← hcapE]; show _ ≤ max _ _; omega
  have hcp : ∀ j < capAt st.data.dmem (F m + BitVec.ofNat 64 hv) * 24, st2.data.dmem.get? (p' + BitVec.ofNat 64 j) =
      st.data.dmem.get? (ptrAt st.data.dmem (F m + BitVec.ofNat 64 hv) + BitVec.ofNat 64 j) := fun j hj => by
    have hc0 : capAt st.data.dmem (F m + BitVec.ofNat 64 hv) ≠ 0 := by omega
    have hosz : GrowOne.osz 24 st1.data = capAt st.data.dmem (F m + BitVec.ofNat 64 hv) * 24 := by
      unfold GrowOne.osz; rw [hcapE]; simp [hc0]
    rw [m6 j (Nat.lt_min.mpr ⟨by rw [hosz]; omega, by omega⟩), hptrE]
    exact f1 _ fun hx => hmissL _ ((hvv.own hc0).2.2.2.2.2 j (by omega)) hx
  have h13 : reg st2.data .r13 = F m + 160#64 :=
    (hcs2 .r13 rfl).trans (((reg_of hm1 h13s).trans (eval_ptr rfl 176)).trans (Fb_add m 160))
  obtain ⟨hfs, hlen2, hVC⟩ := growPost h hhv hfull hkw (f1.trans hf2) hmissL hmissX hX12f hold' hnc hncge
    (by rw [← hcapE]; show _ < max _ _; omega) hcap2 hptr2 ⟨m1, m9, m3, m2, m4, hnewd0⟩ hcp hnb
    (fun x hx ho => (hlvx x hx ho).trans (hlv1 x)) kb2 hfx2 hrsp2 h13
  exact cont st2 hpc2 hfs hlen2 kb2 hcs2 hVC

end

end X86.Pilot.LayoutOf
