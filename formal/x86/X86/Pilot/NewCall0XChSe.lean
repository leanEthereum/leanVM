module

public import X86.Pilot.NewCall0XChGa
public import X86.Pilot.SpecExtendLvMc
public import X86.Pilot.ByteVecKit
public import X86.Code.F.Spec_extend_0f894c1a

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop, appending to the inputs

`se_call`: from a walk's call of `spec_extend(SP + 96, src, src + n)` (the walk writing the frame ranges `lim`, which
miss what `YB` reads, the running chains' header and the inputs' header), back at the return with `YB`, the running
chains' block, the inputs' vector holding the `n` bytes at `src` appended, the callee-saved registers, and the frame
outside the inputs' header kept.
-/

namespace X86.Pilot.NewCall0XChSe

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.GrowKit X86.Pilot.ExtKit
  X86.Pilot.ADCallees X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel
  X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4
  X86.Pilot.NewCall0XChModel X86.Pilot.NewCall0XChCuts X86.Pilot.NewCall0XChKit X86.Pilot.NewCall0XChAl
  X86.Pilot.NewCall0XChKit3 X86.Pilot.NewCall0XChKit4 X86.Pilot.STHPush X86.Pilot.NewCall0XChGa

@[expose] public section

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- What a walk writing `lim` and `se_call` change, from the walk's start. -/
abbrev SeY (m : MachineData) (lim : List (Nat × Nat × Nat)) (q : BitVec 64) : Prop :=
  WW m lim q ∨ (WW m [(0, 112, 136)] q ∨ (q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 3392 ≤ q.toNat))

omit [AllocModel] [XHostV] in
theorem kf_se {lim : List (Nat × Nat × Nat)} {o n : Nat} (h1 : keepB lim o n = true)
    (h2 : keepB [(0, 112, 136)] o n = true) : KF m (SeY m lim) o n :=
  kf_or (kf_walk h1) (kf_or (kf_walk h2) (kf_out (fun _ hq => hq) (keepB_of h1).1))

omit [XHostV] in
/-- A source range in the frame from 16, away from the inputs' header. -/
theorem src_frame (hpre : Pre m) {st : MachineState} (hB : XB m i d0 st) {o n : Nat} (hn : 0 < n) (h1 : o + n ≤ 3376)
    (h2 : 120 ≤ o ∨ o + n ≤ 96) :
    Mapped d0 (SP m + BitVec.ofNat 64 o) n ∧ NoWrap (SP m + BitVec.ofNat 64 o) n ∧
      Apart (SP m + BitVec.ofNat 64 o) n (R m + BitVec.ofNat 64 8 - BitVec.ofNat 64 (stack + 248)) (stack + 256) ∧
      Apart (SP m + BitVec.ofNat 64 o) n (SP m + BitVec.ofNat 64 96) 24 ∧
      Apart (SP m + BitVec.ofNat 64 o) n base size := by
  obtain ⟨g0, -, g2, g3, g4, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have kG := hpre.kG
  unfold Apart at kG
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have ho : (SP m + BitVec.ofNat 64 o).toNat = (R m).toNat + (16 + o) := by rw [sp_r]; exact r_off hpre (by omega)
  have hv : (SP m + BitVec.ofNat 64 96).toNat = (R m).toNat + 112 := by rw [sp_r]; exact r_off hpre (by decide)
  have hw : (R m + BitVec.ofNat 64 8 - BitVec.ofNat 64 (stack + 248)).toNat = (R m).toNat + 8 - (stack + 248) := by
    rw [toNat_below (by rw [hR8]; omega_only [g0, g3, hK]), hR8]
  have hp := part_ok (z_d0 hpre hB) hpre.kNw (Kept.refl _) (b := SP m + BitVec.ofNat 64 o) (n := n)
    (by rw [ho]; omega_only [g0, g2, g3, hK]) (by rw [ho]; omega_only [g0, g2, g3, hK, h1])
  exact ⟨hp.1, hp.2, by unfold Apart; rw [ho, hw]; omega_only [g0, g3, hK],
    by unfold Apart; rw [ho, hv]; omega_only [h2, hn],
    by unfold Apart; rw [ho]; omega_only [kG, g0, g2, g3, hK, h1, hn]⟩

/-- **A `spec_extend` call** appending `n` bytes at `src` to the inputs' vector from a walk's leaf. -/
theorem se_call {k ret : Nat} {env : Env}
    (hse : Spec (Labels.label X86.Code.F.Spec_extend_0f894c1a.sym) SpecExtend.Pre SpecExtend.PostLv)
    (hpre : Pre m) {f : Nat} {st st1 : MachineState} (hY : YB m i d0 f st)
    (hrb : RB m i d0 st.data.dmem (run m i f)) {bs : List UInt8} (hD : DV m i d0 st.data.dmem bs)
    {lim : List (Nat × Nat × Nat)} (hl : inF lim = true) (hxl : xbLim lim = true) (hlk : keepB lim 32 16 = true)
    (hlv : keepB lim 96 24 = true) (hly : ykB lim = true)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (WW m lim))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) (hrdi : reg st1.data .rdi = SP m + BitVec.ofNat 64 96)
    {src : BitVec 64} {n : Nat} (hrsi : reg st1.data .rsi = src) (hrdx : reg st1.data .rdx = src + BitVec.ofNat 64 n)
    (hn : 0 < n) (hbl : bs.length + n < 2 ^ 62) (hsM : Mapped d0 src n) (hsN : NoWrap src n)
    (hsW : Apart src n (R m + BitVec.ofNat 64 8 - BitVec.ofNat 64 (stack + 248)) (stack + 256))
    (hsV : Apart src n (SP m + BitVec.ofNat 64 96) 24) (hsG : Apart src n base size)
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Spec_extend_0f894c1a.sym ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → YB m i d0 f st2 →
      RB m i d0 st2.data.dmem (run m i f) → pR m st2.data.dmem = pR m st.data.dmem →
      DV m i d0 st2.data.dmem (bs ++ bytesOf st1.data.dmem src n) →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      SameOutside st1.data.dmem st2.data.dmem (fun q => WW m [(0, 112, 136)] q ∨
        (q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 3392 ≤ q.toNat)) →
      Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hB := hY.xh.xb
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have kG := hpre.kG
  unfold Apart at kG
  have hk01 : Kept d0 st1.data.dmem := hB.kp.trans hk1
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans hk01
  -- The walk as a change.
  have c1 := chg_walk hpre hB hf1 hk1 hl
  have hyk1 := yk_walk (m := m) hly
  obtain ⟨-, hb1⟩ := hat_chg hpre hY c1 hyk1 fun x hx => absurd hx (by simp)
  have h32 := kf_word hpre hf1 (kf_sub (kf_walk (m := m) hlk) (o' := 32) (n' := 8) (by omega) (by omega))
  have h40 := kf_word hpre hf1 (kf_sub (kf_walk (m := m) hlk) (o' := 40) (n' := 8) (by omega) (by omega))
  have hhd := kf_get hpre hf1 (kf_walk (m := m) hlv)
  have hD1 := dv_chg c1 hD hhd h32 h40 hb1 fun x hx => absurd hx (by simp)
  have hrb1 := rb_chg c1 hrb h32 h40 hb1 fun x hx => absurd hx (by simp)
  have hp1 : ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 96) = ptrAt st.data.dmem (SP m + BitVec.ofNat 64 96) :=
    (hdr_at hhd (Nat.le_refl _)).2.1
  have hc1 : capAt st1.data.dmem (SP m + BitVec.ofNat 64 96) = capAt st.data.dmem (SP m + BitVec.ofNat 64 96) := by
    unfold capAt; rw [(hdr_at hhd (Nat.le_refl _)).1]
  have hF1 := hD1.blk.1
  have hv96 : (SP m + BitVec.ofNat 64 96).toNat = (R m).toNat + 112 := by rw [sp_r]; exact r_off hpre (by decide)
  -- `spec_extend`'s window below the return address.
  have hWS1 : (SpecExtend.WS st1.data).toNat = (R m).toNat + 8 - (stack + 248) := by
    unfold SpecExtend.WS
    rw [hsp1, toNat_below (by rw [hR8]; omega_only [g0, g3, hK]), hR8]
  have hWSe : SpecExtend.WS st1.data = R m + BitVec.ofNat 64 8 - BitVec.ofNat 64 (stack + 248) := by
    unfold SpecExtend.WS; rw [hsp1]
  have hWd0 := part_ok (z_d0 hpre hB) hpre.kNw (Kept.refl _) (b := SpecExtend.WS st1.data) (n := stack + 256)
    (by omega_only [hWS1, g0, g2, g3, hK]) (by omega_only [hWS1, g0, g2, g3, hK])
  have hvd0 := part_ok (z_d0 hpre hB) hpre.kNw (Kept.refl _) (b := SP m + BitVec.ofNat 64 96) (n := 24)
    (by rw [hv96]; omega_only [g0, g2, g3, hK]) (by rw [hv96]; omega_only [g0, g2, g3, hK])
  have hvM := part_ok hpre.kMap hpre.kNw hkm1 (b := SP m + BitVec.ofNat 64 96) (n := 24)
    (by rw [hv96]; omega_only [g0, g2, g3, hK]) (by rw [hv96]; omega_only [g0, g2, g3, hK])
  have hvG : Apart (SP m + BitVec.ofNat 64 96) 24 base size := by
    unfold Apart; rw [hv96]; omega_only [kG, g0, g2, g3, hK]
  have hvW : Apart (SP m + BitVec.ofNat 64 96) 24 (SpecExtend.WS st1.data) (stack + 256) := by
    unfold Apart; rw [hv96, hWS1]; omega_only [g0, g3, hK]
  have hs : SpecExtend.selfOf st1.data = SP m + BitVec.ofNat 64 96 := hrdi
  have hsrc : SpecExtend.srcOf st1.data = src := hrsi
  have hn64 : n < 2 ^ 64 := by omega_only [hbl]
  have hnB : SpecExtend.nOf st1.data = n := by
    unfold SpecExtend.nOf SpecExtend.nB
    rw [hrdx, hrsi, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hlenO : SpecExtend.lenOf st1.data = bs.length := by unfold SpecExtend.lenOf; rw [hs]; exact hD1.len
  have hcapO : SpecExtend.capOf st1.data = capAt st1.data.dmem (SP m + BitVec.ofNat 64 96) := by
    unfold SpecExtend.capOf; rw [hs]; rfl
  have hptrO : SpecExtend.ptrOf st1.data = ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 96) := by
    unfold SpecExtend.ptrOf; rw [hs]; rfl
  have hosz : oszW 1 st1.data.dmem (SP m + BitVec.ofNat 64 96) =
      capAt st1.data.dmem (SP m + BitVec.ofNat 64 96) * 1 := by
    unfold oszW
    split
    · next h => exact absurd h hD1.pos
    · rfl
  have hdr : Hdr 1 st1.data.dmem (SP m + BitVec.ofNat 64 96) (SpecExtend.WS st1.data) (stack + 256) := by
    refine ⟨hvM.1, hvM.2, hvG, hvW, hD1.va.le, hD1.va.capOk, fun hc => ?_⟩
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hD1.va.own hc
    exact ⟨o1, o2, o3, o4, o5, apart_fresh hF1.pos (by omega_only []) hF1.nw hF1.fresh hWd0.1, o6⟩
  have hP : SpecExtend.Pre st1.data := by
    refine ⟨by rw [hsp1, hR8]; omega_only [g0, g3, hK], by rw [hsp1, hR8]; omega_only [g5],
      hWd0.1.of_kept hk01, hWd0.2, by unfold Apart; rw [hWS1]; omega_only [kG, g0, g2, g3, hK],
      by rw [hs]; exact hdr, by rw [hsrc, hnB]; exact hsM.of_kept hk01, by rw [hsrc, hnB]; exact hsN,
      by rw [hsrc, hnB, hWSe]; exact hsW, by rw [hsrc, hnB, hs]; exact hsV, by rw [hsrc, hnB]; exact hsG,
      fun hc => ?_, fun hlt => ?_, hdf1.trans (hB.cf.df.trans hpre.df)⟩
    · rw [hsrc, hnB, hptrO, hcapO]
      exact (apart_fresh hF1.pos hn hF1.nw hF1.fresh hsM).symm
    · rw [hcapO, hlenO, hnB] at hlt ⊢
      exact ⟨by omega_only [hbl], Nat.max_le.mpr ⟨by omega_only [hbl],
        Nat.max_le.mpr ⟨by omega_only [hbl, hlt], by omega_only [hbl]⟩⟩⟩
  refine call_leaf hpc hse hP fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨⟨hR, hlw, hby, hfr, hsv⟩, hLv⟩ := hQ
  unfold SpecExtend.Chg SpecExtend.Old SpecExtend.ptrOf at hfr
  unfold SpecExtend.Old SpecExtend.ptrOf at hsv
  unfold SpecExtend.LiveK SpecExtend.capOf SpecExtend.ptrOf at hLv
  rw [hs] at hR hlw hby hfr hsv hLv
  rw [hnB] at hR
  rw [hlenO, hnB] at hlw
  rw [hlenO, hnB, hsrc] at hby
  rw [hosz] at hfr hsv
  -- The call as a change touching the old block.
  have hold : ∀ q, InRange (ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 96))
      (capAt st1.data.dmem (SP m + BitVec.ofNat 64 96) * 1) q → d0.get? q = none := fun q hq => fresh_at hF1.fresh hq
  have hnew : ∀ j < capAt st2.data.dmem (SP m + BitVec.ofNat 64 96) * 1,
      d0.get? (ptrAt st2.data.dmem (SP m + BitVec.ofNat 64 96) + BitVec.ofNat 64 j) = none := fun j hj => by
    by_cases hin : InRange (ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 96))
      (capAt st1.data.dmem (SP m + BitVec.ofNat 64 96) * 1) (ptrAt st2.data.dmem (SP m + BitVec.ofNat 64 96) +
        BitVec.ofNat 64 j)
    · exact hold _ hin
    · exact STPush.none_of_kept hk01 (hR.fresh j hj (by rw [hosz]; exact hin))
  have hroom : bs.length + n ≤ capW st2.data.dmem (SP m + BitVec.ofNat 64 96) := by
    have := hR.room
    rw [show lenW st1.data.dmem (SP m + BitVec.ofNat 64 96) = bs.length from hD1.len] at this
    exact this
  have hc2 : 0 < capAt st2.data.dmem (SP m + BitVec.ofNat 64 96) * 1 := by
    show 0 < capW st2.data.dmem (SP m + BitVec.ofNat 64 96) * 1
    omega
  obtain ⟨b1, b2, b3, b4, b5⟩ := hR.buf (by omega)
  have hd0none : ∀ q, (d0.get? q).isSome → d0.get? q = none → False := fun q h1 h2 => by
    rw [h2] at h1; exact absurd h1 (by decide)
  have hWNW : NoWrap (SpecExtend.WS st1.data) (stack + 248) := hWd0.2.mono (by omega)
  have hout : ∀ q, (InRange (ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 96))
      (capAt st1.data.dmem (SP m + BitVec.ofNat 64 96) * 1) q ∨
      InRange (ptrAt st2.data.dmem (SP m + BitVec.ofNat 64 96)) (capAt st2.data.dmem (SP m + BitVec.ofNat 64 96) * 1)
        q ∨ InRange base size q ∨ InRange (SpecExtend.WS st1.data) (stack + 248) q) →
      q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 3392 ≤ q.toNat := fun q hq => by
    rcases hq with hq | hq | hq | hq
    · have := fresh_out hpre hB hF1.fresh hq; omega
    · have := fresh_out hpre hB hnew hq; omega
    · have := fo_reg hpre hq; omega
    · rw [inRange_iff hWNW, hWS1] at hq; omega_only [hq, g0, g3, hK]
  have hfr' : SameOutside st1.data.dmem st2.data.dmem fun q => WW m [(0, 112, 136)] q ∨
      (InRange (ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 96)) (capAt st1.data.dmem (SP m + BitVec.ofNat 64 96) * 1)
        q ∨ InRange (ptrAt st2.data.dmem (SP m + BitVec.ofNat 64 96))
          (capAt st2.data.dmem (SP m + BitVec.ofNat 64 96) * 1) q ∨ InRange base size q ∨
        InRange (SpecExtend.WS st1.data) (stack + 248) q) :=
    hfr.mono fun q hq => by
      rcases hq with hq | hq
      · rw [inRange_iff hvM.2, hv96] at hq
        exact .inl ⟨(0, 112, 136), List.mem_singleton_self _, by dsimp only; omega, by dsimp only; omega⟩
      · exact .inr hq
  have c2 : Chg d0 st1.data.dmem st2.data.dmem [(ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 96),
      capAt st1.data.dmem (SP m + BitVec.ofNat 64 96) * 1)] fun q => WW m [(0, 112, 136)] q ∨
      (InRange (ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 96)) (capAt st1.data.dmem (SP m + BitVec.ofNat 64 96) * 1)
        q ∨ InRange (ptrAt st2.data.dmem (SP m + BitVec.ofNat 64 96))
          (capAt st2.data.dmem (SP m + BitVec.ofNat 64 96) * 1) q ∨ InRange base size q ∨
        InRange (SpecExtend.WS st1.data) (stack + 248) q) := by
    refine ⟨hfr', fun q hq => ?_, fun q hq hL => hsv.2.1 q (hL _ (List.mem_singleton_self _)) hq,
      fun q hq hL => ?_, fun x hx => by rw [List.mem_singleton.mp hx]; exact hF1.nw⟩
    · rcases hq with ⟨x, hx, h1, h2⟩ | hq | hq | hq | hq
      · simp only [List.mem_singleton] at hx
        subst hx
        exact .inl (fr_d0 hpre hB (by dsimp only at h1; omega) (by dsimp only at h2; omega))
      · exact .inr (.inr (.inr ⟨_, List.mem_singleton_self _, hq⟩))
      · by_cases hin : InRange (ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 96))
          (capAt st1.data.dmem (SP m + BitVec.ofNat 64 96) * 1) q
        · exact .inr (.inr (.inr ⟨_, List.mem_singleton_self _, hin⟩))
        · obtain ⟨j, hj, rfl⟩ := PushSiteKit.of_inRange hq
          exact .inr (.inr (.inl (hR.fresh j hj (by rw [hosz]; exact hin))))
      · exact .inr (.inl hq)
      · rw [inRange_iff hWNW, hWS1] at hq
        exact .inl (win_d0' hpre hB (s := stack + 248) (by omega) (by omega_only [hq, g0, g3, hK]))
    · have hn0 : q ≠ ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 96) := fun e => hL _ (List.mem_singleton_self _) (by
        rw [e]; exact in_self hF1.pos)
      refine hLv q (fun _ => hn0) fun e => ?_
      by_cases hin : InRange (ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 96))
          (capAt st1.data.dmem (SP m + BitVec.ofNat 64 96) * 1) q
      · exact hL _ (List.mem_singleton_self _) hin
      · have := hR.fresh 0 hc2 (by rw [hosz, BitVec.add_zero]; exact fun h => hin (by rw [e]; exact h))
        rw [BitVec.add_zero] at this
        rw [e, this] at hq
        exact absurd hq (by decide)
  have c := chg_trans c1 c2
  have hyk := yk_or hyk1 (yk_or (yk_walk (m := m) (lim := [(0, 112, 136)]) (by decide)) (yk_out hout))
  have hOld : OB m i d0 st.data.dmem (ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 96))
      (capAt st1.data.dmem (SP m + BitVec.ofNat 64 96) * 1) := by
    rw [hp1, hc1]; exact hD.blk
  obtain ⟨hH2, hb2⟩ := hat_chg hpre hY c hyk (hb_apart fun x hx => by
    simp only [List.nil_append, List.mem_singleton] at hx
    subst hx
    exact hOld)
  have hk02 : Kept d0 st2.data.dmem := fun q hq => hsv.2.1 q (fun hin => hd0none q hq (hold q hin)) (hk01 q hq)
  have hlv02 : ∀ q, (d0.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := fun q hq => by
    rw [c.lv q (hB.kp q hq) fun x hx hin => by
      simp only [List.nil_append, List.mem_singleton] at hx
      subst hx
      exact hd0none q hq (hold q hin)]
  have hB2 : XB m i d0 st2 := by
    refine xb_move hpre hB c.sf (fun q hq => ?_) (fun q hq o ho => ?_) hk02 (hsv.2.2.trans hdf1)
      (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl) hlv02
    · rcases hq with ⟨x, hx, h1, h2⟩ | ⟨x, hx, h1, h2⟩ | hq | hq | hq | hq
      · have := List.all_eq_true.mp hl x hx
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
        exact .inl (r_in_Z hpre (by omega_only [h1]) (by omega_only [h2, this.2]))
      · simp only [List.mem_singleton] at hx
        subst hx
        exact .inl (r_in_Z hpre (by dsimp only at h1; omega) (by dsimp only at h2; omega))
      · exact .inr (.inr (hold q hq))
      · obtain ⟨j, hj, rfl⟩ := PushSiteKit.of_inRange hq
        exact .inr (.inr (hnew j hj))
      · exact .inr (.inl hq)
      · rw [inRange_iff hWNW, hWS1] at hq
        exact .inl (by rw [inRange_iff g4]; omega_only [hq, g0, g2, g3, hK])
    · have h832 : (o = 832 ∨ 1072 ≤ o) ∧ o + 8 ≤ 3392 ∧ (o + 8 ≤ 112 ∨ 136 ≤ o) := by
        simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
      rcases hq with ⟨x, hx, h1, h2⟩ | ⟨x, hx, h1, h2⟩ | hq
      · have := List.all_eq_true.mp hxl x hx
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at this
        rcases this.2 o ho with h | h <;> omega_only [h1, h2, h]
      · simp only [List.mem_singleton] at hx
        subst hx
        dsimp only at h1 h2
        omega
      · have := hout q hq
        omega
  have h32' : word st2.data.dmem (SP m + BitVec.ofNat 64 32) = word st.data.dmem (SP m + BitVec.ofNat 64 32) :=
    kf_word hpre c.sf (kf_or (kf_sub (kf_walk (m := m) hlk) (o' := 32) (n' := 8) (by omega) (by omega))
      (kf_or (kf_walk (by decide)) (kf_out hout (by omega))))
  have h40' : word st2.data.dmem (SP m + BitVec.ofNat 64 40) = word st.data.dmem (SP m + BitVec.ofNat 64 40) :=
    kf_word hpre c.sf (kf_or (kf_sub (kf_walk (m := m) hlk) (o' := 40) (n' := 8) (by omega) (by omega))
      (kf_or (kf_walk (by decide)) (kf_out hout (by omega))))
  have hlen2 : lenAt st2.data.dmem (SP m + BitVec.ofNat 64 96) = bs.length + n := by
    unfold lenAt; rw [hlw, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega_only [hbl])
  have hnfb : FB d0 st2.data.dmem (ptrAt st2.data.dmem (SP m + BitVec.ofNat 64 96))
      (capAt st2.data.dmem (SP m + BitVec.ofNat 64 96) * 1) := ⟨hc2, b2, b3, b4, hnew, b5⟩
  have hnob : ∀ y ∈ HB m i st2.data.dmem, y.2 ≠ 0 → Apart (ptrAt st2.data.dmem (SP m + BitVec.ofNat 64 96))
      (capAt st2.data.dmem (SP m + BitVec.ofNat 64 96) * 1) y.1 y.2 := by
    rw [hb2]
    intro y hy hne
    have fb := hY.xh.h.2.2 y hy hne
    refine apart_of_out b2 hc2 fb.pos fun j hj hin => ?_
    by_cases hio : InRange (ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 96))
      (capAt st1.data.dmem (SP m + BitVec.ofNat 64 96) * 1) (y.1 + BitVec.ofNat 64 j)
    · exact nin_ap (hOld.2 y hy hne) hF1.nw fb.nw hio (inRange_add fb.nw hj)
    · obtain ⟨j', hj', e⟩ := PushSiteKit.of_inRange hin
      have h1 : st1.data.dmem.get? (ptrAt st2.data.dmem (SP m + BitVec.ofNat 64 96) + BitVec.ofNat 64 j') = none :=
        hR.fresh j' hj' (by
          rw [hosz]
          show ¬InRange (ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 96))
            (capAt st1.data.dmem (SP m + BitVec.ofNat 64 96) * 1)
            (ptrAt st2.data.dmem (SP m + BitVec.ofNat 64 96) + BitVec.ofNat 64 j')
          rw [← e]
          exact hio)
      have h2 := hk1 _ (fb.map j hj)
      rw [e, h1] at h2
      exact absurd h2 (by decide)
  have hva2 : VecAt st2.data.dmem (SP m + BitVec.ofNat 64 96) 1 :=
    ⟨by rw [hlen2]; exact hroom, hR.capOk,
      fun _ => ⟨b1, b5, b3, b2, b4, apart_fresh hc2 (by decide) b2 hnew hvd0.1⟩⟩
  have hsep : Apart (ptrAt st2.data.dmem (SP m + BitVec.ofNat 64 96))
      (capAt st2.data.dmem (SP m + BitVec.ofNat 64 96) * 1) (pR m st2.data.dmem) (cR m st2.data.dmem * 8) := by
    have e1 : pR m st2.data.dmem = pR m st1.data.dmem := h32'.trans h32.symm
    have e2 : cR m st2.data.dmem = cR m st1.data.dmem := by unfold cR; rw [h40'.trans h40.symm]
    rw [e1, e2]
    have fr := hrb1.blk.1
    exact hR.apart fr.map fr.nw fr.pos hc2 fun j hj hin => by
      rw [hosz] at hin
      exact nin_ap hD1.sep hF1.nw fr.nw hin (inRange_add fr.nw hj)
  have hkeep : bytesOf st2.data.dmem (ptrAt st2.data.dmem (SP m + BitVec.ofNat 64 96)) bs.length =
      bytesOf st1.data.dmem (ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 96)) bs.length := by
    unfold bytesOf
    exact List.map_congr_left fun j hj => congrArg (fun o => Option.getD o 0)
      (hR.keep j (by
        rw [Nat.mul_one, show lenW st1.data.dmem (SP m + BitVec.ofNat 64 96) = bs.length from hD1.len]
        exact List.mem_range.mp hj))
  refine cont st2 hpc2 (yb_chg hpre hY hB2 hH2 c.sf hyk hY.lt)
    (rb_chg c hrb h32' h40' hb2 fun x hx => by
      simp only [List.nil_append, List.mem_singleton] at hx
      subst hx
      rw [hp1, hc1]
      exact hD.sep.symm) h32'
    ⟨hva2, by rw [hlen2, List.length_append, ByteVecKit.bytesOf_length], by omega, ⟨hnfb, hnob⟩, hsep, ?_⟩
    hsv.1 (hfr'.mono fun q hq => hq.imp id (hout q))
  rw [List.length_append, ByteVecKit.bytesOf_length, ByteVecKit.bytesOf_append, hkeep, hD1.bytes]
  exact congrArg (bs ++ ·) hby

end

end X86.Pilot.NewCall0XChSe
