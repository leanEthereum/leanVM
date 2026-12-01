module

public import X86.Pilot.NewCall0XChKit6
public import X86.Pilot.RdStrKit
public import X86.Pilot.PushSiteKit
public import X86.Code.F.Grow_amortized_64a997ee

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop, the running chains' vector's growth

`ga_call`: from a walk's call of `grow_amortized(self, len, 1, 8, 8)` on the full running chains' vector at 2240 (the
walk writing the return address), back at the return with `YB`, the ends, frame 48, the callee-saved registers, RAX
`Ok`, the vector's elements in a larger block of the round (`RV`), room for one more.
-/

namespace X86.Pilot.NewCall0XChGa

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.GrowKit X86.Pilot.PushLoopKit
  X86.Pilot.ADCallees X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel
  X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4
  X86.Pilot.NewCall0XChModel X86.Pilot.NewCall0XChCuts X86.Pilot.NewCall0XChKit X86.Pilot.NewCall0XChAl
  X86.Pilot.NewCall0XChKit3 X86.Pilot.NewCall0XChKit4 X86.Pilot.STHPush

@[expose] public section

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- A byte of the stack window `s` below the return address: data memory at the head. -/
theorem win_d0' (hpre : Pre m) {st : MachineState} (hB : XB m i d0 st) {q : BitVec 64} {s : Nat}
    (hs : s ≤ stack + 4096) (h : (R m).toNat + 8 - s ≤ q.toNat ∧ q.toNat < (R m).toNat + 8) :
    (d0.get? q).isSome := by
  obtain ⟨g0, -, g2, g3, g4, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  refine STKAt.mapped_in (z_d0 hpre hB) ?_
  rw [inRange_iff g4]
  omega_only [h, g0, g2, g3, g4, hK, hs]

/-- A byte of a block moved from `(p0, n0)`, fresh since the head: not data memory at the head. -/
theorem moved_fresh {d1 d2 : DataMem} {p0 p : BitVec 64} {n0 n al : Nat} (hk : Kept d0 d1)
    (hM : Moved d1 d2 p0 n0 p n al) (hf0 : ∀ q, InRange p0 n0 q → d0.get? q = none) :
    ∀ j < n, d0.get? (p + BitVec.ofNat 64 j) = none := fun j hj => by
  by_cases hin : InRange p0 n0 (p + BitVec.ofNat 64 j)
  · exact hf0 _ hin
  · exact STPush.none_of_kept hk (hM.2.2.2.2.2.2.1 j hj hin)

variable [XHostV]

/-- **A `grow_amortized` call** on the full running chains' vector from a walk's leaf. -/
theorem ga_call {k ret : Nat} {env : Env}
    (hga : Spec (Labels.label X86.Code.F.Grow_amortized_64a997ee.sym) GrowAmortized.PreNN GrowAmortized.PostNN)
    (hpre : Pre m) {f : Nat} {st st1 : MachineState} (hY : YB m i d0 f st)
    (hE : EAt m st.data.dmem fun c => chAt m i c f) (h48 : F48 m st.data.dmem f) {es : List Nat}
    (hV : RV m i d0 st.data.dmem es) (hfull : es.length = capAt st.data.dmem (SP m + BitVec.ofNat 64 2240))
    (hle : es.length ≤ 58)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (WW m [(0, 8, 16)]))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8)
    (hrdi : reg st1.data .rdi = SP m + BitVec.ofNat 64 2240) (hrsi : reg st1.data .rsi = BitVec.ofNat 64 es.length)
    (hrdx : reg st1.data .rdx = BitVec.ofNat 64 1) (hrcx : reg st1.data .rcx = BitVec.ofNat 64 8)
    (hr8 : reg st1.data .r8 = BitVec.ofNat 64 8)
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Grow_amortized_64a997ee.sym ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → YB m i d0 f st2 →
      EAt m st2.data.dmem (fun c => chAt m i c f) → F48 m st2.data.dmem f →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) → reg st2.data .rax = BitVec.allOnes 64 →
      RV m i d0 st2.data.dmem es → es.length < capAt st2.data.dmem (SP m + BitVec.ofNat 64 2240) →
      Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hB := hY.xh.xb
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have kG := hpre.kG
  unfold Apart at kG
  have hbnw := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbnw
  have hk01 : Kept d0 st1.data.dmem := hB.kp.trans hk1
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans hk01
  -- The walk as a change; the vector and the hints at its end.
  have c1 := chg_walk hpre hB hf1 hk1 (by decide)
  have hyk1 := yk_walk (m := m) (lim := [(0, 8, 16)]) (by decide)
  obtain ⟨-, hb1⟩ := hat_chg hpre hY c1 hyk1 fun x hx => absurd hx (by simp)
  have hV1 := rv_chg c1 hV (kf_get hpre hf1 (kf_walk (o := 2240) (n := 24) (by decide))) hb1
    fun x hx => absurd hx (by simp)
  obtain ⟨va1, len1, pos1, blk1, els1⟩ := hV1
  have hVblk := hV.blk
  clear hV
  generalize hv : SP m + BitVec.ofNat 64 2240 = v at *
  have hvN' : v.toNat = (R m).toNat + 2256 := by rw [← hv, sp_r]; exact r_off hpre (by decide)
  have hc1 : capAt st1.data.dmem v = capAt st.data.dmem v := by
    unfold capAt
    rw [← hv, kf_word hpre hf1 (kf_walk (o := 2240) (by decide))]
  have hF1 := blk1.1
  have hcap := va1.capOk
  -- `grow_amortized`'s window below the return address.
  have hW1 : (GrowAmortized.W st1.data).toNat = (R m).toNat + 8 - (stack + 200) := by
    unfold GrowAmortized.W
    rw [hsp1, toNat_below (by rw [hR8]; omega_only [g0, g3, hK]), hR8]
  have hWd0 := part_ok (z_d0 hpre hB) hpre.kNw (Kept.refl _) (b := GrowAmortized.W st1.data) (n := stack + 208)
    (by omega_only [hW1, g0, g2, g3, hK]) (by omega_only [hW1, g0, g2, g3, hK])
  have hwN : NoWrap (GrowAmortized.W st1.data) (stack + 208) := hWd0.2
  have hvM := part_ok hpre.kMap hpre.kNw hkm1 (b := v) (n := 24) (by rw [hvN']; omega_only [g0, g2, g3, hK])
    (by rw [hvN']; omega_only [g0, g2, g3, hK])
  have hvG : Apart v 24 base size := by unfold Apart; rw [hvN']; omega_only [kG, g0, g2, g3, hK]
  have hvW : Apart v 24 (GrowAmortized.W st1.data) (stack + 208) := by
    unfold Apart; rw [hvN', hW1]; omega_only [g0, g3, hK]
  have hs : GrowAmortized.selfOf st1.data = v := hrdi
  have he : GrowAmortized.elemOf st1.data = 8 := by unfold GrowAmortized.elemOf; rw [hr8]; rfl
  have ha : GrowAmortized.alignOf st1.data = 8 := by unfold GrowAmortized.alignOf; rw [hrcx]; rfl
  have hl : GrowAmortized.lenOf st1.data = es.length := by
    unfold GrowAmortized.lenOf; rw [hrsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hd : GrowAmortized.addOf st1.data = 1 := by unfold GrowAmortized.addOf; rw [hrdx]; rfl
  have hco : GrowAmortized.capOf st1.data = capAt st1.data.dmem v := by
    unfold GrowAmortized.capOf capAt; rw [hs]
  have hpo : GrowAmortized.ptrOf st1.data = ptrAt st1.data.dmem v := by
    unfold GrowAmortized.ptrOf ptrAt; rw [hs]
  have hcle : capAt st1.data.dmem v ≤ 58 := by omega
  have hpre1 : GrowAmortized.PreNN st1.data := by
    refine ⟨⟨by rw [ha]; decide, by rw [he]; decide, by rw [hco, he]; exact hcap,
      by rw [hsp1, hR8]; omega_only [g0, g3, hK], by rw [hsp1, hR8]; omega_only [g5],
      hWd0.1.of_kept hk01, hwN, by unfold Apart; rw [hW1]; omega_only [kG, g0, g2, g3, hK],
      by rw [hs]; exact hvM.1.mono (by decide), by rw [hs]; exact hvM.2.mono (by decide),
      by rw [hs]; exact hvG.mono (by decide) (Nat.le_refl _), by rw [hs]; exact hvW.mono (by decide) (Nat.le_refl _),
      fun h0 => ?_, hdf1.trans (hB.cf.df.trans hpre.df)⟩, by rw [hl, hd]; omega_only [hle], ?_⟩
    · rw [hco] at h0
      rw [hco, hpo, he, hs]
      obtain ⟨o1, o2, o3, o4, o5, o6⟩ := va1.own h0
      exact ⟨o1, o2, o3, o4, o5, apart_fresh hF1.pos (by omega_only []) hF1.nw hF1.fresh hWd0.1,
        o6.mono (Nat.le_refl _) (by decide)⟩
    · unfold GrowAmortized.newCap GrowAmortized.minNZ
      rw [he, ha, hl, hd, hco]
      simp only [show ((8 : Nat) = 1) = False from by decide, show ((8 : Nat) < 1025) = True from by decide,
        ↓reduceIte]
      omega
  refine call_leaf hpc hga hpre1 fun st2 hpc2 hsp2 hQ => ?_
  have hax := hQ.2
  obtain ⟨hR2, hcap2, hlen2, hlt2, hM, hfr, hsv⟩ := RdStrKit.growPostA (m := st1.data) (m' := st2.data)
    (d0 := st1.data.dmem) (v := v) (e := 8) hs he (by decide) (VecRel.refl va1) hpre1 hvM.1 hvM.2 hvG hvW hQ
  -- The call as a change touching the old block.
  have hold : ∀ q, InRange (ptrAt st1.data.dmem v) (capAt st1.data.dmem v * 8) q → d0.get? q = none :=
    fun q hq => fresh_at hF1.fresh hq
  have hnew := moved_fresh hk01 hM hold
  have hd0none : ∀ q, (d0.get? q).isSome → d0.get? q = none → False := fun q h1 h2 => by
    rw [h2] at h1; exact absurd h1 (by decide)
  have hWNW : NoWrap (GrowAmortized.W st1.data) (stack + 200) := hwN.mono (by omega)
  have hvNW : NoWrap v 16 := hvM.2.mono (by decide)
  have hfr' : SameOutside st1.data.dmem st2.data.dmem fun q => WW m [(0, 2256, 2272)] q ∨
      (InRange (ptrAt st1.data.dmem v) (capAt st1.data.dmem v * 8) q ∨
        InRange (ptrAt st2.data.dmem v) (capAt st2.data.dmem v * 8) q ∨ InRange base size q ∨
        InRange (GrowAmortized.W st1.data) (stack + 200) q) :=
    hfr.mono fun q hq => by
      rcases hq with hq | hq
      · rw [inRange_iff hvNW, hvN'] at hq
        exact .inl ⟨(0, 2256, 2272), List.mem_singleton_self _, by dsimp only; omega, by dsimp only; omega⟩
      · exact .inr hq
  have hout : ∀ q, (InRange (ptrAt st1.data.dmem v) (capAt st1.data.dmem v * 8) q ∨
      InRange (ptrAt st2.data.dmem v) (capAt st2.data.dmem v * 8) q ∨ InRange base size q ∨
      InRange (GrowAmortized.W st1.data) (stack + 200) q) →
      q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 3392 ≤ q.toNat := fun q hq => by
    rcases hq with hq | hq | hq | hq
    · have := fresh_out hpre hB hF1.fresh hq; omega
    · have := fresh_out hpre hB hnew hq; omega
    · have := fo_reg hpre hq; omega
    · rw [inRange_iff hWNW, hW1] at hq; omega_only [hq, g0, g3, hK]
  have c2 : Chg d0 st1.data.dmem st2.data.dmem [(ptrAt st1.data.dmem v, capAt st1.data.dmem v * 8)]
      fun q => WW m [(0, 2256, 2272)] q ∨ (InRange (ptrAt st1.data.dmem v) (capAt st1.data.dmem v * 8) q ∨
        InRange (ptrAt st2.data.dmem v) (capAt st2.data.dmem v * 8) q ∨ InRange base size q ∨
        InRange (GrowAmortized.W st1.data) (stack + 200) q) := by
    refine ⟨hfr', fun q hq => ?_, fun q hq hL => hsv.2.1 q (hL _ (List.mem_singleton_self _)) hq,
      fun q hq hL => ?_, fun x hx => by rw [List.mem_singleton.mp hx]; exact hF1.nw⟩
    · rcases hq with ⟨x, hx, h1, h2⟩ | hq | hq | hq | hq
      · simp only [List.mem_singleton] at hx
        subst hx
        exact .inl (fr_d0 hpre hB (by dsimp only at h1; omega) (by dsimp only at h2; omega))
      · exact .inr (.inr (.inr ⟨_, List.mem_singleton_self _, hq⟩))
      · by_cases hin : InRange (ptrAt st1.data.dmem v) (capAt st1.data.dmem v * 8) q
        · exact .inr (.inr (.inr ⟨_, List.mem_singleton_self _, hin⟩))
        · obtain ⟨j, hj, rfl⟩ := PushSiteKit.of_inRange hq
          exact .inr (.inr (.inl (hM.2.2.2.2.2.2.1 j hj hin)))
      · exact .inr (.inl hq)
      · rw [inRange_iff hWNW, hW1] at hq
        exact .inl (win_d0' hpre hB (s := stack + 200) (by omega) (by omega_only [hq, g0, g3, hK]))
    · have hn0 : q ≠ ptrAt st1.data.dmem v := fun e => hL _ (List.mem_singleton_self _) (by
        rw [e]; exact in_self (Nat.mul_pos (Nat.pos_of_ne_zero pos1) (by decide)))
      refine hM.2.2.2.2.2.2.2.2.2.2 q (fun _ => hn0) fun e => ?_
      have := hM.2.2.2.2.2.2.1 0 (Nat.mul_pos (by omega) (by decide)) (by
        rw [BitVec.add_zero, ← e]; exact hL _ (List.mem_singleton_self _))
      rw [BitVec.add_zero, ← e] at this
      rw [this] at hq
      exact absurd hq (by decide)
  have c := chg_trans c1 c2
  have hyk := yk_or hyk1 (yk_or (yk_walk (m := m) (lim := [(0, 2256, 2272)]) (by decide)) (yk_out hout))
  have hOld : OB m i d0 st.data.dmem (ptrAt st1.data.dmem v) (capAt st1.data.dmem v * 8) := by
    have hp1 : ptrAt st1.data.dmem v = ptrAt st.data.dmem v := by
      unfold ptrAt; rw [← hv, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact kf_word hpre hf1 (kf_walk (by decide))
    rw [hp1, hc1]
    exact hVblk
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
  have hsp2' : rspOf st2.data = SP m := by
    rw [hsp2, hsp1, BitVec.add_assoc]; rfl
  have hB2 : XB m i d0 st2 := by
    refine xb_move hpre hB c.sf (fun q hq => ?_) (fun q hq o ho => ?_) hk02 (hsv.2.2.trans hdf1) hsp2' hlv02
    · rcases hq with ⟨x, hx, h1, h2⟩ | ⟨x, hx, h1, h2⟩ | hq | hq | hq | hq
      · simp only [List.mem_singleton] at hx
        subst hx
        exact .inl (r_in_Z hpre (by dsimp only at h1; omega) (by dsimp only at h2; omega))
      · simp only [List.mem_singleton] at hx
        subst hx
        exact .inl (r_in_Z hpre (by dsimp only at h1; omega) (by dsimp only at h2; omega))
      · exact .inr (.inr (hold q hq))
      · obtain ⟨j, hj, rfl⟩ := PushSiteKit.of_inRange hq
        exact .inr (.inr (hnew j hj))
      · exact .inr (.inl hq)
      · rw [inRange_iff hWNW, hW1] at hq
        exact .inl (by rw [inRange_iff g4]; omega_only [hq, g0, g2, g3, hK])
    · have h832 : (o = 832 ∨ 1072 ≤ o) ∧ o + 8 ≤ 3392 ∧ (o + 8 ≤ 2256 ∨ 2272 ≤ o) := by
        simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
      rcases hq with ⟨x, hx, h1, h2⟩ | ⟨x, hx, h1, h2⟩ | hq
      · simp only [List.mem_singleton] at hx
        subst hx
        dsimp only at h1 h2
        omega
      · simp only [List.mem_singleton] at hx
        subst hx
        dsimp only at h1 h2
        omega
      · have := hout q hq
        omega
  have hp2 : 0 < capAt st2.data.dmem v * 8 := Nat.mul_pos (by omega) (by decide)
  have hnfb : FB d0 st2.data.dmem (ptrAt st2.data.dmem v) (capAt st2.data.dmem v * 8) :=
    ⟨hp2, hM.2.1, hM.2.2.1, hM.2.2.2.1, hnew, hM.2.2.2.2.2.2.2.2.1⟩
  have hnob : OB m i d0 st2.data.dmem (ptrAt st2.data.dmem v) (capAt st2.data.dmem v * 8) := by
    refine ⟨hnfb, ?_⟩
    rw [hb2]
    intro y hy hne
    have fb := hY.xh.h.2.2 y hy hne
    refine apart_of_out hM.2.1 hp2 fb.pos fun j hj hin => ?_
    have hm1 := hk1 _ (fb.map j hj)
    by_cases hio : InRange (ptrAt st1.data.dmem v) (capAt st1.data.dmem v * 8) (y.1 + BitVec.ofNat 64 j)
    · exact nin_ap (hOld.2 y hy hne) hF1.nw fb.nw hio (inRange_add fb.nw hj)
    · exact hM.not_new hm1 hio hin
  have hel : U64s st2.data.dmem (ptrAt st2.data.dmem v) es := fun t ht => by
    refine Eq.trans (word_shift fun u hu => ?_) (els1 t ht)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hM.2.2.2.2.2.1 _ (Nat.lt_min.mpr ⟨by omega, by omega⟩)
  subst hv
  refine cont st2 hpc2 (yb_chg hpre hY hB2 hH2 c.sf hyk hY.lt)
    (kf_ds hpre c.sf (kf_or (kf_walk (o := 1216) (n := 16 * 58) (by decide))
      (kf_or (kf_walk (by decide)) (kf_out hout (by decide)))) hE)
    ((kf_word hpre c.sf (kf_or (kf_walk (o := 48) (by decide))
      (kf_or (kf_walk (by decide)) (kf_out hout (by decide))))).trans h48) hsv.1 hax
    ⟨hR2.vec, by rw [hlen2]; exact len1, by omega, ⟨hnfb, hnob.2⟩, hel⟩ (by omega)

end

end X86.Pilot.NewCall0XChGa
