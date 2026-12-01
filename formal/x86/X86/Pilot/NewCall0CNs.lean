module

public import X86.Pilot.NewCall0CTr
public import X86.Pilot.Tab5ImgProgram
public import X86.Spec.Bytes

/-!
# `New_call`: a child slot's `next_scalar` call

`ns_call`: from a walk's call to `next_scalar(&mut out, &mut transcript)` (the output at frame 592, the transcript
`T` in state `x`, the walk writing only the return address): back at the return with `CB`, the callee-saved
registers, only the callee's window, the output and the transcript written, and the output's tag (0 with the scalar's
limbs and the transcript advanced in the stream, 1 past its end). `wordN1_of_word`: a small word's low byte.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Model.Sponge X86.Pilot.ADCallees X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CModel X86.Pilot.SpongeModel X86.Pilot.NewCall0XKit

@[expose] public section

theorem wordN1_of_word {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) {v : Nat} (hv : v < 256)
    (h : word d a = BitVec.ofNat 64 v) : wordN d a 1 = BitVec.ofNat 64 v := by
  have h1 := X86.Sym.loadInt_of_get? d a 1 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i (by omega))
    rw [hb]
    rfl
  have b0 := byteOf_word hm h (i := 0) (by decide)
  have u : ∀ x : Nat, (UInt8.ofNat x).toNat = x % 256 := fun x => by simp
  unfold wordN
  rw [h1, show List.range 1 = [0] from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [List.map_cons, List.map_nil, X86.Sym.ofBytes_natCast, Option.getD_some, BitVec.ofInt_natCast,
    Nat.ofBytes, List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat, b0, u]
  omega

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [AllocModel] [XHostV] in
theorem ofNat_add_one {o : Nat} (_h : o + 1 < 2 ^ 64) : BitVec.ofNat 64 o + 1 = BitVec.ofNat 64 (o + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [show BitVec.toNat (1 : BitVec 64) = 1 from rfl]
  omega

/-- What a `next_scalar` call writes: the callee's window, the output, the transcript. -/
def NsW (m : MachineData) (q : BitVec 64) : Prop :=
  (R m).toNat ≤ q.toNat + 1000 ∧ q.toNat < (R m).toNat + 16 ∨
    (R m).toNat + 592 ≤ q.toNat ∧ q.toNat < (R m).toNat + 616 ∨
    (R m).toNat + 1232 ≤ q.toNat ∧ q.toNat < (R m).toNat + 1592

/-- **A `next_scalar` call** from a walk's leaf. -/
theorem ns_call {k ret : Nat} {env : Env}
    (hns : Spec (Labels.label X86.Code.F.Next_scalar_de082897.sym) NextScalar.PreImg NextScalar.Post)
    (hpre : Pre m) (hc : PC m) (h0 : i < eOf m ∧ SameOutside m.dmem d0 (XT m i)) {st st1 : MachineState}
    (hB : CB m i d0 st) {x : WS} (hT : TM m i x st.data.dmem)
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
      ∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat))], (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) (hrsi : reg st1.data .rsi = T m)
    (hrdi : reg st1.data .rdi = R m + BitVec.ofNat 64 592)
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Next_scalar_de082897.sym ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → CB m i d0 st2 →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      SameOutside st.data.dmem st2.data.dmem (NsW m) → Kept st.data.dmem st2.data.dmem →
      live st2.data.dmem = live st.data.dmem →
      (x.2.1 < (cIn m i).z.L → word st2.data.dmem (R m + BitVec.ofNat 64 592) = 0 ∧
        word st2.data.dmem (R m + BitVec.ofNat 64 600) = RVKc.c0 (cIn m i).z x.2.1 ∧
        word st2.data.dmem (R m + BitVec.ofNat 64 608) = RVKc.c1 (cIn m i).z x.2.1 ∧
        TM m i (absorb x.1 (RVKc.c0 (cIn m i).z x.2.1) (RVKc.c1 (cIn m i).z x.2.1) 1, x.2.1 + 1, x.2.2)
          st2.data.dmem) →
      ((cIn m i).z.L ≤ x.2.1 → word st2.data.dmem (R m + BitVec.ofNat 64 592) = 1) →
      Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hi := hB.rng
  replace hrsi : st1.data.regs.get64 .rsi = T m := hrsi
  replace hrdi : st1.data.regs.get64 .rdi = R m + BitVec.ofNat 64 592 := hrdi
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hRo : (R m + BitVec.ofNat 64 592).toNat = (R m).toNat + 592 := r_off hpre (by decide)
  have hTn : (T m).toNat = (R m).toNat + 1232 := r_off hpre (by decide)
  have hk01 : Kept d0 st1.data.dmem := hB.kp.trans hk1
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans hk01
  have hY1 : ∀ q : BitVec 64, (∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat))],
      (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2) → (R m).toNat + 8 ≤ q.toNat ∧
        q.toNat < (R m).toNat + 16 := fun q ⟨p, hp, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact ⟨h1, h2⟩
  have hfr1 : NewCall0XKit4.Fr m d0 st1.data.dmem := (hB.fr.trans hf1).mono fun q hq =>
    hq.elim id fun h => .inl (r_in_Z hpre (by have := hY1 q h; omega) (by have := hY1 q h; omega))
  have hT1 : TM m i x st1.data.dmem := hT.keep hpre hf1 fun q hq => .inl (by have := hY1 q hq; omega)
  have hpr : RC m (prA m i) 24 := (hc.chE i hi).sub (o := 112) (k := 24) (by decide) (by decide)
  have prN := hpr.N
  have prK := hpr.K (by decide)
  unfold NoWrap at prN
  unfold Apart at prK
  have hL : NextScalar.lenOf st1.data = (cIn m i).z.L := by
    unfold NextScalar.lenOf NextScalar.proofOf NextScalar.tsOf
    rw [hrsi, hT1.pr]
    exact congrArg BitVec.toNat (rc_word hpre hfr1 h0.2 h0.1 hpr (o := 16) (by decide))
  have hoff : (NextScalar.offOf st1.data).toNat = x.2.1 := by
    unfold NextScalar.offOf NextScalar.tsOf
    rw [hrsi, hT1.off, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hT1.olt
  have hel : NextScalar.elemOf st1.data = SkipScalars.elemAt (cIn m i).z.b x.2.1 := by
    unfold NextScalar.elemOf NextScalar.proofOf NextScalar.offOf NextScalar.tsOf SkipScalars.elemAt
    rw [hrsi, hT1.pr, hT1.off, rc_word hpre hfr1 h0.2 h0.1 hpr (o := 8) (by decide)]
    rfl
  have hFn : (NextScalar.F st1.data).toNat = (R m).toNat - 992 := by
    unfold NextScalar.F
    rw [hsp1, BitVec.toNat_sub, hR8, BitVec.toNat_ofNat]
    omega
  have tab : ∀ {a : BitVec 64} {n : Nat}, RC m a n → n ≤ 1008 → 0 < n →
      Apart a n (NextScalar.F st1.data) 1008 ∧ Apart a n (T m) 344 := fun h hn hn0 => by
    have := h.K hn0
    unfold Apart at this ⊢
    rw [hFn, hTn]
    omega
  have hpre1 : NextScalar.PreImg st1.data := by
    have hs : NextScalar.tsOf st1.data = T m := hrsi
    have ho : NextScalar.outOf st1.data = R m + BitVec.ofNat 64 592 := hrdi
    have hp : NextScalar.proofOf st1.data = prA m i := by unfold NextScalar.proofOf; rw [hs]; exact hT1.pr
    have pM := mapped_sub hpre.kMap hpre.kNw (b := T m) (n' := 344) (by rw [hTn]; omega) (by rw [hTn]; omega)
    have oM := mapped_sub hpre.kMap hpre.kNw (b := R m + BitVec.ofNat 64 592) (n' := 24) (by rw [hRo]; omega)
      (by rw [hRo]; omega)
    have fM := mapped_sub hpre.kMap hpre.kNw (b := NextScalar.F st1.data) (n' := 1008) (by rw [hFn]; omega)
      (by rw [hFn]; omega)
    refine { ground := by rw [hs]; exact hT1.gnd
             n4 := by unfold NextScalar.nOf; rw [hs, ← len_pending, hT1.sp]; exact hT1.pend
             sMap := by rw [hs]; exact pM.of_kept hkm1
             sNw := by rw [hs]; unfold NoWrap; omega
             oMap := by rw [ho]; exact oM.of_kept hkm1
             oNw := by rw [ho]; unfold NoWrap; omega
             pMap := by rw [hp]; exact hpr.M.of_kept hkm1
             pNw := by rw [hp]; exact hpr.N
             pS := by rw [hp, hs]; unfold Apart; omega
             pF := by rw [hp]; unfold Apart; rw [hFn]; omega
             oS := by rw [ho, hs]; unfold Apart; omega
             oF := by rw [ho]; unfold Apart; rw [hFn]; omega
             oP := by rw [ho, hp]; unfold Apart; omega
             eMap := fun h => by
               rw [hoff, hL] at h; rw [hel]; exact (hc.sE i hi _ h).M.of_kept hkm1
             eNw := fun h => by rw [hoff, hL] at h; rw [hel]; exact (hc.sE i hi _ h).N
             eS := fun h => by rw [hoff, hL] at h; rw [hel, hs]; exact (tab (hc.sE i hi _ h) (by decide) (by decide)).2
             eF := fun h => by rw [hoff, hL] at h; rw [hel]; exact (tab (hc.sE i hi _ h) (by decide) (by decide)).1
             eP := fun h => by
               rw [hoff, hL] at h; rw [hel, hp]; exact (hc.sP i hi _ h).mono (Nat.le_refl _) (by decide)
             sp := by rw [hsp1, hR8]; omega
             fMap := fM.of_kept hkm1
             fNw := by unfold NoWrap; rw [hFn]; omega
             al := by rw [hsp1, hR8]; omega
             df := hdf1.trans (hB.cf.df.trans hpre.df)
             sF := by rw [hs]; unfold Apart; rw [hFn]; omega
             rcNw := hc.rc.N
             rcLo := hc.rcLo
             rcF := (tab hc.rc (by decide) (by decide)).1
             rcS := by rw [hs]; exact (tab hc.rc (by decide) (by decide)).2
             rhoNw := hc.rho.N
             rhoF := (tab hc.rho (by decide) (by decide)).1
             rhoS := by rw [hs]; exact (tab hc.rho (by decide) (by decide)).2
             piNw := hc.pi.N
             piF := (tab hc.pi (by decide) (by decide)).1
             piS := by rw [hs]; exact (tab hc.pi (by decide) (by decide)).2
             rhoPi := hc.rhoPi
             img := img_st hc hfr1 h0.2 h0.1 }
  refine call_leaf hpc hns hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hok, hex, hgr, hfr, hsv⟩ := hQ
  have hs : NextScalar.tsOf st1.data = T m := hrsi
  have ho : NextScalar.outOf st1.data = R m + BitVec.ofNat 64 592 := hrdi
  rw [hs, ho] at hfr
  rw [hs] at hgr
  have hX : ∀ q : BitVec 64, (InRange (R m + BitVec.ofNat 64 592) 24 q ∨ InRange (T m) 328 q ∨
      InRange (T m + BitVec.ofNat 64 336) 8 q ∨ InRange (NextScalar.F st1.data) 1000 q) → NsW m q := fun q h => by
    unfold NsW
    rcases h with h | h | h | h
    · rw [inRange_iff (by omega), hRo] at h; omega
    · rw [inRange_iff (by omega), hTn] at h; omega
    · rw [inRange_iff (by rw [t_off hpre (by decide)]; omega), t_off hpre (by decide)] at h; omega
    · rw [inRange_iff (by omega), hFn] at h; omega
  have hf2 : SameOutside st.data.dmem st2.data.dmem (NsW m) :=
    (hf1.trans hfr).mono fun q h => h.elim (fun h => .inl (by have := hY1 q h; omega)) (hX q)
  have hB2 : CB m i d0 st2 := cb_call hpre hB hf2 (fun q hq => by unfold NsW at hq; omega) (hk1.trans hsv.2.1)
    (hsv.2.2.trans hdf1) (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl)
  have keepT : ∀ o, 328 ≤ o → o + 8 ≤ 336 ∨ 344 ≤ o → o + 8 ≤ 360 →
      word st2.data.dmem (T m + BitVec.ofNat 64 o) = word st1.data.dmem (T m + BitVec.ofNat 64 o) := fun o h1 h2 h3 =>
    hfr.word fun j hj hq => by
      have e := t_off hpre (o := o + j) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hq
      rcases hq with hq | hq | hq | hq
      · rw [inRange_iff (by omega), hRo, e] at hq; omega
      · rw [inRange_iff (by omega), hTn, e] at hq; omega
      · rw [inRange_iff (by rw [t_off hpre (by decide)]; omega), t_off hpre (by decide), e] at hq; omega
      · rw [inRange_iff (by omega), hFn, e] at hq; omega
  have kG := hpre.kG
  unfold Apart at kG
  have hbn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbn
  have hlv2 : live st2.data.dmem = live st.data.dmem := live_congr fun j hj => hf2 _ fun hq => by
    have e : (base + BitVec.ofNat 64 j).toNat = base.toNat + j := toNat_add_ofNat _ _ (by omega)
    unfold NsW at hq
    rw [e] at hq
    omega
  refine cont st2 hpc2 hB2 hsv.1 hf2 (hk1.trans hsv.2.1) hlv2 (fun hlt => ?_) fun hle => ?_
  · obtain ⟨h0w, h8, h16, hof, hsg⟩ := hok (by rw [hoff, hL]; exact hlt)
    have hc0 : NextScalar.c0Of st1.data = RVKc.c0 (cIn m i).z x.2.1 := by
      unfold NextScalar.c0Of
      rw [hel, ← BitVec.add_zero (SkipScalars.elemAt _ _),
        rc_word hpre hfr1 h0.2 h0.1 (hc.sE i hi _ hlt) (o := 0) (by decide), BitVec.add_zero]
      rfl
    have hc1 : NextScalar.c1Of st1.data = RVKc.c1 (cIn m i).z x.2.1 := by
      unfold NextScalar.c1Of
      rw [hel, rc_word hpre hfr1 h0.2 h0.1 (hc.sE i hi _ hlt) (o := 8) (by decide)]
      rfl
    have hL64 : (cIn m i).z.L < 2 ^ 64 := (word _ _).isLt
    rw [ho] at h0w h8 h16
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h8 h16
    rw [hs, hT1.sp, hc0, hc1] at hsg
    refine ⟨h0w, h8.trans hc0, h16.trans hc1, ⟨hsg, NextScalar.absorb_len hT1.pend _ _ _, hgr.trans hT1.gnd,
      (keepT 328 (by decide) (by decide) (by decide)).trans hT1.pr, ?_, show x.2.1 + 1 < 2 ^ 64 by omega,
      (keepT 344 (by decide) (by decide) (by decide)).trans hT1.oo, hT1.oolt, ?_⟩⟩
    · rw [← hs, hof]
      unfold NextScalar.offOf
      rw [hs, hT1.off]
      exact ofNat_add_one (by omega)
    · rw [← hT1.chk]
      refine hfr _ fun hq => ?_
      have e := t_off hpre (o := 352) (by decide)
      rcases hq with hq | hq | hq | hq
      · rw [inRange_iff (by omega), hRo, e] at hq; omega
      · rw [inRange_iff (by omega), hTn, e] at hq; omega
      · rw [inRange_iff (by rw [t_off hpre (by decide)]; omega), t_off hpre (by decide), e] at hq; omega
      · rw [inRange_iff (by omega), hFn, e] at hq; omega
  · obtain ⟨h1, -, -⟩ := hex (by rw [hoff, hL]; exact hle)
    rw [ho] at h1
    exact h1

end

end X86.Pilot.NewCall0CCuts
