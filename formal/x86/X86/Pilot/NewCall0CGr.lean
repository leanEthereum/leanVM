module

public import X86.Pilot.NewCall0CSk
public import X86.Pilot.Tab5ImgProgram
public import X86.Pilot.PushLoopKit

/-!
# `New_call`: a child slot's `grind_check` call

`TG`: the transcript's state but its ground word (one after a proof of work). `gr_call`: from a walk's call to
`grind_check(&mut transcript, b)` on the transcript `T` (state `x`, ground word zero), the walk writing the frame below
832: back at the return with `CB`, the callee-saved registers, every byte but the walk's, the callee's window and the
transcript's sponge and offset as at the walk's start, and the model's step: `Ok` (RAX `-1`) with the transcript at
`gr b x` (memory unchanged at zero bits), else RAX not `-1`.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Model.Keccak X86.Model.Sponge X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0CModel X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CKit
open X86.Pilot.SpongeModel (spongeOf len_pending)
open X86.Pilot.RVGrind (nonceSt)

@[expose] public section

/-- **`grind_check`'s model**: nothing at zero bits, an error past the stream, else the nonce absorbed (the replay
unchecked). -/
theorem gr_eq (z : RVKc.Strm) (hz : z.chk = false) (b : Nat) (x : WS) :
    gr z b x = if b = 0 then some x else if z.L ≤ x.2.1 then none
      else some (nonceSt x.1 (RVKc.c0 z x.2.1) (RVKc.c1 z x.2.1), x.2.1 + 1, x.2.2) := by
  by_cases h0 : b = 0
  · simp [gr, RV2.lift, RVKc.grindCheck, opt, h0]
  · by_cases hL : z.L ≤ x.2.1 <;> simp [gr, RV2.lift, RVKc.grindCheck, opt, h0, hL, hz]

variable [AllocModel] {m : MachineData} {i : Nat}

/-- **The transcript's state `x` in `d`, but its ground word**. -/
structure TG (m : MachineData) (i : Nat) (x : WS) (d : DataMem) : Prop where
  sp : spongeOf d (T m) = x.1
  pend : x.1.pending.length ≤ 4
  pr : word d (T m + BitVec.ofNat 64 328) = prA m i
  off : word d (T m + BitVec.ofNat 64 336) = BitVec.ofNat 64 x.2.1
  olt : x.2.1 < 2 ^ 64
  oo : word d (T m + BitVec.ofNat 64 344) = BitVec.ofNat 64 x.2.2
  oolt : x.2.2 < 2 ^ 64
  chk : d.get? (T m + BitVec.ofNat 64 352) = some 0

theorem TM.tg {x : WS} {d : DataMem} (h : TM m i x d) : TG m i x d :=
  ⟨h.sp, h.pend, h.pr, h.off, h.olt, h.oo, h.oolt, h.chk⟩

theorem TG.tm {x : WS} {d : DataMem} (h : TG m i x d) (hg : word d (T m) = 0) : TM m i x d :=
  ⟨h.sp, h.pend, hg, h.pr, h.off, h.olt, h.oo, h.oolt, h.chk⟩

/-- **The transcript but its ground word through writes** missing its 360 bytes. -/
theorem TG.keep (hpre : Pre m) {x : WS} {d d' : DataMem} (h : TG m i x d) {Y : BitVec 64 → Prop}
    (hf : SameOutside d d' Y) (hY : ∀ q, Y q → q.toNat < (R m).toNat + 1232 ∨ (R m).toNat + 1592 ≤ q.toNat) :
    TG m i x d' := by
  have g : ∀ o, o < 360 → d'.get? (T m + BitVec.ofNat 64 o) = d.get? (T m + BitVec.ofNat 64 o) := fun o ho =>
    hf _ fun hq => by have := hY _ hq; rw [t_off hpre (by omega)] at this; omega
  have w : ∀ o, o + 8 ≤ 360 → word d' (T m + BitVec.ofNat 64 o) = word d (T m + BitVec.ofNat 64 o) := fun o ho =>
    word_congr fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact g _ (by omega)
  have hn : (word d (T m + BitVec.ofNat 64 320)).toNat ≤ 4 := by rw [← len_pending, h.sp]; exact h.pend
  have hs : spongeOf d' (T m) = spongeOf d (T m) := SpongeModel.spongeOf_congr hn fun j hj => g j (by omega)
  exact ⟨hs.trans h.sp, h.pend, (w 328 (by decide)).trans h.pr, (w 336 (by decide)).trans h.off, h.olt,
    (w 344 (by decide)).trans h.oo, h.oolt, (g 352 (by decide)).trans h.chk⟩

variable [XHostV] {d0 : DataMem}

/-- **A `grind_check` call** from a walk's leaf. -/
theorem gr_call {k ret b : Nat} {env : Env}
    (hgr : Spec (Labels.label X86.Code.F.Grind_check_b736ba0a.sym) GrindCheck.PreImg RVGrind.Post2)
    (hpre : Pre m) (hc : PC m) (h0 : i < eOf m ∧ SameOutside m.dmem d0 (XT m i)) {st st1 : MachineState}
    (hB : CB m i d0 st) {x : WS} (hT : TM m i x st.data.dmem) {lim : List (Nat × Nat × Nat)} (hl : LimT lim = true)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m lim))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) (hrdi : reg st1.data .rdi = T m)
    (hrsi : reg st1.data .rsi = BitVec.ofNat 64 b) (hb : b < 256)
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Grind_check_b736ba0a.sym ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → CB m i d0 st2 →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      SameOutside st.data.dmem st2.data.dmem (fun q => InLim m lim q ∨ SkW m q) →
      SameOutside st1.data.dmem st2.data.dmem (SkW m) → Kept st.data.dmem st2.data.dmem →
      live st2.data.dmem = live st.data.dmem →
      (∀ y, gr (cIn m i).z b x = some y → st2.data.regs.get64 .rax = BitVec.ofNat 64 18446744073709551615 ∧
        TG m i y st2.data.dmem ∧ (b = 0 → st2.data.dmem = st1.data.dmem)) →
      (gr (cIn m i).z b x = none → st2.data.regs.get64 .rax ≠ BitVec.ofNat 64 18446744073709551615) →
      Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hi := hB.rng
  replace hrdi : st1.data.regs.get64 .rdi = T m := hrdi
  replace hrsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 b := hrsi
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hTn : (T m).toNat = (R m).toNat + 1232 := r_off hpre (by decide)
  have hk01 : Kept d0 st1.data.dmem := hB.kp.trans hk1
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans hk01
  have hY1 : ∀ q, InLim m lim q → (R m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 832 := fun q h => limT_in hl h
  have hfr1 : NewCall0XKit4.Fr m d0 st1.data.dmem := (hB.fr.trans hf1).mono fun q hq =>
    hq.elim id fun h => .inl (r_in_Z hpre (by have := hY1 q h; omega) (by have := hY1 q h; omega))
  have hT1 : TM m i x st1.data.dmem := hT.keep hpre hf1 fun q hq => .inl (by have := hY1 q hq; omega)
  have hpr : RC m (prA m i) 24 := (hc.chE i hi).sub (o := 112) (k := 24) (by decide) (by decide)
  have prN := hpr.N
  have prK := hpr.K (by decide)
  unfold NoWrap at prN
  unfold Apart at prK
  have hs : Duplex.selfOf st1.data = T m := hrdi
  have hp : GrindCheck.proofOf st1.data = prA m i := by unfold GrindCheck.proofOf; rw [hs]; exact hT1.pr
  have hL : GrindCheck.lenOf st1.data = (cIn m i).z.L := by
    unfold GrindCheck.lenOf
    rw [hp]
    exact congrArg BitVec.toNat (rc_word hpre hfr1 h0.2 h0.1 hpr (o := 16) (by decide))
  have hoff : (GrindCheck.offOf st1.data).toNat = x.2.1 := by
    unfold GrindCheck.offOf
    rw [hs, hT1.off, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hT1.olt
  have hel : GrindCheck.elemOf st1.data = SkipScalars.elemAt (cIn m i).z.b x.2.1 := by
    unfold GrindCheck.elemOf GrindCheck.offOf SkipScalars.elemAt
    rw [hp, hs, hT1.off, rc_word hpre hfr1 h0.2 h0.1 hpr (o := 8) (by decide)]
    rfl
  have hbits : GrindCheck.bitsOf st1.data = b := by
    unfold GrindCheck.bitsOf
    rw [hrsi, BitVec.toNat_ofNat]
    show b % 2 ^ 64 % 2 ^ 32 = b
    omega
  have hchk : GrindCheck.checkedOf st1.data = false := by
    unfold GrindCheck.checkedOf
    rw [hs, hT1.chk]
    rfl
  have hFn : (GrindCheck.F st1.data).toNat = (R m).toNat - 992 := by
    unfold GrindCheck.F
    rw [hsp1, BitVec.toNat_sub, hR8, BitVec.toNat_ofNat]
    omega
  have tab : ∀ {a : BitVec 64} {n : Nat}, RC m a n → n ≤ 1008 → 0 < n →
      Apart a n (GrindCheck.F st1.data) 1008 ∧ Apart a n (T m) 360 := fun h hn hn0 => by
    have := h.K hn0
    unfold Apart at this ⊢
    rw [hFn, hTn]
    omega
  have hpre1 : GrindCheck.PreImg st1.data := by
    have pM := mapped_sub hpre.kMap hpre.kNw (b := T m) (n' := 360) (by rw [hTn]; omega) (by rw [hTn]; omega)
    have fM := mapped_sub hpre.kMap hpre.kNw (b := GrindCheck.F st1.data) (n' := 1008) (by rw [hFn]; omega)
      (by rw [hFn]; omega)
    refine { ground := by rw [hs]; exact hT1.gnd
             n4 := by unfold Duplex.nOf; rw [hs, ← len_pending, hT1.sp]; exact hT1.pend
             bits := by rw [hbits]; exact hb
             sMap := by rw [hs]; exact pM.of_kept hkm1
             sNw := by rw [hs]; unfold NoWrap; omega
             pMap := by rw [hp]; exact hpr.M.of_kept hkm1
             pNw := by rw [hp]; exact hpr.N
             pS := by rw [hp, hs]; unfold Apart; omega
             pF := by rw [hp]; unfold Apart; rw [hFn]; omega
             eMap := fun h => by
               rw [hoff, hL] at h; rw [hel]; exact (hc.sE i hi _ h).M.of_kept hkm1
             eNw := fun h => by rw [hoff, hL] at h; rw [hel]; exact (hc.sE i hi _ h).N
             eS := fun h => by
               rw [hoff, hL] at h
               rw [hel, hs]
               have := (hc.sE i hi _ h).K (by decide)
               unfold Apart at this ⊢
               rw [hTn]
               omega
             eF := fun h => by
               rw [hoff, hL] at h; rw [hel]; exact (tab (hc.sE i hi _ h) (by decide) (by decide)).1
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
  refine call_leaf hpc hgr hpre1 fun st2 hpc2 hsp2 hQ => ?_
  have hQ' := hQ
  obtain ⟨⟨hax, -, hfr, hsv⟩, hz, hpk⟩ := hQ
  rw [hs] at hfr
  have hFs : ∀ q, (InRange (T m) 360 q ∨ InRange (GrindCheck.F st1.data) 1000 q) →
      ¬(∃ j, (328 ≤ j ∧ j < 336 ∨ 344 ≤ j ∧ j < 360) ∧ q = T m + BitVec.ofNat 64 j) → SkW m q := fun q h hn => by
    unfold SkW
    rcases h with h | h
    · obtain ⟨j, hj, rfl⟩ := PushLoopKit.in_split h
      rw [t_off hpre (by omega)]
      by_cases hj1 : 328 ≤ j ∧ j < 336 ∨ 344 ≤ j ∧ j < 360
      · exact absurd ⟨j, hj1, rfl⟩ hn
      · omega
    · rw [inRange_iff (by omega), hFn] at h
      omega
  have hf12 : SameOutside st1.data.dmem st2.data.dmem (SkW m) := fun q hq => by
    by_cases hk : ∃ j, (328 ≤ j ∧ j < 336 ∨ 344 ≤ j ∧ j < 360) ∧ q = T m + BitVec.ofNat 64 j
    · obtain ⟨j, hj, rfl⟩ := hk
      have h := hpk j hj
      rw [hs] at h
      exact h
    · exact hfr q fun h => hq (hFs q h hk)
  have hf2 : SameOutside st.data.dmem st2.data.dmem (fun q => InLim m lim q ∨ SkW m q) :=
    (hf1.trans hf12).mono fun q h => h.elim .inl .inr
  have hB2 : CB m i d0 st2 := cb_call hpre hB hf2 (fun q hq => by
      rcases hq with hq | hq
      · have := hY1 q hq
        omega
      · unfold SkW at hq; omega) (hk1.trans hsv.2.1)
    (hsv.2.2.trans hdf1) (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl)
  have kG := hpre.kG
  unfold Apart at kG
  have hbn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbn
  have hlv2 : live st2.data.dmem = live st.data.dmem := live_congr fun j hj => hf2 _ fun hq => by
    have e : (base + BitVec.ofNat 64 j).toNat = base.toNat + j := toNat_add_ofNat _ _ (by omega)
    rcases hq with hq | hq
    · have := hY1 _ hq
      rw [e] at this
      omega
    · unfold SkW at hq
      rw [e] at hq
      omega
  have hL64 : (cIn m i).z.L < 2 ^ 64 := (word _ _).isLt
  have hres : st2.data.regs.get64 .rax = GrindCheck.res st1.data := hax
  refine cont st2 hpc2 hB2 hsv.1 hf2 hf12 (hk1.trans hsv.2.1) hlv2 (fun y hy => ?_) fun hn => ?_
  · rw [gr_eq _ rfl] at hy
    by_cases hb0 : b = 0
    · simp only [hb0, ↓reduceIte, Option.some.injEq] at hy
      subst hy
      have hd := hz (by rw [hbits]; exact hb0)
      refine ⟨by rw [hres]; unfold GrindCheck.res; rw [hbits]; simp [hb0], by rw [hd]; exact hT1.tg, fun _ => hd⟩
    · simp only [hb0, ↓reduceIte] at hy
      by_cases hLo : (cIn m i).z.L ≤ x.2.1
      · simp only [hLo, ↓reduceIte] at hy
        cases hy
      · simp only [hLo, ↓reduceIte, Option.some.injEq] at hy
        subst hy
        have hlt : x.2.1 < (cIn m i).z.L := by omega
        have e0 := rc_word hpre hfr1 h0.2 h0.1 (hc.sE i hi _ hlt) (o := 0) (by decide)
        rw [BitVec.add_zero] at e0
        have hn0 : GrindCheck.n0Of st1.data = RVKc.c0 (cIn m i).z x.2.1 := by
          unfold GrindCheck.n0Of; rw [hel]; exact e0
        have hn1 : GrindCheck.n1Of st1.data = RVKc.c1 (cIn m i).z x.2.1 := by
          unfold GrindCheck.n1Of; rw [hel]; exact rc_word hpre hfr1 h0.2 h0.1 (hc.sE i hi _ hlt) (o := 8) (by decide)
        obtain ⟨hsg, -, hof⟩ := RVGrind.grind_spec hpre1.toOld hQ' (by rw [hbits]; exact hb0)
          (by rw [hoff, hL]; exact hlt)
        rw [hs, hT1.sp, hn0, hn1] at hsg
        rw [hs] at hof
        have hpk' : ∀ o, o + 8 ≤ 336 ∧ 328 ≤ o ∨ 344 ≤ o ∧ o + 8 ≤ 360 →
            word st2.data.dmem (T m + BitVec.ofNat 64 o) = word st1.data.dmem (T m + BitVec.ofNat 64 o) :=
          fun o ho => word_congr fun j hj => by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            have h := hpk (o + j) (by omega)
            rw [hs] at h
            exact h
        refine ⟨?_, ⟨hsg, by simp [nonceSt], (hpk' 328 (by decide)).trans hT1.pr, ?_, show x.2.1 + 1 < 2 ^ 64 by omega,
          (hpk' 344 (by decide)).trans hT1.oo, hT1.oolt, ?_⟩, fun h => absurd h hb0⟩
        · rw [hres]
          unfold GrindCheck.res
          rw [hbits, hL, hoff, hchk]
          simp [hb0, hLo]
        · rw [hof]
          unfold GrindCheck.offOf
          rw [hs, hT1.off]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          rw [show BitVec.toNat (1 : BitVec 64) = 1 from rfl]
          omega
        · rw [← hT1.chk]
          have h := hpk 352 (by decide)
          rw [hs] at h
          exact h
  · rw [gr_eq _ rfl] at hn
    by_cases hb0 : b = 0
    · simp only [hb0, ↓reduceIte] at hn
      cases hn
    · simp only [hb0, ↓reduceIte] at hn
      by_cases hLo : (cIn m i).z.L ≤ x.2.1
      · rw [hres]
        unfold GrindCheck.res
        rw [hbits, hL, hoff]
        simp [hb0, hLo]
      · simp only [hLo, ↓reduceIte] at hn
        cases hn

end

end X86.Pilot.NewCall0CCuts
