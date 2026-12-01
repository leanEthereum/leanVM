module

public import X86.Pilot.NewCall0CNs
public import X86.Pilot.Tab6ImgProgram

/-!
# `New_call`: a child slot's `skip_scalars` call

`sk_call`: from a walk's call to `skip_scalars(&mut transcript, c)` on the transcript `T` (state `x`), the walk
writing the frame below the transcript away from `CB`'s words: back at the return with `CB`, the callee-saved
registers, the frame but the callee's window and the transcript's sponge and offset as at the walk's start, and the
model's step: `Ok` (RAX `-1`) with the transcript at `skS c x` when it holds `c` more scalars, else RAX 2.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Model.Sponge X86.Pilot.NewCall0Model X86.Pilot.NewCall0CModel
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CKit
open X86.Pilot.SpongeModel (spongeOf len_pending)

@[expose] public section

/-- **`skip_scalars`' model**: `c` scalars absorbed when the stream holds them. -/
theorem skS_eq (z : RVKc.Strm) (c : Nat) (x : WS) :
    skS z c x = if c ≤ z.L - x.2.1 then some (SkipScalars.absN z.d z.b x.1 x.2.1 c, x.2.1 + c, x.2.2) else none := by
  by_cases h : c ≤ z.L - x.2.1 <;> simp [skS, RV2.lift, RVKc.skipScalars, opt, h]

/-- What a `skip_scalars` call writes: the callee's window, the transcript. -/
def SkW (m : MachineData) (q : BitVec 64) : Prop :=
  (R m).toNat ≤ q.toNat + 1056 ∧ q.toNat < (R m).toNat + 16 ∨
    (R m).toNat + 1232 ≤ q.toNat ∧ q.toNat < (R m).toNat + 1560 ∨
    (R m).toNat + 1568 ≤ q.toNat ∧ q.toNat < (R m).toNat + 1576

/-- A walk's frame writes below 832, the first of `CB`'s words. -/
def LimT (lim : List (Nat × Nat × Nat)) : Bool := lim.all fun q => decide (q.2.2 ≤ 832)

/-- A walk's frame writes as a predicate. -/
def InLim (m : MachineData) (lim : List (Nat × Nat × Nat)) (q : BitVec 64) : Prop :=
  ∃ p ∈ lim, (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [AllocModel] [XHostV] in
theorem limT_in {lim : List (Nat × Nat × Nat)} (hl : LimT lim = true) {q : BitVec 64} (h : InLim m lim q) :
    (R m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 832 := by
  obtain ⟨p, hp, h1, h2⟩ := h
  have := List.all_eq_true.mp hl p hp
  simp only [decide_eq_true_eq] at this
  omega

/-- **A `skip_scalars` call** from a walk's leaf. -/
theorem sk_call {k ret c : Nat} {env : Env}
    (hsk : Spec (Labels.label X86.Code.F.Skip_scalars_b37c0158.sym) SkipScalars.PreImg SkipScalars.Post)
    (hpre : Pre m) (hc : PC m) (h0 : i < eOf m ∧ SameOutside m.dmem d0 (XT m i)) {st st1 : MachineState}
    (hB : CB m i d0 st) {x : WS} (hT : TM m i x st.data.dmem) {lim : List (Nat × Nat × Nat)} (hl : LimT lim = true)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m lim))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) (hrdi : reg st1.data .rdi = T m)
    (hrsi : reg st1.data .rsi = BitVec.ofNat 64 c) (hc64 : c < 2 ^ 64)
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Skip_scalars_b37c0158.sym ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → CB m i d0 st2 →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      SameOutside st.data.dmem st2.data.dmem (fun q => InLim m lim q ∨ SkW m q) →
      SameOutside st1.data.dmem st2.data.dmem (SkW m) → Kept st.data.dmem st2.data.dmem →
      live st2.data.dmem = live st.data.dmem →
      (∀ y, skS (cIn m i).z c x = some y →
        st2.data.regs.get64 .rax = BitVec.ofNat 64 18446744073709551615 ∧ TM m i y st2.data.dmem) →
      (skS (cIn m i).z c x = none → st2.data.regs.get64 .rax = BitVec.ofNat 64 2) →
      Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hi := hB.rng
  replace hrdi : st1.data.regs.get64 .rdi = T m := hrdi
  replace hrsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 c := hrsi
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
  have hs : SkipScalars.selfOf st1.data = T m := hrdi
  have hp : SkipScalars.prOf st1.data = prA m i := by unfold SkipScalars.prOf; rw [hs]; exact hT1.pr
  have hL : SkipScalars.lenN st1.data = (cIn m i).z.L := by
    unfold SkipScalars.lenN
    rw [hp]
    exact congrArg BitVec.toNat (rc_word hpre hfr1 h0.2 h0.1 hpr (o := 16) (by decide))
  have hb : SkipScalars.baseOf st1.data = (cIn m i).z.b := by
    unfold SkipScalars.baseOf
    rw [hp]
    exact rc_word hpre hfr1 h0.2 h0.1 hpr (o := 8) (by decide)
  have hoff : SkipScalars.offN st1.data = x.2.1 := by
    unfold SkipScalars.offN
    rw [hs, hT1.off, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hT1.olt
  have hcnt : SkipScalars.cntOf st1.data = c := by
    unfold SkipScalars.cntOf
    rw [hrsi, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hc64
  have hGn : (SkipScalars.G st1.data).toNat = (R m).toNat - 1056 := by
    unfold SkipScalars.G
    rw [hsp1, BitVec.toNat_sub, hR8, BitVec.toNat_ofNat]
    omega
  have tab : ∀ {a : BitVec 64} {n : Nat}, RC m a n → n ≤ 1072 → 0 < n →
      Apart a n (SkipScalars.G st1.data) 1072 ∧ Apart a n (T m) 344 := fun h hn hn0 => by
    have := h.K hn0
    unfold Apart at this ⊢
    rw [hGn, hTn]
    omega
  have hpre1 : SkipScalars.PreImg st1.data := by
    have pM := mapped_sub hpre.kMap hpre.kNw (b := T m) (n' := 344) (by rw [hTn]; omega) (by rw [hTn]; omega)
    have gM := mapped_sub hpre.kMap hpre.kNw (b := SkipScalars.G st1.data) (n' := 1072) (by rw [hGn]; omega)
      (by rw [hGn]; omega)
    refine { ground := by rw [hs]; exact hT1.gnd
             n4 := by rw [hs, ← len_pending, hT1.sp]; exact hT1.pend
             sMap := by rw [hs]; exact pM.of_kept hkm1
             sNw := by rw [hs]; unfold NoWrap; omega
             pMap := by rw [hp]; exact hpr.M.of_kept hkm1
             pNw := by rw [hp]; exact hpr.N
             pS := by rw [hp, hs]; unfold Apart; omega
             pG := by rw [hp]; unfold Apart; rw [hGn]; omega
             eMap := fun j _ h => by
               rw [hL] at h; rw [hb]; exact (hc.sE i hi _ h).M.of_kept hkm1
             eNw := fun j _ h => by rw [hL] at h; rw [hb]; exact (hc.sE i hi _ h).N
             eS := fun j _ h => by
               rw [hL] at h; rw [hb, hs]; exact (tab (hc.sE i hi _ h) (by decide) (by decide)).2
             eG := fun j _ h => by rw [hL] at h; rw [hb]; exact (tab (hc.sE i hi _ h) (by decide) (by decide)).1
             eP := fun j _ h => by
               rw [hL] at h; rw [hb, hp]; exact (hc.sP i hi _ h).mono (Nat.le_refl _) (by decide)
             sp := by rw [hsp1, hR8]; omega
             gMap := gM.of_kept hkm1
             gNw := by unfold NoWrap; rw [hGn]; omega
             al := by rw [hsp1, hR8]; omega
             df := hdf1.trans (hB.cf.df.trans hpre.df)
             sG := by rw [hs]; unfold Apart; rw [hGn]; omega
             rcNw := hc.rc.N
             rcLo := hc.rcLo
             rcG := (tab hc.rc (by decide) (by decide)).1
             rcS := by rw [hs]; exact (tab hc.rc (by decide) (by decide)).2
             rhoNw := hc.rho.N
             rhoG := (tab hc.rho (by decide) (by decide)).1
             rhoS := by rw [hs]; exact (tab hc.rho (by decide) (by decide)).2
             piNw := hc.pi.N
             piG := (tab hc.pi (by decide) (by decide)).1
             piS := by rw [hs]; exact (tab hc.pi (by decide) (by decide)).2
             rhoPi := hc.rhoPi
             img := img_st hc hfr1 h0.2 h0.1 }
  refine call_leaf hpc hsk hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hok, hex, hgr, hfr, hsv⟩ := hQ
  have hFs : ∀ q, SkipScalars.Fr st1.data q → SkW m q := fun q h => by
    unfold SkipScalars.Fr at h
    rw [hs] at h
    unfold SkW
    rcases h with h | h | h
    · rw [inRange_iff (by omega), hTn] at h; omega
    · rw [inRange_iff (by rw [t_off hpre (by decide)]; omega), t_off hpre (by decide)] at h; omega
    · rw [inRange_iff (by omega), hGn] at h; omega
  have hf2 : SameOutside st.data.dmem st2.data.dmem (fun q => InLim m lim q ∨ SkW m q) :=
    (hf1.trans hfr).mono fun q h => h.elim .inl fun h => .inr (hFs q h)
  have hB2 : CB m i d0 st2 := cb_call hpre hB hf2 (fun q hq => by
      rcases hq with hq | hq
      · have := hY1 q hq
        omega
      · unfold SkW at hq; omega) (hk1.trans hsv.2.1)
    (hsv.2.2.trans hdf1) (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl)
  have keepT : ∀ o, 328 ≤ o → o + 8 ≤ 336 ∨ 344 ≤ o → o + 8 ≤ 360 →
      word st2.data.dmem (T m + BitVec.ofNat 64 o) = word st1.data.dmem (T m + BitVec.ofNat 64 o) := fun o h1 h2 h3 =>
    hfr.word fun j hj hq => by
      have e := t_off hpre (o := o + j) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hq
      have := hFs _ hq
      unfold SkW at this
      omega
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
  refine cont st2 hpc2 hB2 hsv.1 hf2 (hfr.mono hFs) (hk1.trans hsv.2.1) hlv2 (fun y hy => ?_) fun hn => ?_
  · rw [skS_eq] at hy
    split at hy
    · rename_i hle
      cases hy
      obtain ⟨hax, hof, hsg⟩ := hok (by rw [hcnt, hL, hoff]; exact hle)
      have hel : ∀ j < c, word st1.data.dmem (SkipScalars.elemAt (cIn m i).z.b (x.2.1 + j)) =
            word m.dmem (SkipScalars.elemAt (cIn m i).z.b (x.2.1 + j)) ∧
          word st1.data.dmem (SkipScalars.elemAt (cIn m i).z.b (x.2.1 + j) + BitVec.ofNat 64 8) =
            word m.dmem (SkipScalars.elemAt (cIn m i).z.b (x.2.1 + j) + BitVec.ofNat 64 8) := fun j hj => by
        have hj' : x.2.1 + j < (cIn m i).z.L := by omega
        have e0 := rc_word hpre hfr1 h0.2 h0.1 (hc.sE i hi _ hj') (o := 0) (by decide)
        rw [BitVec.add_zero] at e0
        exact ⟨e0, rc_word hpre hfr1 h0.2 h0.1 (hc.sE i hi _ hj') (o := 8) (by decide)⟩
      have hcong : SkipScalars.spN st1.data c =
          SkipScalars.absN (cIn m i).z.d (cIn m i).z.b x.1 x.2.1 c := by
        unfold SkipScalars.spN
        rw [hb, hoff, hs, hT1.sp]
        exact ReplaySc.absN_congr c hel
      rw [hs, hcnt] at hsg
      rw [hs, hcnt, hoff] at hof
      rw [hs] at hgr
      have hL64 : (cIn m i).z.L < 2 ^ 64 := (word _ _).isLt
      have holt := hT1.olt
      refine ⟨hax, ⟨hsg.trans hcong, SkipScalars.absN_len hT1.pend _, hgr, (keepT 328 (by decide) (by decide)
        (by decide)).trans hT1.pr, hof, show x.2.1 + c < 2 ^ 64 by omega,
        (keepT 344 (by decide) (by decide) (by decide)).trans hT1.oo, hT1.oolt, ?_⟩⟩
      rw [← hT1.chk]
      refine hfr _ fun hq => ?_
      have e := t_off hpre (o := 352) (by decide)
      have := hFs _ hq
      unfold SkW at this
      omega
    · exact absurd hy (by simp)
  · rw [skS_eq] at hn
    split at hn
    · exact absurd hn (by simp)
    · rename_i hgt
      exact (hex (by rw [hcnt, hL, hoff]; omega)).1

end

end X86.Pilot.NewCall0CCuts
