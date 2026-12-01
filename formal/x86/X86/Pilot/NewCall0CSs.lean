module

public import X86.Pilot.NewCall0CGr

/-!
# `New_call`: a child slot's `skip_samples` call

`ss_call`: from a walk's call to `skip_samples(&mut transcript, c)`, `c > 0`, on the transcript `T` (state `x` but its
ground word), the walk writing the frame below 832: back at the return with `CB`, the callee-saved registers, every
byte but the walk's, the callee's window and the transcript's sponge as at the walk's start, and the transcript at
`(skip c x.1, x.2)`, its ground word zero.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Model.Keccak X86.Model.Sponge X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0CModel X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CKit
open X86.Pilot.SpongeModel (spongeOf len_pending)

@[expose] public section

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **A `skip_samples` call** from a walk's leaf. -/
theorem ss_call {k ret c : Nat} {env : Env}
    (hss : Spec (Labels.label X86.Code.F.Skip_samples_42bcc216.sym) SkipSamples.PreImg RVSkipS.Post2)
    (hpre : Pre m) (hc : PC m) (h0 : i < eOf m ∧ SameOutside m.dmem d0 (XT m i)) {st st1 : MachineState}
    (hB : CB m i d0 st) {x : WS} (hT : TG m i x st.data.dmem) {lim : List (Nat × Nat × Nat)} (hl : LimT lim = true)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m lim))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) (hrdi : reg st1.data .rdi = T m)
    (hrsi : reg st1.data .rsi = BitVec.ofNat 64 c) (hc64 : c < 2 ^ 64) (hc0 : c ≠ 0)
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Skip_samples_42bcc216.sym ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → CB m i d0 st2 →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      SameOutside st.data.dmem st2.data.dmem (fun q => InLim m lim q ∨ SkW m q) →
      SameOutside st1.data.dmem st2.data.dmem (SkW m) → Kept st.data.dmem st2.data.dmem →
      live st2.data.dmem = live st.data.dmem → TM m i (skip c x.1, x.2) st2.data.dmem →
      Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  replace hrdi : st1.data.regs.get64 .rdi = T m := hrdi
  replace hrsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 c := hrsi
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hTn : (T m).toNat = (R m).toNat + 1232 := r_off hpre (by decide)
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans (hB.kp.trans hk1)
  have hY1 : ∀ q, InLim m lim q → (R m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 832 := fun q h => limT_in hl h
  have hfr1 : NewCall0XKit4.Fr m d0 st1.data.dmem := (hB.fr.trans hf1).mono fun q hq =>
    hq.elim id fun h => .inl (r_in_Z hpre (by have := hY1 q h; omega) (by have := hY1 q h; omega))
  have hT1 : TG m i x st1.data.dmem := hT.keep hpre hf1 fun q hq => .inl (by have := hY1 q hq; omega)
  have hs : Duplex.selfOf st1.data = T m := hrdi
  have hcnt : SkipSamples.cntOf st1.data = c := by
    unfold SkipSamples.cntOf
    rw [hrsi, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hc64
  have hFn : (SkipSamples.F st1.data).toNat = (R m).toNat - 960 := by
    unfold SkipSamples.F
    rw [hsp1, BitVec.toNat_sub, hR8, BitVec.toNat_ofNat]
    omega
  have tab : ∀ {a : BitVec 64} {n : Nat}, RC m a n → n ≤ 976 → 0 < n →
      Apart a n (SkipSamples.F st1.data) 976 ∧ Apart a n (T m) 328 := fun h hn hn0 => by
    have := h.K hn0
    unfold Apart at this ⊢
    rw [hFn, hTn]
    omega
  have hpre1 : SkipSamples.PreImg st1.data := by
    have pM := mapped_sub hpre.kMap hpre.kNw (b := T m) (n' := 328) (by rw [hTn]; omega) (by rw [hTn]; omega)
    have fM := mapped_sub hpre.kMap hpre.kNw (b := SkipSamples.F st1.data) (n' := 976) (by rw [hFn]; omega)
      (by rw [hFn]; omega)
    refine { n4 := by unfold Duplex.nOf; rw [hs, ← len_pending, hT1.sp]; exact hT1.pend
             sMap := by rw [hs]; exact pM.of_kept hkm1
             sNw := by rw [hs]; unfold NoWrap; omega
             sp := by rw [hsp1, hR8]; omega
             fMap := fM.of_kept hkm1
             fNw := by unfold NoWrap; rw [hFn]; omega
             al := by rw [hsp1, hR8]; omega
             df := hdf1.trans (hB.cf.df.trans hpre.df)
             sF := by rw [hs]; unfold Apart; rw [hFn]; omega
             rcNw := hc.rc.N
             rcLo := hc.rcLo
             rcF := (tab hc.rc (by decide) (by decide)).1
             rhoNw := hc.rho.N
             rhoF := (tab hc.rho (by decide) (by decide)).1
             piNw := hc.pi.N
             piF := (tab hc.pi (by decide) (by decide)).1
             rhoPi := hc.rhoPi
             rcS := by rw [hs]; exact (tab hc.rc (by decide) (by decide)).2
             rhoS := by rw [hs]; exact (tab hc.rho (by decide) (by decide)).2
             piS := by rw [hs]; exact (tab hc.pi (by decide) (by decide)).2
             img := img_st hc hfr1 h0.2 h0.1 }
  refine call_leaf hpc hss hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨⟨hsg, hfr, hsv⟩, hz⟩ := hQ
  rw [hs, hcnt, hT1.sp] at hsg
  rw [hs] at hfr
  have hFs : ∀ q, (InRange (T m) 328 q ∨ InRange (SkipSamples.F st1.data) 968 q) → SkW m q := fun q h => by
    unfold SkW
    rcases h with h | h
    · rw [inRange_iff (by omega), hTn] at h; omega
    · rw [inRange_iff (by omega), hFn] at h; omega
  have hf12 : SameOutside st1.data.dmem st2.data.dmem (SkW m) := hfr.mono hFs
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
  have keepT : ∀ o, 328 ≤ o → o < 360 → st2.data.dmem.get? (T m + BitVec.ofNat 64 o) =
      st1.data.dmem.get? (T m + BitVec.ofNat 64 o) := fun o h1 h2 => hfr _ fun hq => by
    have e := t_off hpre (o := o) (by omega)
    rcases hq with hq | hq
    · rw [inRange_iff (by omega), hTn, e] at hq; omega
    · rw [inRange_iff (by omega), hFn, e] at hq; omega
  have keepW : ∀ o, 328 ≤ o → o + 8 ≤ 360 → word st2.data.dmem (T m + BitVec.ofNat 64 o) =
      word st1.data.dmem (T m + BitVec.ofNat 64 o) := fun o h1 h2 =>
    word_congr fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact keepT _ (by omega) (by omega)
  have hz' := hz (by rw [hcnt]; exact hc0)
  rw [hs] at hz'
  exact cont st2 hpc2 hB2 hsv.1 hf2 hf12 (hk1.trans hsv.2.1) hlv2 ⟨hsg, skip_len _ hT1.pend _, hz',
    (keepW 328 (by decide) (by decide)).trans hT1.pr, (keepW 336 (by decide) (by decide)).trans hT1.off, hT1.olt,
    (keepW 344 (by decide) (by decide)).trans hT1.oo, hT1.oolt, (keepT 352 (by decide) (by decide)).trans hT1.chk⟩

end

end X86.Pilot.NewCall0CCuts
