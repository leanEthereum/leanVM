module

public import X86.Pilot.NewCall0CRs

/-!
# `New_call`: a `replay_sumcheck` call with no challenges' vector

`rs_call0`: from a walk's call to `replay_sumcheck(&mut transcript, c, n, _, None)` on the transcript `T` (state `x`),
the walk writing the frame below 832: back at the return with `CB`, the callee-saved registers, the memory but the
stack below 16, the transcript's sponge and offset and the registry, the registry's blocks kept; `rs`'s result: `Ok`
(RAX `-1`) with the transcript at its state, else RAX not `-1`.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Model.Sponge X86.Pilot.NewCall0Model X86.Pilot.NewCall0CModel
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CKit
open X86.Pilot.SpongeModel (spongeOf len_pending)

@[expose] public section

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **A `replay_sumcheck` call** with no challenges' vector (RCX zero), from a walk's leaf. -/
theorem rs_call0 {k ret c n : Nat} {env : Env}
    (hrs : Spec (Labels.label X86.Code.F.Transcript_replay_sumcheck_d20929a6.sym) ReplaySc.PreImg fun m m' =>
      ReplaySc.Post m m' ∧ (ReplaySc.vOf m = 0 → ∀ q, live m'.dmem q = live m.dmem q))
    (hpre : Pre m) (hc : PC m) (h0 : i < eOf m ∧ SameOutside m.dmem d0 (XT m i)) {st st1 : MachineState}
    (hB : CB m i d0 st) {lim : List (Nat × Nat × Nat)} (hl : LimT lim = true)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m lim))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    {x : WS} (hT1 : TM m i x st1.data.dmem)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) (hrdi : reg st1.data .rdi = T m)
    (hrsi : reg st1.data .rsi = BitVec.ofNat 64 c) (hc1 : 1 ≤ c) (hc64 : c < 2 ^ 64)
    (hrdx : reg st1.data .rdx = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) (hrcx : reg st1.data .rcx = 0)
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Transcript_replay_sumcheck_d20929a6.sym ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → CB m i d0 st2 →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      SameOutside st1.data.dmem st2.data.dmem (fun q => ((Z m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 16) ∨
        ((R m).toNat + 1232 ≤ q.toNat ∧ q.toNat < (R m).toNat + 1560) ∨
        ((R m).toNat + 1568 ≤ q.toNat ∧ q.toNat < (R m).toNat + 1576) ∨ InRange base size q) →
      Kept st1.data.dmem st2.data.dmem → live st2.data.dmem = live st1.data.dmem →
      (∀ y, rs (cIn m i).z c n x = some y →
        st2.data.regs.get64 .rax = BitVec.ofNat 64 18446744073709551615 ∧ TM m i y st2.data.dmem) →
      (rs (cIn m i).z c n x = none → st2.data.regs.get64 .rax ≠ BitVec.ofNat 64 18446744073709551615) →
      Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hi := hB.rng
  replace hrdi : st1.data.regs.get64 .rdi = T m := hrdi
  replace hrsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 c := hrsi
  replace hrdx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 n := hrdx
  replace hrcx : ReplaySc.vOf st1.data = 0 := hrcx
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hTn : (T m).toNat = (R m).toNat + 1232 := r_off hpre (by decide)
  have hk01 : Kept d0 st1.data.dmem := hB.kp.trans hk1
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans hk01
  have hY1 : ∀ q, InLim m lim q → (R m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 832 := fun q h => limT_in hl h
  have hfr1 : NewCall0XKit4.Fr m d0 st1.data.dmem := (hB.fr.trans hf1).mono fun q hq =>
    hq.elim id fun h => .inl (r_in_Z hpre (by have := hY1 q h; omega) (by have := hY1 q h; omega))
  have hmR1 : Mapped st1.data.dmem (R m) 3392 := (mapR hpre (hB.cf.kept.trans hk1)).1
  have hpr : RC m (prA m i) 24 := (hc.chE i hi).sub (o := 112) (k := 24) (by decide) (by decide)
  have prN := hpr.N
  have prK := hpr.K (by decide)
  unfold NoWrap at prN
  unfold Apart at prK
  have hs : ReplaySc.selfOf st1.data = T m := hrdi
  have hv : ¬ReplaySc.vOf st1.data ≠ 0 := fun h => h hrcx
  have hp : ReplaySc.prOf st1.data = prA m i := by unfold ReplaySc.prOf; rw [hs]; exact hT1.pr
  have hL : ReplaySc.lenN st1.data = (cIn m i).z.L := by
    unfold ReplaySc.lenN
    rw [hp]
    exact congrArg BitVec.toNat (rc_word hpre hfr1 h0.2 h0.1 hpr (o := 16) (by decide))
  have hb : ReplaySc.baseOf st1.data = (cIn m i).z.b := by
    unfold ReplaySc.baseOf
    rw [hp]
    exact rc_word hpre hfr1 h0.2 h0.1 hpr (o := 8) (by decide)
  have hoff : ReplaySc.offN st1.data = x.2.1 := by
    unfold ReplaySc.offN
    rw [hs, hT1.off, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hT1.olt
  have hcnt : ReplaySc.cntOf st1.data = c := by
    unfold ReplaySc.cntOf
    rw [show reg st1.data .rsi = _ from hrsi, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hc64
  have hrnd : ReplaySc.rndOf st1.data = n := by
    unfold ReplaySc.rndOf
    rw [show reg st1.data .rdx = _ from hrdx, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hn
  have hWn : (ReplaySc.W st1.data).toNat = (R m).toNat + 8 - (stack + 1128) := by
    unfold ReplaySc.W MallocKit.W
    rw [hsp1, BitVec.toNat_sub, hR8, BitVec.toNat_ofNat]
    omega
  have tab : ∀ {a : BitVec 64} {N : Nat}, RC m a N → N ≤ 2 ^ 20 → 0 < N →
      Apart a N (ReplaySc.W st1.data) (stack + 1136) ∧ Apart a N (T m) 344 := fun h hN hN0 => by
    have := h.K hN0
    unfold Apart at this ⊢
    rw [hWn, hTn]
    omega
  have kG := hpre.kG
  unfold Apart at kG
  have hbn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbn
  have hpre1 : ReplaySc.PreImg st1.data := by
    have pM := mapped_sub hpre.kMap hpre.kNw (b := T m) (n' := 344) (by rw [hTn]; omega) (by rw [hTn]; omega)
    have wM := mapped_sub hpre.kMap hpre.kNw (b := ReplaySc.W st1.data) (n' := stack + 1128 + 8) (by rw [hWn]; omega)
      (by rw [hWn]; omega)
    have hWn' : (MallocKit.W 1128 st1.data).toNat = (R m).toNat + 8 - (stack + 1128) := hWn
    refine { stk := ⟨by rw [hsp1, hR8]; omega, wM.of_kept hkm1, by unfold NoWrap; rw [hWn']; omega,
               by unfold Apart; rw [hWn']; omega, hdf1.trans (hB.cf.df.trans hpre.df)⟩
             al := by rw [hsp1, hR8]; omega
             c1 := by rw [hcnt]; exact hc1
             ground := by rw [hs]; exact hT1.gnd
             n4 := by rw [hs, ← len_pending, hT1.sp]; exact hT1.pend
             sM := by rw [hs]; exact pM.of_kept hkm1
             sN := by rw [hs]; unfold NoWrap; omega
             sW := by rw [hs]; unfold Apart; rw [hWn, hTn]; omega
             sG := by rw [hs]; unfold Apart; rw [hTn]; omega
             pM := by rw [hp]; exact hpr.M.of_kept hkm1
             pN := by rw [hp]; exact hpr.N
             pS := by rw [hp, hs]; unfold Apart; omega
             pW := by rw [hp]; unfold Apart; rw [hWn]; omega
             pG := by rw [hp]; exact hpr.G (by decide)
             eM := fun j h => by rw [hL] at h; rw [hb]; exact (hc.sE i hi _ h).M.of_kept hkm1
             eN := fun j h => by rw [hL] at h; rw [hb]; exact (hc.sE i hi _ h).N
             eS := fun j h => by rw [hL] at h; rw [hb, hs]; exact (tab (hc.sE i hi _ h) (by decide) (by decide)).2
             eW := fun j h => by rw [hL] at h; rw [hb]; exact (tab (hc.sE i hi _ h) (by decide) (by decide)).1
             eP := fun j h => by
               rw [hL] at h; rw [hb, hp]; exact (hc.sP i hi _ h).mono (Nat.le_refl _) (by decide)
             eG := fun j h => by rw [hL] at h; rw [hb]; exact (hc.sE i hi _ h).G (by decide)
             rcNw := hc.rc.N
             rcLo := hc.rcLo
             rcW := (tab hc.rc (by decide) (by decide)).1
             rcS := by rw [hs]; exact (tab hc.rc (by decide) (by decide)).2
             rcG := hc.rc.G (by decide)
             rhoNw := hc.rho.N
             rhoW := (tab hc.rho (by decide) (by decide)).1
             rhoS := by rw [hs]; exact (tab hc.rho (by decide) (by decide)).2
             rhoG := hc.rho.G (by decide)
             piNw := hc.pi.N
             piW := (tab hc.pi (by decide) (by decide)).1
             piS := by rw [hs]; exact (tab hc.pi (by decide) (by decide)).2
             piG := hc.pi.G (by decide)
             rhoPi := hc.rhoPi
             vM := fun h => absurd h hv
             vN := fun h => absurd h hv
             vG := fun h => absurd h hv
             vW := fun h => absurd h hv
             vS := fun h => absurd h hv
             vP := fun h => absurd h hv
             vE := fun h => absurd h hv
             vRc := fun h => absurd h hv
             vRho := fun h => absurd h hv
             vPi := fun h => absurd h hv
             vec := fun h => absurd h hv
             bW := fun h => absurd h hv
             bS := fun h => absurd h hv
             bP := fun h => absurd h hv
             bE := fun h => absurd h hv
             bRc := fun h => absurd h hv
             bRho := fun h => absurd h hv
             bPi := fun h => absurd h hv
             fit := fun h => absurd h hv
             img := img_st hc hfr1 h0.2 h0.1 }
  refine call_leaf hpc hrs hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨⟨hax, hsg, hof, hgr, -, hfr, hsv⟩, hlv⟩ := hQ
  have hrun : ∀ t, ReplaySc.runRS st1.data t = RVKc.rsIter (cIn m i).z c t ⟨x.1, x.2.1, [], false⟩ := by
    intro t
    induction t with
    | zero =>
      show ReplaySc.RS.mk (spongeOf st1.data.dmem (ReplaySc.selfOf st1.data)) (ReplaySc.offN st1.data) [] false = _
      rw [hs, hT1.sp, hoff]
      rfl
    | succ t ih =>
      show ReplaySc.stepRS st1.data.dmem (ReplaySc.baseOf st1.data) (ReplaySc.lenN st1.data)
        (ReplaySc.c1Of st1.data) _ = ReplaySc.stepRS (cIn m i).z.d (cIn m i).z.b (cIn m i).z.L (c - 1) _
      rw [ih, hb, hL, show ReplaySc.c1Of st1.data = c - 1 by unfold ReplaySc.c1Of; rw [hcnt]]
      refine RVKc.stepRS_congr (fun j hj => ?_) _
      have e0 := rc_word hpre hfr1 h0.2 h0.1 (hc.sE i hi _ hj) (o := 0) (by decide)
      rw [BitVec.add_zero] at e0
      exact ⟨e0, rc_word hpre hfr1 h0.2 h0.1 (hc.sE i hi _ hj) (o := 8) (by decide)⟩
  rw [hrnd, hrun] at hax hsg hof
  rw [hs] at hsg hof hgr
  have hlv2 : live st2.data.dmem = live st1.data.dmem := funext fun q => hlv hrcx q
  have hk12 : Kept st1.data.dmem st2.data.dmem := fun q hq => hsv.2.1 q (fun h => hv h.1) hq
  have hcls : ∀ q, ReplaySc.Fr st1.data st2.data.dmem q → ((Z m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 16) ∨
      ((R m).toNat + 1232 ≤ q.toNat ∧ q.toNat < (R m).toNat + 1560) ∨
      ((R m).toNat + 1568 ≤ q.toNat ∧ q.toNat < (R m).toNat + 1576) ∨ InRange base size q := fun q h => by
    unfold ReplaySc.Fr ReplaySc.Y at h
    rcases h with h | h | h
    · rcases h with h | h | h | h | ⟨h0, -⟩
      · rw [hs, inRange_iff (by omega), hTn] at h
        exact .inr (.inl ⟨by omega, by omega⟩)
      · rw [hs, inRange_iff (by rw [t_off hpre (by decide)]; omega), t_off hpre (by decide)] at h
        exact .inr (.inr (.inl ⟨by omega, by omega⟩))
      · exact .inr (.inr (.inr h))
      · rw [inRange_iff (by rw [hWn]; omega), hWn] at h
        exact .inl ⟨by omega, by omega⟩
      · exact absurd h0 hv
    · exact absurd h.1 hv
    · exact absurd h.1 hv
  have hfr' := hfr.mono hcls
  have hxb : ∀ o ∈ xbO, 832 ≤ o ∧ o + 8 ≤ 3392 ∧ (o + 8 ≤ 1232 ∨ 1576 ≤ o) := by decide
  have hmR1 : Mapped st1.data.dmem (R m) 3392 := (mapR hpre (hB.cf.kept.trans hk1)).1
  have hlv01 : live st1.data.dmem = live st.data.dmem := live_congr fun j hj => hf1 _ fun hq => by
    have := hY1 _ hq
    exact r_not_reg hpre (q := base + BitVec.ofNat 64 j) (by omega) (by omega) j hj rfl
  have hB2 : CB m i d0 st2 := cb_move hpre hB (hf1.trans hfr') (fun q hq => by
      rcases hq with hq | hq
      · exact .inl (r_in_Z hpre (by have := hY1 q hq; omega) (by have := hY1 q hq; omega))
      · rcases hq with h | h | h | h
        · exact .inl (by rw [inRange_iff g4]; omega)
        · exact .inl (by rw [inRange_iff g4]; omega)
        · exact .inl (by rw [inRange_iff g4]; omega)
        · exact .inr (.inl h))
    (fun q hq o ho => by
      have := hxb o ho
      rcases hq with hq | hq
      · have := hY1 q hq
        omega
      · rcases hq with h | h | h | h
        · omega
        · omega
        · omega
        · have := nin_fr hpre hmR1 (.inl h)
          omega)
    (hk01.trans hk12) (hsv.2.2.trans hdf1) (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl)
    (fun q _ => (congrFun hlv2 q).trans (congrFun hlv01 q))
  have kT : ∀ o, 328 ≤ o → (o + 8 ≤ 336 ∨ 344 ≤ o) → o + 8 ≤ 360 →
      word st2.data.dmem (T m + BitVec.ofNat 64 o) = word st1.data.dmem (T m + BitVec.ofNat 64 o) :=
    fun o h1 h2 h3 => keepW hfr' (by rw [t_off hpre (by omega)]; omega) fun q hq => by
      rw [t_off hpre (by omega)]
      rcases hq with h | h | h | h
      · omega
      · omega
      · omega
      · have := nin_fr hpre hmR1 (.inl h)
        omega
  have hL64 : (cIn m i).z.L < 2 ^ 64 := (word _ _).isLt
  refine cont st2 hpc2 hB2 hsv.1 hfr' hk12 hlv2 (fun y hy => ?_) fun hno => ?_
  · cases herr : (RVKc.rsIter (cIn m i).z c n ⟨x.1, x.2.1, [], false⟩).err with
    | true => simp [rs, opt, RV2.lift, RVKc.replaySumcheck, herr] at hy
    | false =>
      simp [rs, opt, RV2.lift, RVKc.replaySumcheck, herr] at hy
      subst hy
      simp only [herr, Bool.false_eq_true, ↓reduceIte] at hax
      refine ⟨hax, hsg, RVKc.rsIter_pend _ _ hT1.pend n, hgr,
        (kT 328 (by decide) (by decide) (by decide)).trans hT1.pr, hof, ?_,
        (kT 344 (by decide) (by decide) (by decide)).trans hT1.oo, hT1.oolt, ?_⟩
      · have := RVKc.rsIter_off (cIn m i).z c ⟨x.1, x.2.1, [], false⟩ n
        dsimp only at this
        have := hT1.olt
        show (RVKc.rsIter (cIn m i).z c n ⟨x.1, x.2.1, [], false⟩).off < 2 ^ 64
        omega
      · rw [← hT1.chk]
        refine hfr' _ fun hq => ?_
        have e := t_off hpre (o := 352) (by decide)
        rcases hq with h | h | h | h
        · omega
        · omega
        · omega
        · have := nin_fr hpre hmR1 (.inl h)
          omega
  · have hax' : st2.data.regs.get64 .rax = _ := hax
    cases herr : (RVKc.rsIter (cIn m i).z c n ⟨x.1, x.2.1, [], false⟩).err with
    | false =>
      simp [rs, opt, RV2.lift, RVKc.replaySumcheck, herr] at hno
    | true =>
      rw [hax', herr]
      decide

end

end X86.Pilot.NewCall0CCuts
