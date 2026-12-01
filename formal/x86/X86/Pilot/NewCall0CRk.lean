module

public import X86.Pilot.NewCall0CRs
public import X86.Pilot.NewCall0CRkM
public import X86.Pilot.SweepRVKcLvProgram

/-!
# `New_call`: the `replay_keccak` call

`rk_call`: from a walk's call to `replay_keccak(&mut transcript, KeccakShape { log_steps: ls, depth: dep }, la)` on
the transcript `T` (state `x`), the walk writing the frame below 832: back at the return with `CB`, the callee-saved
registers, the memory but the walk's writes, the stack below 16, the transcript's sponge and stream offset and the
registry, the registry kept; the model's result (through `SEq.rk`): `Ok` (RAX `-1`) with the transcript at its state,
else RAX not `-1`.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Model.Sponge X86.Pilot.NewCall0Model X86.Pilot.NewCall0CModel
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CKit
open X86.Pilot.SpongeModel (spongeOf len_pending)

@[expose] public section

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- What `replay_keccak` may change, seen from the frame. -/
def RkY (m : MachineData) (q : BitVec 64) : Prop :=
  ((Z m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 16) ∨
    ((R m).toNat + 1232 ≤ q.toNat ∧ q.toNat < (R m).toNat + 1560) ∨
    ((R m).toNat + 1568 ≤ q.toNat ∧ q.toNat < (R m).toNat + 1576) ∨ InRange base size q

/-- **A `replay_keccak` call** from a walk's leaf. -/
theorem rk_call {k ret ls dep la : Nat} {env : Env}
    (hrk : Spec (Labels.label X86.Code.F.Keccak_replay_keccak_72c08093.sym) RVKc.PreImg RVKcLv.PostS)
    (hpre : Pre m) (hc : PC m) (h0 : i < eOf m ∧ SameOutside m.dmem d0 (XT m i)) {st st1 : MachineState}
    (hB : CB m i d0 st) {lim : List (Nat × Nat × Nat)} (hl : LimT lim = true)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m lim))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    {x : WS} (hT : TM m i x st.data.dmem)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) (hrdi : reg st1.data .rdi = T m)
    (hrsi : reg st1.data .rsi = BitVec.ofNat 64 ls) (hls : ls < 2 ^ 64)
    (hrdx : reg st1.data .rdx = BitVec.ofNat 64 dep) (hdep : dep < 2 ^ 64) (hd0 : dep ≠ 0)
    (hrcx : reg st1.data .rcx = BitVec.ofNat 64 la) (hla : la < 2 ^ 64)
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Keccak_replay_keccak_72c08093.sym ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → CB m i d0 st2 →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      SameOutside st.data.dmem st2.data.dmem (fun q => InLim m lim q ∨ RkY m q) →
      Kept st.data.dmem st2.data.dmem → live st2.data.dmem = live st.data.dmem →
      (∀ y, opt (RV2.lift (RVKc.replayKeccak (cIn m i).z ls dep la) x) = some y →
        st2.data.regs.get64 .rax = BitVec.ofNat 64 18446744073709551615 ∧ TM m i y st2.data.dmem) →
      (opt (RV2.lift (RVKc.replayKeccak (cIn m i).z ls dep la) x) = none →
        st2.data.regs.get64 .rax ≠ BitVec.ofNat 64 18446744073709551615) →
      Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hi := hB.rng
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hTn : (T m).toNat = (R m).toNat + 1232 := r_off hpre (by decide)
  have hk01 : Kept d0 st1.data.dmem := hB.kp.trans hk1
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans hk01
  have hY1 : ∀ q, InLim m lim q → (R m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 832 := fun q h => limT_in hl h
  have hfr1 : NewCall0XKit4.Fr m d0 st1.data.dmem := (hB.fr.trans hf1).mono fun q hq =>
    hq.elim id fun h => .inl (r_in_Z hpre (by have := hY1 q h; omega) (by have := hY1 q h; omega))
  have hmR1 : Mapped st1.data.dmem (R m) 3392 := (mapR hpre (hB.cf.kept.trans hk1)).1
  have hT1 : TM m i x st1.data.dmem := hT.keep hpre hf1 fun q hq => .inl (by have := hY1 q hq; omega)
  have hpr : RC m (prA m i) 24 := (hc.chE i hi).sub (o := 112) (k := 24) (by decide) (by decide)
  have prN := hpr.N
  have prK := hpr.K (by decide)
  unfold NoWrap at prN
  unfold Apart at prK
  have hs : RVKc.selfOf st1.data = T m := hrdi
  have hp : RVKc.prOf st1.data = prA m i := by unfold RVKc.prOf; rw [hs]; exact hT1.pr
  have hL : RVKc.lenN st1.data = (cIn m i).z.L := by
    unfold RVKc.lenN
    rw [hp]
    exact congrArg BitVec.toNat (rc_word hpre hfr1 h0.2 h0.1 hpr (o := 16) (by decide))
  have hb : RVKc.baseOf st1.data = (cIn m i).z.b := by
    unfold RVKc.baseOf
    rw [hp]
    exact rc_word hpre hfr1 h0.2 h0.1 hpr (o := 8) (by decide)
  have hoff : RVKc.offN st1.data = x.2.1 := by
    unfold RVKc.offN
    rw [hs, hT1.off, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hT1.olt
  have hlsO : RVKc.lsOf st1.data = ls := by
    unfold RVKc.lsOf
    rw [show reg st1.data .rsi = _ from hrsi, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hls
  have hdO : RVKc.depOf st1.data = dep := by
    unfold RVKc.depOf
    rw [show reg st1.data .rdx = _ from hrdx, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hdep
  have hlaO : RVKc.laOf st1.data = la := by
    unfold RVKc.laOf
    rw [show reg st1.data .rcx = _ from hrcx, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hla
  have hWn : (RVKc.W st1.data).toNat = (R m).toNat + 8 - (stack + 1208) := by
    unfold RVKc.W MallocKit.W
    rw [hsp1, BitVec.toNat_sub, hR8, BitVec.toNat_ofNat]
    omega
  have tab : ∀ {a : BitVec 64} {N : Nat}, RC m a N → 0 < N →
      Apart a N (RVKc.W st1.data) (stack + 1216) ∧ Apart a N (T m) 360 := fun h hN0 => by
    have := h.K hN0
    unfold Apart at this ⊢
    rw [hWn, hTn]
    omega
  have kG := hpre.kG
  unfold Apart at kG
  have hbn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbn
  have hpre1 : RVKc.PreImg st1.data := by
    have pM := mapped_sub hpre.kMap hpre.kNw (b := T m) (n' := 360) (by rw [hTn]; omega) (by rw [hTn]; omega)
    have wM := mapped_sub hpre.kMap hpre.kNw (b := RVKc.W st1.data) (n' := stack + 1208 + 8) (by rw [hWn]; omega)
      (by rw [hWn]; omega)
    have hWn' : (MallocKit.W 1208 st1.data).toNat = (R m).toNat + 8 - (stack + 1208) := hWn
    refine { stk := ⟨by rw [hsp1, hR8]; omega, wM.of_kept hkm1, by unfold NoWrap; rw [hWn']; omega,
               by unfold Apart; rw [hWn']; omega, hdf1.trans (hB.cf.df.trans hpre.df)⟩
             al := by rw [hsp1, hR8]; omega
             dep := by rw [hdO]; exact hd0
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
             eS := fun j h => by rw [hL] at h; rw [hb, hs]; exact (tab (hc.sE i hi _ h) (by decide)).2
             eW := fun j h => by rw [hL] at h; rw [hb]; exact (tab (hc.sE i hi _ h) (by decide)).1
             eP := fun j h => by
               rw [hL] at h; rw [hb, hp]; exact (hc.sP i hi _ h).mono (Nat.le_refl _) (by decide)
             eG := fun j h => by rw [hL] at h; rw [hb]; exact (hc.sE i hi _ h).G (by decide)
             rcNw := hc.rc.N
             rcLo := hc.rcLo
             rcW := (tab hc.rc (by decide)).1
             rcS := by rw [hs]; exact (tab hc.rc (by decide)).2
             rcG := hc.rc.G (by decide)
             rhoNw := hc.rho.N
             rhoW := (tab hc.rho (by decide)).1
             rhoS := by rw [hs]; exact (tab hc.rho (by decide)).2
             rhoG := hc.rho.G (by decide)
             piNw := hc.pi.N
             piW := (tab hc.pi (by decide)).1
             piS := by rw [hs]; exact (tab hc.pi (by decide)).2
             piG := hc.pi.G (by decide)
             rhoPi := hc.rhoPi
             img := img_st hc hfr1 h0.2 h0.1 }
  have hz : SEq (cIn m i).z (RVKc.zOf st1.data) :=
    { b := hb, L := hL
      chk := by
        show RVKc.chkOf st1.data = false
        unfold RVKc.chkOf
        rw [hs, hT1.chk]
        rfl
      el := fun j hj => by
        have e0 := rc_word hpre hfr1 h0.2 h0.1 (hc.sE i hi _ hj) (o := 0) (by decide)
        rw [BitVec.add_zero] at e0
        exact ⟨e0, rc_word hpre hfr1 h0.2 h0.1 (hc.sE i hi _ hj) (o := 8) (by decide)⟩ }
  refine call_leaf hpc hrk hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨⟨hax, hok, hfr, hsv⟩, hlv⟩ := hQ
  have hrun : RVKc.runOf st1.data = RVKc.replayKeccak (cIn m i).z ls dep la (x.1, x.2.1) := by
    unfold RVKc.runOf
    rw [hlsO, hdO, hlaO, hs, hT1.sp, hoff]
    exact hz.rk _ _ _ _
  rw [hrun] at hax hok
  rw [hs] at hok
  have hcls : ∀ q, RVKc.Fr st1.data q → RkY m q := fun q h => by
    unfold RVKc.Fr at h
    rcases h with h | h | h | h
    · rw [hs, inRange_iff (by rw [hTn]; omega), hTn] at h
      exact .inr (.inl ⟨by omega, by omega⟩)
    · rw [hs, inRange_iff (by rw [t_off hpre (by decide)]; omega), t_off hpre (by decide)] at h
      exact .inr (.inr (.inl ⟨by omega, by omega⟩))
    · rw [inRange_iff (by rw [hWn]; omega), hWn] at h
      exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inr (.inr h))
  have hfr' := hfr.mono hcls
  have hxb : ∀ o ∈ xbO, 832 ≤ o ∧ o + 8 ≤ 3392 ∧ (o + 8 ≤ 1232 ∨ 1576 ≤ o) := by decide
  have hlv01 : live st1.data.dmem = live st.data.dmem := live_congr fun j hj => hf1 _ fun hq => by
    have := hY1 _ hq
    exact r_not_reg hpre (q := base + BitVec.ofNat 64 j) (by omega) (by omega) j hj rfl
  have hlv2 : live st2.data.dmem = live st.data.dmem := (funext hlv).trans hlv01
  have hk12 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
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
    (fun q _ => congrFun hlv2 q)
  have kT : ∀ o, (328 ≤ o ∧ o + 8 ≤ 336 ∨ 344 ≤ o ∧ o + 8 ≤ 360) →
      word st2.data.dmem (T m + BitVec.ofNat 64 o) = word st1.data.dmem (T m + BitVec.ofNat 64 o) :=
    fun o h1 => keepW hfr' (by rw [t_off hpre (by omega)]; omega) fun q hq => by
      rw [t_off hpre (by omega)]
      rcases hq with h | h | h | h
      · omega
      · omega
      · omega
      · have := nin_fr hpre hmR1 (.inl h)
        omega
  have hL64 : (cIn m i).z.L < 2 ^ 64 := (word _ _).isLt
  refine cont st2 hpc2 hB2 hsv.1 (hf1.trans hfr') (hk1.trans hk12) hlv2 (fun y hy => ?_) fun hno => ?_
  · cases e : RVKc.replayKeccak (cIn m i).z ls dep la (x.1, x.2.1) with
    | error => simp [RV2.lift, opt, e] at hy
    | ok y' =>
      simp only [RV2.lift, opt, e, Option.some.injEq] at hy
      subst hy
      rw [e] at hax
      obtain ⟨hsg, hof, hgr⟩ := hok _ e
      have hP := kk_rk hL64 ls dep la _ y' ⟨hT1.pend, hT1.olt⟩ e
      refine ⟨hax, hsg, hP.1, hgr, (kT 328 (by omega)).trans hT1.pr, hof, hP.2,
        (kT 344 (by omega)).trans hT1.oo, hT1.oolt, ?_⟩
      rw [← hT1.chk]
      refine hfr' _ fun hq => ?_
      have e := t_off hpre (o := 352) (by decide)
      rcases hq with h | h | h | h
      · omega
      · omega
      · omega
      · have := nin_fr hpre hmR1 (.inl h)
        omega
  · cases e : RVKc.replayKeccak (cIn m i).z ls dep la (x.1, x.2.1) with
    | ok y' => simp [RV2.lift, opt, e] at hno
    | error a =>
      rw [e] at hax
      exact (show st2.data.regs.get64 .rax = a from hax) ▸ kke_rk ls dep la _ a e

end

end X86.Pilot.NewCall0CCuts
