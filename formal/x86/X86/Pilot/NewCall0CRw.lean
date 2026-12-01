module

public import X86.Pilot.NewCall0CRs
public import X86.Pilot.NewCall0CQv
public import X86.Pilot.NewCall0CWp

/-!
# `New_call`: the `replay_whir` call

`rw_call`: from a walk's call to `replay_whir(&mut transcript, n, r)` on the transcript `T` (state `x`), the walk
writing the frame below 832: back at the return with `CB`, the callee-saved registers, the memory but the walk's
writes, the stack below 16, the transcript's sponge and offsets, the registry and bytes that were not data memory, the
registry's entries at data bytes kept; the model's result (`wpC`, through `WEq.rw`): `Ok` (RAX `-1`) with the
transcript at its state, else RAX not `-1`.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Model.Sponge X86.Pilot.NewCall0Model X86.Pilot.NewCall0CModel
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CKit
open X86.Pilot.SpongeModel (spongeOf len_pending)

@[expose] public section

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- What `replay_whir` may change, seen from the frame. -/
def RwY (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  ((Z m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 16) ∨
    ((R m).toNat + 1232 ≤ q.toNat ∧ q.toNat < (R m).toNat + 1560) ∨
    ((R m).toNat + 1568 ≤ q.toNat ∧ q.toNat < (R m).toNat + 1584) ∨ InRange base size q ∨ d.get? q = none

/-- **A `replay_whir` call** from a walk's leaf. -/
theorem rw_call {k ret n r : Nat} {env : Env}
    (hrw : Spec (Labels.label X86.Code.F.Whir_replay_whir_ccdce52b.sym) NewCall0CQv.PreI RV2.Post)
    (hpre : Pre m) (hc : PC m) (h0 : i < eOf m ∧ SameOutside m.dmem d0 (XT m i)) {st st1 : MachineState}
    (hB : CB m i d0 st) {lim : List (Nat × Nat × Nat)} (hl : LimT lim = true)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m lim))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    {x : WS} (hT : TM m i x st.data.dmem)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) (hrdi : reg st1.data .rdi = T m)
    (hrsi : reg st1.data .rsi = BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    (hrdx : reg st1.data .rdx = BitVec.ofNat 64 r) (hr : r < 2 ^ 64)
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Whir_replay_whir_ccdce52b.sym ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → CB m i d0 st2 →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      SameOutside st.data.dmem st2.data.dmem (fun q => InLim m lim q ∨ RwY m st.data.dmem q) →
      Kept st.data.dmem st2.data.dmem →
      (∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q) →
      (∀ y, opt (RV2.replayWhir (wpC (cIn m i) n r) x) = some y →
        st2.data.regs.get64 .rax = BitVec.ofNat 64 18446744073709551615 ∧ TM m i y st2.data.dmem) →
      (opt (RV2.replayWhir (wpC (cIn m i) n r) x) = none →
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
  have hpr : RC m (prA m i) 48 := (hc.chE i hi).sub (o := 112) (k := 48) (by decide) (by decide)
  have hs : RV2.selfOf st1.data = T m := hrdi
  have hp : RV2.prOf st1.data = prA m i := by unfold RV2.prOf; rw [hs]; exact hT1.pr
  have hL : RV2.lenN st1.data = (cIn m i).z.L := by
    unfold RV2.lenN
    rw [hp]
    exact congrArg BitVec.toNat (rc_word hpre hfr1 h0.2 h0.1 hpr (o := 16) (by decide))
  have hb : RV2.baseOf st1.data = (cIn m i).z.b := by
    unfold RV2.baseOf
    rw [hp]
    exact rc_word hpre hfr1 h0.2 h0.1 hpr (o := 8) (by decide)
  have hnO : RV2.nOf st1.data = n := by
    unfold RV2.nOf
    rw [show reg st1.data .rsi = _ from hrsi, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hn
  have hrO : RV2.rOf st1.data = r := by
    unfold RV2.rOf
    rw [show reg st1.data .rdx = _ from hrdx, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hr
  have hWn : (RV2.W st1.data).toNat = (R m).toNat + 8 - (stack + 1400) := by
    unfold RV2.W MallocKit.W
    rw [hsp1, BitVec.toNat_sub, hR8, BitVec.toNat_ofNat]
    omega
  have kG := hpre.kG
  unfold Apart at kG
  have hbn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbn
  have ro0 : ∀ {a : BitVec 64} {N : Nat}, RC m a N → Apart a N (Z m) (stack + KS + 8) → Apart a N base size →
      RV2.RO st1.data a N := fun h hK' hG => by
    unfold Apart at hK'
    refine ⟨h.M.of_kept hkm1, h.N, ?_, hG, ?_⟩
    · rw [hs]; unfold Apart; rw [hTn]; omega
    · unfold Apart; rw [hWn]; omega
  have ro : ∀ {a : BitVec 64} {N : Nat}, RC m a N → 0 < N → RV2.RO st1.data a N := fun h hN => ro0 h (h.K hN) (h.G hN)
  have roS : ∀ {a : BitVec 64} {N : Nat}, RCS m a N → RV2.RO st1.data a N := fun h => ro0 h.toRC h.K0 h.G0
  have hob : (RV2.wpOf st1.data).ob = NewCall0CModel.ob (cIn m i) := by
    show word st1.data.dmem (RV2.prOf st1.data + BitVec.ofNat 64 32) = _
    rw [hp]
    exact rc_word hpre hfr1 h0.2 h0.1 hpr (o := 32) (by decide)
  have hoc : (RV2.wpOf st1.data).oc = NewCall0CModel.oc (cIn m i) := by
    show (word st1.data.dmem (RV2.prOf st1.data + BitVec.ofNat 64 40)).toNat = _
    rw [hp]
    exact congrArg BitVec.toNat (rc_word hpre hfr1 h0.2 h0.1 hpr (o := 40) (by decide))
  have hhd : ∀ o, (RV2.wpOf st1.data).hd o = NewCall0CModel.ob (cIn m i) + BitVec.ofNat 64 (24 * o) := fun o => by
    unfold RV2.WP.hd
    rw [hob]
  have hpp : ∀ o < NewCall0CModel.oc (cIn m i), (RV2.wpOf st1.data).pp o = NewCall0CModel.pp (cIn m i) o :=
    fun o ho => by
      show word st1.data.dmem ((RV2.wpOf st1.data).hd o + BitVec.ofNat 64 8) = _
      rw [hhd, rc_word hpre hfr1 h0.2 h0.1 (hc.oH i hi o ho) (o := 8) (by decide)]
      exact wpC_pp (cIn m i) n r o
  have hpl : ∀ o < NewCall0CModel.oc (cIn m i), (RV2.wpOf st1.data).pl o = NewCall0CModel.pl (cIn m i) o :=
    fun o ho => by
      show (word st1.data.dmem ((RV2.wpOf st1.data).hd o + BitVec.ofNat 64 16)).toNat = _
      rw [hhd, rc_word hpre hfr1 h0.2 h0.1 (hc.oH i hi o ho) (o := 16) (by decide)]
      exact wpC_pl (cIn m i) n r o
  have ent : 1 ≤ r ∧ r ≤ 4 ∧ 16 ≤ n ∧ n ≤ 30 → RV2.qpOf st1.data = (wpC (cIn m i) n r).qp ∧
      RV2.qlOf st1.data = (wpC (cIn m i) n r).ql ∧ RCS m (wpC (cIn m i) n r).qp (8 * (wpC (cIn m i) n r).ql) := by
    intro hsh
    have e1 : BitVec.ofNat 64 (240 * (r - 1) + 16 * (n - 16)) =
        BitVec.ofNat 64 (16 * (15 * (r - 1) + (n - 16))) := congrArg _ (by omega)
    have e2 : BitVec.ofNat 64 (240 * (r - 1) + 16 * (n - 16) + 8) =
        BitVec.ofNat 64 (16 * (15 * (r - 1) + (n - 16)) + 8) := congrArg _ (by omega)
    have ht : 15 * (r - 1) + (n - 16) < 60 := by omega
    have hE : RV2.entOf st1.data = WdcModel.T + BitVec.ofNat 64 (240 * (r - 1) + 16 * (n - 16)) := by
      unfold RV2.entOf
      rw [hrO, hnO]
    refine ⟨?_, ?_, ?_⟩
    · unfold RV2.qpOf
      rw [hE, e1, rc_word hpre hfr1 h0.2 h0.1 hc.wt (o := 16 * (15 * (r - 1) + (n - 16))) (by omega)]
      show _ = word m.dmem (WdcModel.T + BitVec.ofNat 64 (240 * (r - 1) + 16 * (n - 16)))
      rw [e1]
    · unfold RV2.qlOf RV2.qlW
      rw [hE, BitVec.add_assoc, ← BitVec.ofNat_add, e2,
        rc_word hpre hfr1 h0.2 h0.1 hc.wt (o := 16 * (15 * (r - 1) + (n - 16)) + 8) (by omega)]
      show _ = (word m.dmem (WdcModel.T + BitVec.ofNat 64 (240 * (r - 1) + 16 * (n - 16) + 8))).toNat
      rw [e2]
    · show RCS m (word m.dmem (WdcModel.T + BitVec.ofNat 64 (240 * (r - 1) + 16 * (n - 16))))
        (8 * (word m.dmem (WdcModel.T + BitVec.ofNat 64 (240 * (r - 1) + 16 * (n - 16) + 8))).toNat)
      rw [e1, e2]
      exact hc.wq _ ht
  have himg : X86.Code.ImageLoaded st1.data := img_st hc hfr1 h0.2 h0.1
  have hkt := ImageFacts.keccakF_tables himg
  have hpre1 : NewCall0CQv.PreI st1.data := by
    have pM := mapped_sub hpre.kMap hpre.kNw (b := T m) (n' := 360) (by rw [hTn]; omega) (by rw [hTn]; omega)
    have wM := mapped_sub hpre.kMap hpre.kNw (b := RV2.W st1.data) (n' := stack + 1400 + 8) (by rw [hWn]; omega)
      (by rw [hWn]; omega)
    have hWn' : (MallocKit.W 1400 st1.data).toNat = (R m).toNat + 8 - (stack + 1400) := hWn
    refine { stk := ⟨by rw [hsp1, hR8]; omega, wM.of_kept hkm1, by unfold NoWrap; rw [hWn']; omega,
               by unfold Apart; rw [hWn']; omega, hdf1.trans (hB.cf.df.trans hpre.df)⟩
             al := by rw [hsp1, hR8]; omega
             ground := by rw [hs]; exact hT1.gnd
             n4 := by rw [hs, ← len_pending, hT1.sp]; exact hT1.pend
             sM := by rw [hs]; exact pM.of_kept hkm1
             sN := by rw [hs]; unfold NoWrap; omega
             sW := by rw [hs]; unfold Apart; rw [hWn, hTn]; omega
             sG := by rw [hs]; unfold Apart; rw [hTn]; omega
             pr := by rw [hp]; exact ro hpr (by decide)
             el := fun j h => by rw [hL] at h; rw [hb]; exact ro (hc.sE i hi _ h) (by decide)
             elP := fun j h => by rw [hL] at h; rw [hb, hp]; exact hc.sP i hi _ h
             hd := fun o h => by rw [hoc] at h; rw [hhd]; exact ro (hc.oH i hi o h) (by decide)
             hdP := fun o h => by rw [hoc] at h; rw [hhd, hp]; exact hc.oHP i hi o h
             pp := fun o h => by rw [hoc] at h; rw [hpp o h, hpl o h]; exact roS (hc.oPP i hi o h)
             ppE := fun o h => by
               rw [hoc] at h; rw [hpp o h, hpl o h]
               exact fun hz => (hc.oPE i hi o h hz).imp id fun hM => hM.of_kept hkm1
             rc := ro hc.rc (by decide)
             rcAt := hkt.1
             rcLo := hc.rcLo
             rho := ro hc.rho (by decide)
             rhoAt := hkt.2.1
             pi := ro hc.pi (by decide)
             piAt := hkt.2.2
             rhoPi := hc.rhoPi
             tab := ro hc.wt (by decide)
             t0 := hc.wt0
             qs := fun hsh => by
               obtain ⟨h1, h2, h3, h4⟩ := hsh
               rw [hrO] at h1 h2
               rw [hnO] at h3 h4
               obtain ⟨e1, e2, e3⟩ := ent ⟨h1, h2, h3, h4⟩
               rw [e1, e2]
               exact roS e3
             img := himg }
  have hW : WEq (wpC (cIn m i) n r) (RV2.wpOf st1.data) :=
    { z := { b := hb, L := hL
             chk := by
               show RV2.chkOf st1.data = false
               unfold RV2.chkOf
               rw [hs, hT1.chk]
               rfl
             el := fun j hj => by
               have e0 := rc_word hpre hfr1 h0.2 h0.1 (hc.sE i hi _ hj) (o := 0) (by decide)
               rw [BitVec.add_zero] at e0
               exact ⟨e0, rc_word hpre hfr1 h0.2 h0.1 (hc.sE i hi _ hj) (o := 8) (by decide)⟩ }
      n := hnO
      r := hrO
      shp := fun hsh => by
        obtain ⟨e1, e2, e3⟩ := ent hsh
        refine ⟨e2, fun l hl => ?_⟩
        show (word st1.data.dmem (RV2.qpOf st1.data + BitVec.ofNat 64 (8 * l))).toNat = _
        rw [e1, rc_word hpre hfr1 h0.2 h0.1 e3.toRC (o := 8 * l) (by omega)]
        rfl
      oc := hoc
      pp := fun o ho => by
        refine ⟨(hpp o ho).trans (wpC_pp _ _ _ o).symm, (hpl o ho).trans (wpC_pl _ _ _ o).symm,
          fun j hj t ht => ?_⟩
        rw [wpC_pl] at hj
        have hts : t ≤ 48 := by simp at ht; omega
        rw [wpC_pp]
        exact rc_word hpre hfr1 h0.2 h0.1 (hc.oPP i hi o ho).toRC (o := 56 * j + t) (by omega) }
  refine call_leaf hpc hrw hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hax, hok, hfr, hlv, hsv⟩ := hQ
  have hx0 : RV2.x0 st1.data = x := by
    unfold RV2.x0 RV2.offN RV2.ooN
    rw [hs, hT1.sp, hT1.off, hT1.oo, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hT1.olt,
      Nat.mod_eq_of_lt hT1.oolt]
  have hrun : RV2.runOf st1.data = RV2.replayWhir (wpC (cIn m i) n r) x := by
    unfold RV2.runOf
    rw [hx0]
    exact hW.rw x
  rw [hrun] at hax hok
  rw [hs] at hok
  have hcls : ∀ q, RV2.Fr st1.data q → RwY m st1.data.dmem q := fun q h => by
    unfold RV2.Fr at h
    rcases h with h | h | h | h | h
    · rw [hs, inRange_iff (by rw [hTn]; omega), hTn] at h
      exact .inr (.inl ⟨by omega, by omega⟩)
    · rw [hs, inRange_iff (by rw [t_off hpre (by decide)]; omega), t_off hpre (by decide)] at h
      exact .inr (.inr (.inl ⟨by omega, by omega⟩))
    · rw [inRange_iff (by rw [hWn]; omega), hWn] at h
      exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))
  have hfr' := hfr.mono hcls
  have hxb : ∀ o ∈ xbO, 832 ≤ o ∧ o + 8 ≤ 3392 ∧ (o + 8 ≤ 1232 ∨ 1584 ≤ o) := by decide
  have hlv01 : live st1.data.dmem = live st.data.dmem := live_congr fun j hj => hf1 _ fun hq => by
    have := hY1 _ hq
    exact r_not_reg hpre (q := base + BitVec.ofNat 64 j) (by omega) (by omega) j hj rfl
  have hk12 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
  have hB2 : CB m i d0 st2 := cb_move hpre hB (hf1.trans hfr') (fun q hq => by
      rcases hq with hq | hq
      · exact .inl (r_in_Z hpre (by have := hY1 q hq; omega) (by have := hY1 q hq; omega))
      · rcases hq with h | h | h | h | h
        · exact .inl (by rw [inRange_iff g4]; omega)
        · exact .inl (by rw [inRange_iff g4]; omega)
        · exact .inl (by rw [inRange_iff g4]; omega)
        · exact .inr (.inl h)
        · exact .inr (.inr (STPush.none_of_kept hk01 h)))
    (fun q hq o ho => by
      have := hxb o ho
      rcases hq with hq | hq
      · have := hY1 q hq
        omega
      · rcases hq with h | h | h | h | h
        · omega
        · omega
        · omega
        · have := nin_fr hpre hmR1 (.inl h)
          omega
        · have := nin_fr hpre hmR1 (.inr h)
          omega)
    (hk01.trans hk12) (hsv.2.2.trans hdf1) (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl)
    (fun q hq => (hlv q (hk01 q hq)).trans (congrFun hlv01 q))
  have kT : ∀ o, (328 ≤ o ∧ o + 8 ≤ 336 ∨ 352 ≤ o ∧ o + 8 ≤ 360) →
      word st2.data.dmem (T m + BitVec.ofNat 64 o) = word st1.data.dmem (T m + BitVec.ofNat 64 o) :=
    fun o h1 => keepW hfr' (by rw [t_off hpre (by omega)]; omega) fun q hq => by
      rw [t_off hpre (by omega)]
      rcases hq with h | h | h | h | h
      · omega
      · omega
      · omega
      · have := nin_fr hpre hmR1 (.inl h)
        omega
      · have := nin_fr hpre hmR1 (.inr h)
        omega
  have hL64 : (wpC (cIn m i) n r).z.L < 2 ^ 64 := (word _ _).isLt
  have hoc64 : (wpC (cIn m i) n r).oc < 2 ^ 64 := (word _ _).isLt
  have hfs : SameOutside st.data.dmem st2.data.dmem (fun q => InLim m lim q ∨ RwY m st.data.dmem q) :=
    hf1.trans (hfr'.mono fun q h => by
      rcases h with h | h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr (STPush.none_of_kept hk1 h)))))
  refine cont st2 hpc2 hB2 hsv.1 hfs (hk1.trans hk12) (fun q hq => (hlv q (hk1 q hq)).trans (congrFun hlv01 q))
    (fun y hy => ?_) fun hno => ?_
  · cases e : RV2.replayWhir (wpC (cIn m i) n r) x with
    | error => rw [e] at hy; cases hy
    | ok y' =>
      rw [e] at hy
      cases hy
      rw [e] at hax
      obtain ⟨hsg, hof, hoo, hgr⟩ := hok _ e
      have hP := rw_pend hL64 hoc64 x _ ⟨hT1.pend, hT1.olt, hT1.oolt⟩ e
      refine ⟨hax, hsg, hP.1, hgr, (kT 328 (by omega)).trans hT1.pr, hof, hP.2.1, hoo, hP.2.2, ?_⟩
      rw [← hT1.chk]
      refine hfr' _ fun hq => ?_
      have e := t_off hpre (o := 352) (by decide)
      rcases hq with h | h | h | h | h
      · omega
      · omega
      · omega
      · have := nin_fr hpre hmR1 (.inl h)
        omega
      · have := nin_fr hpre hmR1 (.inr h)
        omega
  · cases e : RV2.replayWhir (wpC (cIn m i) n r) x with
    | ok y' => rw [e] at hno; cases hno
    | error a =>
      rw [e] at hax
      exact (show st2.data.regs.get64 .rax = a from hax) ▸ rw_err _ x a e

end

end X86.Pilot.NewCall0CCuts
