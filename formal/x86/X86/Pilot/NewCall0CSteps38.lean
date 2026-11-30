module

public import X86.Pilot.NewCall0CSteps36
import all X86.Pilot.NewCall0CW1833
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: `finish` and the heights' free (1858)

`s1858`: past `replay_whir` an error to 1790, or `finish`'s checks (the stream's offset at its length, the openings'
at their count) failing to 1790, else `free` of the heights to 1869 (`TF`). `tf_free`: the tail's state through that
`free` is `TF`.
-/

namespace X86.Pilot.NewCall0CSteps38

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1833 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CSteps12
  X86.Pilot.NewCall0CSteps17 X86.Pilot.NewCall0CSteps21 X86.Pilot.NewCall0CSteps23 X86.Pilot.NewCall0CSteps35
  X86.Pilot.NewCall0CSteps36

@[expose] public section

theorem eqW {x y : BitVec 64} (h : CmpOp.apply .eq .W64 x y = true) : x = y := by
  simpa only [CmpOp.apply, low_W64, beq_iff_eq] using h

theorem neW {x y : BitVec 64} (h : CmpOp.apply .eq .W64 x y = false) : x ≠ y := by
  simpa only [CmpOp.apply, low_W64, beq_eq_false_iff_ne] using h

theorem t344 {m : MachineData} [AllocModel] : T m + BitVec.ofNat 64 344 = R m + BitVec.ofNat 64 1576 := by
  unfold T
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem ofNat_eq {a : Nat} {w : BitVec 64} (ha : a < 2 ^ 64) (h : BitVec.ofNat 64 a = w) : a = w.toNat := by
  rw [← h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **An error past the bus** from a failed replay, no write: 1790. -/
theorem x1790_nr {k : Nat} {st st1 : MachineState} (hB : CB m i d0 st) {r : List E × WS} {v : WS}
    (h : TQ m i d0 r v st) (hn : chRes m i = none) (hpc : st1.pc = Host.addrOf (k + 1790))
    (he : st1.data.dmem = st.data.dmem) (hdf : st1.data.df = st.data.df) (hsp : rspOf st1.data = SP m)
    (hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14) : X1790 k m i d0 st1 :=
  ⟨hpc, cb_dmem hB he hdf hsp, hn, by rw [he, hbx]; exact h.hs.blk, by rw [he]; exact h.hs.hb,
    by rw [he, hbx]; exact h.hs.ap, ⟨_, h.vf.toVH.same he hbx⟩, by rw [he, h14]; exact h.r14,
    by rw [he]; exact h.w56⟩

omit [XHost] in
/-- A frame word or a rows' word through the heights' `free`. -/
theorem kw_free (hpre : Pre m) {st st' : MachineState} (hB : CB m i d0 st) {p : BitVec 64} {N : Nat}
    (hp : FB d0 st.data.dmem p N) (hf : SameOutside st.data.dmem st'.data.dmem (FFr m p N)) :
    (∀ o, 16 ≤ o → o + 8 ≤ 3392 →
      word st'.data.dmem (R m + BitVec.ofNat 64 o) = word st.data.dmem (R m + BitVec.ofNat 64 o)) ∧
    ∀ {b : BitVec 64}, FB d0 st.data.dmem b 48 → Apart p N b 48 → ∀ o, o + 8 ≤ 48 →
      word st'.data.dmem (b + BitVec.ofNat 64 o) = word st.data.dmem (b + BitVec.ofNat 64 o) := by
  have hfc : SameOutside st.data.dmem st'.data.dmem
      fun q => InRange p N q ∨ q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 3392 ≤ q.toNat :=
    hf.mono fun q hq => ffr_fr hpre hq
  refine ⟨fun o h1 h2 => fw_free hpre hB hp.fresh hfc h1 h2, ?_⟩
  intro b hF ha o ho
  have hnw := hF.nw
  unfold NoWrap at hnw
  refine Cfg.keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun q hq => ?_
  have hn := ffr_nin hpre hB hp.nw hF ha hq
  rw [toNat_add_ofNat _ _ (by omega)]
  refine Classical.byContradiction fun hc => hn ?_
  rw [inRange_iff hnw]
  omega

/-- **The tail through the heights' `free`**: `TF`, when `finish`'s checks pass. -/
theorem tf_free (hpre : Pre m) {st st' : MachineState} (hB : CB m i d0 st) {r : List E × WS} {v z : WS}
    (h : TQ m i d0 r v st) (hz : tq6 m i v = some z) (hF : tqF m i z)
    (hf : SameOutside st.data.dmem st'.data.dmem (FFr m (word st.data.dmem (R m + BitVec.ofNat 64 32)) 48))
    (hs : ∀ q, ¬InRange (word st.data.dmem (R m + BitVec.ofNat 64 32)) 48 q → (st.data.dmem.get? q).isSome →
      (st'.data.dmem.get? q).isSome)
    (hlv : ∀ q, q ≠ word st.data.dmem (R m + BitVec.ofNat 64 32) → live st'.data.dmem q = live st.data.dmem q)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (h14 : st'.data.regs.get64 .r14 = st.data.regs.get64 .r14)
    (hbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) : TF m i d0 r.1 st' := by
  have hp := h.hs.hb
  obtain ⟨kw, kf⟩ := kw_free hpre hB hp hf
  refine ⟨rpl_tf h hz hF, h.vf.free hpre hB (by decide) hp (fun h0 => (h.vf.apH h0).symm) hf hs hlv hbx,
    h14.trans (h.r14.trans (kw 480 (by decide) (by decide)).symm), hbp.trans h.rbp,
    (kw 56 (by decide) (by decide)).trans (h.w56.trans (kw 488 (by decide) (by decide)).symm), fun k hk => ?_,
    by rw [hbx]; exact fb_free h.hs.blk hp h.hs.ap hs hlv, (kw 64 (by decide) (by decide)).trans h.hs.w64,
    (kw 72 (by decide) (by decide)).trans h.hs.w72, (kw 40 (by decide) (by decide)).trans h.hs.w40⟩
  rw [hbx, kf h.hs.blk h.hs.ap.symm (8 * k) (by omega)]
  exact h.hs.rw k hk

/-- **`finish` and the heights' `free`** (1858 to 1790 or 1869). -/
theorem s1858 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) : S1858 k := by
  intro m hpre hc i d0 _ st h0 hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨hmR, hnR⟩ := mapR hpre hX.cb.cf.kept
  have hi := hX.cb.rng
  have hpr : RC m (prA m i) 48 := (hc.chE i hi).sub (o := 112) (k := 48) (by decide) (by decide)
  have hkm : Kept m.dmem st.data.dmem := hX.cb.k0.trans hX.cb.kp
  have hpM := hpr.M.of_kept hkm
  have hfK := hpr.K (by decide)
  unfold Apart at hfK
  let E := Env.ofMachine st.data [(R m, 3392), (prA m i, 48)] (fun _ => 0) (Host.addrOf (k + 1869)).toBitVec
  have hwf : E.WF := by env_with [⟨hmR, hnR⟩, ⟨hpM, hpr.N⟩] [hfK, g0, g2, g3, g4, hK]
  have hm : Match E S1858c st.data := by
    have h0' : Match E (init [3392, 48] [(.r13, .ptr 0 1232), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hX.r13.trans (eval_ptr rfl 1232).symm,
        hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (h0'.withAlign (r := 0) (k := 4)
      (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withAlias (r := 1) (o := 0) ?_
    show E.load 0 1560 8 = _
    rw [load_eq (r := 0) rfl hmR (by decide), Env.base_eq (b := prA m i) (n := 48) rfl,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hX.pr
  obtain ⟨r, v, x, y, hTQ, hx, hy, h15, h12, hok, her⟩ := hX.tq
  have hL : word st.data.dmem (prA m i + BitVec.ofNat 64 16) = word m.dmem (prA m i + BitVec.ofNat 64 16) :=
    rc_word hpre hX.cb.fr h0.2 h0.1 hpr (o := 16) (by decide)
  have hO : word st.data.dmem (prA m i + BitVec.ofNat 64 40) = word m.dmem (prA m i + BitVec.ofNat 64 40) :=
    rc_word hpre hX.cb.fr h0.2 h0.1 hpr (o := 40) (by decide)
  have ld1 : E.load 0 1568 8 = word st.data.dmem (R m + BitVec.ofNat 64 1568) :=
    load_eq (r := 0) rfl hmR (by decide)
  have ld2 : E.load 0 1576 8 = word st.data.dmem (R m + BitVec.ofNat 64 1576) :=
    load_eq (r := 0) rfl hmR (by decide)
  have ld3 : E.load 1 16 8 = word st.data.dmem (prA m i + BitVec.ofNat 64 16) := load_eq (r := 1) rfl hpM (by decide)
  have ld4 : E.load 1 40 8 = word st.data.dmem (prA m i + BitVec.ofNat 64 40) := load_eq (r := 1) rfl hpM (by decide)
  -- `replay_whir` passed: its result and the transcript's offsets
  have okz : st.data.regs.get64 .rax = BitVec.ofNat 64 18446744073709551615 →
      ∃ z, tq6 m i v = some z ∧ TM m i z st.data.dmem := fun hax => by
    cases e : tq6 m i v with
    | none => exact absurd hax (her e)
    | some z => exact ⟨z, rfl, (hok z e).2⟩
  have hoff : ∀ z, TM m i z st.data.dmem → word st.data.dmem (R m + BitVec.ofNat 64 1568) = BitVec.ofNat 64 z.2.1 :=
    fun z hT => by rw [← t336]; exact hT.off
  have hoo : ∀ z, TM m i z st.data.dmem → word st.data.dmem (R m + BitVec.ofNat 64 1576) = BitVec.ofNat 64 z.2.2 :=
    fun z hT => by rw [← t344]; exact hT.oo
  ok_split w1858c_ok with kp0 r130 sp0 mem0 rg0 kp1 ax1 cx1 r131 sp1 mem1 rg1 kp2 ax2 cx2 r132 sp2 mem2 rg2 kp3 ax3
    cx3 di3 r133 sp3 ra3 rg3 ww3
  walk_open hp w1858c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · have h := hc1.1
    change (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615))) = true at h
    rw [Bool.not_eq_true'] at h
    have hax := neM h
    have hn : tq6 m i v = none := by
      cases e : tq6 m i v with
      | none => rfl
      | some z => exact absurd (hok z e).1 hax
    exact .done _ (.inl (x1790_of hX.cb hTQ hn hpc1 (hm1.dmem_eq hwf mem0) hm1.df
      ((reg_of hm1 sp0).trans (eval_ptr rfl 16)) (reg_all hm1 kp0 (q := .rbx) (by simp))
      (reg_all hm1 kp0 (q := .r14) (by simp))))
  · have h := hc1.2.1
    change (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615))) = false at h
    rw [Bool.not_eq_false'] at h
    obtain ⟨z, hz, hT⟩ := okz (eqM h)
    have h1 := hc1.1
    change (!(CmpOp.apply .eq .W64 (E.load 0 1568 8) (E.load 1 16 8))) = true at h1
    rw [Bool.not_eq_true', ld1, ld3, hoff z hT, hL] at h1
    have hnF : ¬tqF m i z := fun hF => by
      unfold tqF at hF
      exact neW h1 (by rw [hF.1]; exact (RV2.word_ofNat_toNat _).symm)
    exact .done _ (.inl (x1790_nr hX.cb hTQ (nr_tf hTQ hz hnF) hpc1 (hm1.dmem_eq hwf mem1) hm1.df
      ((reg_of hm1 sp1).trans (eval_ptr rfl 16)) (reg_all hm1 kp1 (q := .rbx) (by simp))
      (reg_all hm1 kp1 (q := .r14) (by simp))))
  · have h := hc1.2.2.1
    change (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615))) = false at h
    rw [Bool.not_eq_false'] at h
    obtain ⟨z, hz, hT⟩ := okz (eqM h)
    have h1 := hc1.1
    change (!(CmpOp.apply .eq .W64 (E.load 0 1576 8) (E.load 1 40 8))) = true at h1
    rw [Bool.not_eq_true', ld2, ld4, hoo z hT, hO] at h1
    have hnF : ¬tqF m i z := fun hF => by
      unfold tqF at hF
      exact neW h1 (by rw [hF.2]; exact (RV2.word_ofNat_toNat _).symm)
    exact .done _ (.inl (x1790_nr hX.cb hTQ (nr_tf hTQ hz hnF) hpc1 (hm1.dmem_eq hwf mem2) hm1.df
      ((reg_of hm1 sp2).trans (eval_ptr rfl 16)) (reg_all hm1 kp2 (q := .rbx) (by simp))
      (reg_all hm1 kp2 (q := .r14) (by simp))))
  · have h := hc1.2.2.1
    change (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615))) = false at h
    rw [Bool.not_eq_false'] at h
    obtain ⟨z, hz, hT⟩ := okz (eqM h)
    have h1 := hc1.2.1
    change (!(CmpOp.apply .eq .W64 (E.load 0 1568 8) (E.load 1 16 8))) = false at h1
    rw [Bool.not_eq_false', ld1, ld3, hoff z hT, hL] at h1
    have h2 := hc1.1
    change (!(CmpOp.apply .eq .W64 (E.load 0 1576 8) (E.load 1 40 8))) = false at h2
    rw [Bool.not_eq_false', ld2, ld4, hoo z hT, hO] at h2
    have hF : tqF m i z := by
      unfold tqF
      exact ⟨ofNat_eq hT.olt (eqW h1), ofNat_eq hT.oolt (eqW h2)⟩
    have hH := hTQ.hs.hb
    have hf1 := frR hm1 hwf ww3 (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    have hlv1 := fw_lv hpre (lim := [(0, 8, 16)]) (by decide) hf1
    have hbx1 : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp3 (q := .rbx) (by simp)
    have h141 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 := reg_all hm1 kp3 (q := .r14) (by simp)
    have hbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp := reg_all hm1 kp3 (q := .rbp) (by simp)
    refine fc_call' hfree hpre hX.cb (lim := [(0, 8, 16)]) (by decide) hH (hf1.mono fun _ h => .inl h) hk1 hm1.df
      ((reg_of hm1 sp3).trans (eval_ptr rfl 8)) ((reg_of hm1 di3).trans (load_eq (r := 0) rfl hmR (by decide))) hpc1
      fun st2 hpc2 hB2 hcs hfr hs hlv => ?_
    have hf : SameOutside st.data.dmem st2.data.dmem (FFr m (word st.data.dmem (R m + BitVec.ofNat 64 32)) 48) :=
      (hf1.trans hfr).mono fun q h => by
        rcases h with h | h | h | h
        · have := inLim1 h
          exact .inr (.inr ⟨by omega, this.2⟩)
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨h.1, by omega⟩)
    exact .done _ (.inr ⟨hpc2, hB2, (hcs .r13 rfl).trans ((reg_of hm1 r133).trans (eval_ptr rfl 1232)),
      ⟨r.1, tf_free hpre hX.cb hTQ hz hF hf (fun q h1 h2 => hs q h1 (hk1 q h2))
        (fun q h => (hlv q h).trans (congrFun hlv1 q)) ((hcs .rbx rfl).trans hbx1) ((hcs .r14 rfl).trans h141)
        ((hcs .rbp rfl).trans hbp1)⟩⟩)

end

end X86.Pilot.NewCall0CSteps38
