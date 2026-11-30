module

public import X86.Pilot.NewCall0CSteps34
public import X86.Pilot.NewCall0CW1833
import all X86.Pilot.NewCall0CW1833
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the ring switch's challenges (1840, 1846, 1852)

`s1840`: past `replay_keccak` an error to 1790, else the stream offset to R12 and `grind_check(13)`; `s1846`: an
error to 1790, else `skip_samples(16)`; `s1852`: the batching `sample`.
-/

namespace X86.Pilot.NewCall0CSteps35

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1833 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CSteps12
  X86.Pilot.NewCall0CSteps17

@[expose] public section

variable [AllocModel] [XHost]

/-- The frame with R13 the transcript. -/
theorem mT13 {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem} {st : MachineState} (hB : CB m i d0 st)
    (h13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1232) (ret : BitVec 64) :
    Match (Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) ret)
      ((init [3392] [(.r13, .ptr 0 1232), (.rsp, .ptr 0 16)]).withAlign 0 4) st.data := by
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  have h0 : Match (Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) ret)
      (init [3392] [(.r13, .ptr 0 1232), (.rsp, .ptr 0 16)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h13.trans (eval_ptr rfl 1232).symm, hB.rsp.trans (eval_ptr rfl 16).symm,
      trivial⟩ trivial trivial trivial
  exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])

omit [AllocModel] [XHost] in
theorem t336 {m : MachineData} [AllocModel] : T m + BitVec.ofNat 64 336 = R m + BitVec.ofNat 64 1568 := by
  unfold T
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **An error past the bus**, no write: 1790. -/
theorem x1790_of {k : Nat} {m : MachineData} {i : Nat} {d0 : DataMem} {st st1 : MachineState} (hB : CB m i d0 st)
    {r : List E × WS} {v : WS} (h : TQ m i d0 r v st) (hn : tq6 m i v = none) (hpc : st1.pc = Host.addrOf (k + 1790))
    (he : st1.data.dmem = st.data.dmem) (hdf : st1.data.df = st.data.df) (hsp : rspOf st1.data = SP m)
    (hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14) : X1790 k m i d0 st1 :=
  ⟨hpc, cb_dmem hB he hdf hsp, nr_tq h hn, by rw [he, hbx]; exact h.hs.blk, by rw [he]; exact h.hs.hb,
    by rw [he, hbx]; exact h.hs.ap, ⟨_, h.vf.toVH.same he hbx⟩, by rw [he, h14]; exact h.r14, by rw [he]; exact h.w56⟩

/-- **Past `replay_keccak`** (1840 to 1790 or 1846). -/
theorem s1840 {k : Nat} (hp : Placed code k)
    (hgr : Spec (Labels.label X86.Code.F.Grind_check.sym) GrindCheck.PreImg RVGrind.Post2) : S1840 k := by
  intro m hpre hc i d0 _ st h0 hX
  obtain ⟨g0, -, g2, g3, -, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1846)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1840c st.data := mS hpre hX.cb _
  have hmR := (mapR hpre hX.cb.cf.kept).1
  obtain ⟨r, v, x, hTQ, hx, h15, hok, her⟩ := hX.tq
  ok_split w1840c_ok with kp0 sp0 mem0 rg0 kp1 si1 di1 r121 sp1 ra1 rg1 ww1
  walk_open hp w1840c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · have h := hc1.1
    change (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615))) = true at h
    rw [Bool.not_eq_true'] at h
    have hax := neM h
    have hn : tq2 m i v = none := by
      cases e : tq2 m i v with
      | none => rfl
      | some y => exact absurd (hok y e).1 hax
    exact .done _ (.inl (x1790_of hX.cb hTQ (tq2_none hn) hpc1 (hm1.dmem_eq hwf mem0) hm1.df
      ((reg_of hm1 sp0).trans (eval_ptr rfl 16)) (reg_all hm1 kp0 (q := .rbx) (by simp))
      (reg_all hm1 kp0 (q := .r14) (by simp))))
  · have h := hc1.1
    change (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615))) = false at h
    rw [Bool.not_eq_false'] at h
    have hax := eqM h
    obtain ⟨y, hy⟩ : ∃ y, tq2 m i v = some y := by
      cases e : tq2 m i v with
      | none => exact absurd hax (her e)
      | some y => exact ⟨y, rfl⟩
    have hT := (hok y hy).2
    have e3 : tq3 m i v = gr (cIn m i).z 13 y := by
      unfold tq3
      rw [hy]
      rfl
    have hoff : word st.data.dmem (R m + BitVec.ofNat 64 1568) = BitVec.ofNat 64 y.2.1 := by
      rw [← t336]
      exact hT.off
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp1 (q := .rbx) (by simp)
    have h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 := reg_all hm1 kp1 (q := .r14) (by simp)
    have hbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp := reg_all hm1 kp1 (q := .rbp) (by simp)
    exact gr_call hgr hpre hc h0 hX.cb hT (lim := [(0, 8, 16)]) (by decide) (frR hm1 hwf ww1 (r := 0) rfl (by decide))
      (hm1.kept hwf) hm1.df ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) ((reg_of hm1 di1).trans (eval_ptr rfl 1232))
      ((reg_of hm1 si1).trans rfl) (by decide) hpc1
      fun st2 hpc2 hB2 hcs hf2 _ hk2 hlv2 hok2 her2 => .done _ (.inr ⟨hpc2, hB2,
        (hcs .r13 rfl).trans ((reg_all hm1 kp1 (q := .r13) (by simp)).trans hX.r13),
        ⟨r, v, x, y, hTQ.keep hpre hX.cb hf2 (fun q hq => .inl (hq.elim
          (tqok_lim hpre (lim := [(0, 8, 16)]) (by decide)) (tqok_skw hpre))) hk2 hlv2 ((hcs .rbx rfl).trans hbx)
          ((hcs .r14 rfl).trans h14) ((hcs .rbp rfl).trans hbp), hx, hy,
          (hcs .r15 rfl).trans ((reg_all hm1 kp1 (q := .r15) (by simp)).trans h15),
          (hcs .r12 rfl).trans ((reg_of hm1 r121).trans ((load_eq (r := 0) rfl hmR (by decide)).trans hoff)),
          fun z hz => ⟨(hok2 z (e3 ▸ hz)).1, (hok2 z (e3 ▸ hz)).2.1⟩, fun hn => her2 (e3 ▸ hn)⟩⟩)

/-- **Past the ring switch's `grind_check`** (1846 to 1790 or 1852). -/
theorem s1846 {k : Nat} (hp : Placed code k)
    (hss : Spec (Labels.label X86.Code.F.Skip_samples.sym) SkipSamples.PreImg RVSkipS.Post2) : S1846 k := by
  intro m hpre hc i d0 _ st h0 hX
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1852)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1846c st.data := mS hpre hX.cb _
  obtain ⟨r, v, x, y, hTQ, hx, hy, h15, h12, hok, her⟩ := hX.tq
  ok_split w1846c_ok with kp0 sp0 mem0 rg0 kp1 si1 di1 r131 sp1 ra1 rg1 ww1
  walk_open hp w1846c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · have h := hc1.1
    change (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615))) = true at h
    rw [Bool.not_eq_true'] at h
    have hax := neM h
    have hn : tq3 m i v = none := by
      cases e : tq3 m i v with
      | none => rfl
      | some z => exact absurd (hok z e).1 hax
    exact .done _ (.inl (x1790_of hX.cb hTQ (tq3_none hn) hpc1 (hm1.dmem_eq hwf mem0) hm1.df
      ((reg_of hm1 sp0).trans (eval_ptr rfl 16)) (reg_all hm1 kp0 (q := .rbx) (by simp))
      (reg_all hm1 kp0 (q := .r14) (by simp))))
  · have h := hc1.1
    change (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615))) = false at h
    rw [Bool.not_eq_false'] at h
    have hax := eqM h
    obtain ⟨z, hz⟩ : ∃ z, tq3 m i v = some z := by
      cases e : tq3 m i v with
      | none => exact absurd hax (her e)
      | some z => exact ⟨z, rfl⟩
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp1 (q := .rbx) (by simp)
    have h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 := reg_all hm1 kp1 (q := .r14) (by simp)
    have hbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp := reg_all hm1 kp1 (q := .rbp) (by simp)
    exact ss_call hss hpre hc h0 hX.cb (hok z hz).2 (lim := [(0, 8, 16)]) (by decide)
      (frR hm1 hwf ww1 (r := 0) rfl (by decide)) (hm1.kept hwf) hm1.df ((reg_of hm1 sp1).trans (eval_ptr rfl 8))
      ((reg_of hm1 di1).trans (eval_ptr rfl 1232)) (c := 16) ((reg_of hm1 si1).trans rfl) (by decide) (by decide) hpc1
      fun st2 hpc2 hB2 hcs hf2 _ hk2 hlv2 hT2 => .done _ (.inr ⟨hpc2, hB2,
        (hcs .r13 rfl).trans ((reg_of hm1 r131).trans (eval_ptr rfl 1232)),
        ⟨r, v, x, y, _, hTQ.keep hpre hX.cb hf2 (fun q hq => .inl (hq.elim
          (tqok_lim hpre (lim := [(0, 8, 16)]) (by decide)) (tqok_skw hpre))) hk2 hlv2 ((hcs .rbx rfl).trans hbx)
          ((hcs .r14 rfl).trans h14) ((hcs .rbp rfl).trans hbp), hx, hy,
          (hcs .r15 rfl).trans ((reg_all hm1 kp1 (q := .r15) (by simp)).trans h15),
          (hcs .r12 rfl).trans ((reg_all hm1 kp1 (q := .r12) (by simp)).trans h12),
          by unfold tq4; rw [hz]; rfl, hT2⟩⟩)

/-- **The batching `sample`** (1852 to 1854). -/
theorem s1852 {k : Nat} (hp : Placed code k)
    (hsm : Spec (Labels.label X86.Code.F.Sample_2.sym) SpongeSample.PreImg SpongeSample.Post) : S1852 k := by
  intro m hpre hc i d0 _ st h0 hX
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1854)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1852c st.data := mT13 hpre hX.cb hX.r13 _
  obtain ⟨r, v, x, y, z, hTQ, hx, hy, h15, h12, hz, hT⟩ := hX.tq
  ok_split w1852c_ok with kp0 di0 r130 sp0 ra0 rg0 ww0
  walk_open hp w1852c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
  have h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 := reg_all hm1 kp0 (q := .r14) (by simp)
  have hbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp := reg_all hm1 kp0 (q := .rbp) (by simp)
  exact smp_call hsm hpre hc h0 hX.cb hT (lim := [(0, 8, 16)]) (by decide) (frR hm1 hwf ww0 (r := 0) rfl (by decide))
    (hm1.kept hwf) hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) ((reg_of hm1 di0).trans (eval_ptr rfl 1232)) hpc1
    fun st2 hpc2 hB2 hcs hf2 _ hk2 hlv2 hT2 _ => .done _ ⟨hpc2, hB2,
      (hcs .r13 rfl).trans ((reg_of hm1 r130).trans (eval_ptr rfl 1232)),
      ⟨r, v, x, y, _, hTQ.keep hpre hX.cb hf2 (fun q hq => .inl (hq.elim
        (tqok_lim hpre (lim := [(0, 8, 16)]) (by decide)) (tqok_skw hpre))) hk2 hlv2 ((hcs .rbx rfl).trans hbx)
        ((hcs .r14 rfl).trans h14) ((hcs .rbp rfl).trans hbp), hx, hy,
        (hcs .r15 rfl).trans ((reg_all hm1 kp0 (q := .r15) (by simp)).trans h15),
        (hcs .r12 rfl).trans ((reg_all hm1 kp0 (q := .r12) (by simp)).trans h12),
        by unfold tq5; rw [hz]; rfl, hT2⟩⟩

end

end X86.Pilot.NewCall0CSteps35
