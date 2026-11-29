module

public import X86.Pilot.NC4Steps2
public import X86.Pilot.Memcpy

/-!
# `skip::sums`' pool task (`New_call_4`): an item's output

From the fold's end through `memcpy` of the accumulator to 6752 (`cstep`) and `memcpy` of that copy to `out[i]`
(`dstep`) to the next item's head or the exit (`nstep`), and the exit's pops and return (`exit`).
-/

namespace X86.Pilot.NC4Steps3

open X86.Sym X86.Cfg X86.Code.F.New_call_4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
  X86.Pilot.NC4Steps2
open X86.Pilot.EndRun (mapped_sub)

@[expose] public section

theorem mul5184 (i : Nat) : BitVec.ofNat 64 i * 5184#64 = BitVec.ofNat 64 (5184 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_comm]

theorem succ64 {i : Nat} (h : i + 1 < 2 ^ 64) : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    show (1 : BitVec 64).toNat = 1 from rfl]

theorem slot0 {m : MachineData} (hpre : Pre m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) :
    (slotA m i).toNat = (outS m).toNat + 5184 * (i - sOf m) := by
  have := slot_nat hpre (o := 0) h1 h2 (by decide)
  rwa [BitVec.add_zero, Nat.add_zero] at this

theorem slot_le {m : MachineData} {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) :
    5184 * (i - sOf m) + 5184 ≤ oN m := by
  unfold oN; rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)

/-- `Fx` through writes below the aligned area missing the constants, or in the slots. -/
theorem fx_keepO {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hF : Fx m st) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ p, X p → (Lo m p ∧ Cs m p) ∨ InRange (outS m) (oN m) p)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) : Fx m st' := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := gp hpre
  have o0 := hpre.oNw
  have oK := hpre.oK
  rw [NoWrap] at o0
  rw [Apart] at oK
  have hc : ∀ o, (o = 32 ∨ (80 ≤ o ∧ o + 8 ≤ 104)) → fw m st'.data.dmem o = fw m st.data.dmem o := fun o ho =>
    fw_keep hpre hf (by omega) fun p hp => by
      rcases hX p hp with ⟨hl, hc⟩ | hs
      · unfold Cs at hc; omega
      · rw [inRange_iff (by omega)] at hs; omega
  refine ⟨hrbp.trans hF.rbp, hF.cf.keep hf (fun p hp i hi h => ?_) hdf hk, (hc 32 (by omega)).trans hF.c32,
    (hc 80 (by omega)).trans hF.c80, (hc 88 (by omega)).trans hF.c88, (hc 96 (by omega)).trans hF.c96⟩
  have hp8 : p.1 + 8 ≤ 56 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
  have ha : (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (SA m).toNat + p.1 + i := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  rcases hX _ h with ⟨hl, -⟩ | hs
  · unfold Lo at hl; omega
  · rw [inRange_iff (by omega), ha] at hs; omega

section
variable [Host]

/-- **The fold's end**: the accumulator copied to 6752. -/
theorem cstep {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {c : Cf}
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hA : A495 k c m i st) :
    Eventually (step1 Host.exe) (A507 k c m i) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hA.it
  have hle := Nat.le_of_lt hI.lt
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmT : Mapped st.data.dmem (T0 m) 93896 := hpre.kMap.of_kept hk
  rw [NoWrap] at hnF hnS
  pre_facts hpre
  let E := Env.ofMachine st.data [(F m, 92032), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 507)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SC st.data := by match_auto using [SC, fr] [hI.rsp, hI.fx.rbp]
  ok_split wC_ok with hc hbx hdi hsi hdx h13 h14 h15 hkp hww hrg
  unfold kp at hkp
  walk_leaves hp wC hwf hA.pc hm [] as st1 hm1 hc1 hpc1
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww rfl (by decide)
  have hk1 := hm1.kept hwf
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp := by reg_auto [hI.fx.rbp]
  have hF1 := fx_keep hpre hI.fx hf1 (fun p hp => ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) p hp⟩)
    hrbp1 hm1.df hk1
  have hD1 := dn_keep hpre hle hI.dn hf1 (limF_lo g1 (by decide))
  have hA1 := acc_keep hpre hA.acc hf1 fun p ⟨q, hq, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; simp only at h2; omega
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := by reg_auto []
  have hdst : Memcpy.dst st1.data = F m + BitVec.ofNat 64 6752 := by unfold Memcpy.dst reg; reg_auto []
  have hsrc : Memcpy.src st1.data = F m + BitVec.ofNat 64 1568 := by unfold Memcpy.src reg; reg_auto []
  have hlen : Memcpy.len st1.data = 5184 := by
    unfold Memcpy.len reg; rw [reg_of hm1 hdx]; rfl
  have hzone : Memcpy.zone st1.data = F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40 := by
    unfold Memcpy.zone; rw [hsp1]
  have hdf1 : st1.data.df = false := hm1.df.trans (hI.fx.cf.df.trans hpre.df)
  have hP : Memcpy.Pre st1.data := by
    have hz := zoneP hpre
    pre_auto hk1 [hdst, hsrc, hlen, hzone, hsp1]
    all_goals first
      | exact (mapped_sub hmT (by rw [NoWrap]; omega) (by rw [hz]; omega) (by rw [hz]; omega)).of_kept hk1
      | (rw [NoWrap, hz]; omega)
      | (rw [Apart, hz, f_add hpre (by decide)]; omega)
      | (rw [Apart, f_add hpre (by decide), f_add hpre (by decide)]; omega)
      | (rw [f_add hpre (by decide)]; omega)
  have hX : ∀ p, InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) p ∨ InRange (Memcpy.zone st1.data) 40 p →
      Lo m p ∧ Cs m p := fun p h => callX hpre (a := 6752) (n := 5184) (by decide) (by decide)
    (by rwa [hdst, hlen, hzone] at h)
  refine CallFrame.step (env := E) hF1.cf hpc1 hmc hP (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩)
    (ws_avoid hpre fun p hp => (hX p hp).1) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  have hF2 := fx_keep hpre hF1 hq.2.2.1 hX (hcs2 .rbp rfl) (hcf2.df.trans hF1.cf.df.symm) hq.2.2.2.2.1
  have hS : Mapped st1.data.dmem (Memcpy.src st1.data) (Memcpy.len st1.data) := by
    rw [hsrc, hlen]; mapped_auto hk1
  have hD : Mapped st2.data.dmem (Memcpy.dst st1.data) (Memcpy.len st1.data) := by
    rw [hdst, hlen]; mapped_auto (hk1.trans hq.2.2.2.2.1)
  have hmF1 := hmF.of_kept hk1
  refine ⟨hpc2, ⟨hI.ge, hI.lt, by rw [rsp_back hsp1 hsp2], by rw [hcs2 .r12 rfl]; reg_auto [hI.r12], hF2,
    dn_keep hpre hle hD1 hq.2.2.1 fun p h => (hX p h).1⟩, ?_, by rw [hcs2 .r13 rfl]; reg_auto [],
    ?_, by rw [hcs2 .r15 rfl]; reg_auto [hA.r14], fun w hw => ?_⟩
  · rw [hcs2 .rbx rfl, reg_of hm1 hbx]
    show BinOp.apply .add .W64 (E.load 0 88 8) (BinOp.apply .mul .W64 ((Sym.reg .rbx).eval E)
      ((Sym.lit 5184).eval E)) = _
    rw [load_eq rfl hmF (by decide), show (Sym.reg .rbx).eval E = _ from hA.rbx]
    rw [show word st.data.dmem (F m + BitVec.ofNat 64 88) = outB m from hI.fx.c88]
    rfl
  · rw [hcs2 .r14 rfl, reg_of hm1 h14]
    show BinOp.apply .add .W64 ((Sym.reg .rbx).eval E) ((Sym.lit 1).eval E) = _
    rw [show (Sym.reg .rbx).eval E = _ from hA.rbx]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  · have h0 := word_of_bytesOf hq.1 hS hD (o := 8 * w) (by rw [hlen]; omega)
    rw [hdst, hsrc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at h0
    exact h0.trans (hA1 w hw)

/-- **Back from the first copy**: the copy into `out[i]`, item `i` done. -/
theorem dstep {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {c : Cf}
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hA : A507 k c m i st) :
    Eventually (step1 Host.exe) (A513 k c m i) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hA.it
  have hle := Nat.le_of_lt hI.lt
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmT : Mapped st.data.dmem (T0 m) 93896 := hpre.kMap.of_kept hk
  have hmO : Mapped st.data.dmem (outS m) (oN m) := hpre.oMap.of_kept hk
  rw [NoWrap] at hnF hnS
  pre_facts hpre
  have oK := hpre.oK
  rw [Apart] at oK
  have hge := hI.ge
  have hs0 := slot0 hpre hI.ge hI.lt
  have hsl := slot_le hI.ge hI.lt
  let E := Env.ofMachine st.data [(F m, 92032), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 513)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SD st.data := by match_auto using [SD, fr] [hI.rsp, hI.fx.rbp]
  ok_split wD_ok with hc hbx hdi hsi hdx h14 hkp hww hrg
  unfold kp at hkp
  walk_leaves hp wD hwf hA.pc hm [] as st1 hm1 hc1 hpc1
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww rfl (by decide)
  have hk1 := hm1.kept hwf
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp := by reg_auto [hI.fx.rbp]
  have hF1 := fx_keep hpre hI.fx hf1 (fun p hp => ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) p hp⟩)
    hrbp1 hm1.df hk1
  have hD1 := dn_keep hpre hle hI.dn hf1 (limF_lo g1 (by decide))
  have hcp1 : ∀ w < 648, fw m st1.data.dmem (6752 + 8 * w) = outV c m i w := fun w hw =>
    (fw_keep hpre hf1 (by omega) fun p ⟨q, hq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; simp only at h2; omega).trans (hA.cp w hw)
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := by reg_auto []
  have hdst : Memcpy.dst st1.data = slotA m i := by
    unfold Memcpy.dst reg
    rw [reg_of hm1 hdi, show (Sym.reg .rbx).eval E = _ from hA.rbx, mul5184]; rfl
  have hsrc : Memcpy.src st1.data = F m + BitVec.ofNat 64 6752 := by unfold Memcpy.src reg; reg_auto []
  have hlen : Memcpy.len st1.data = 5184 := by
    unfold Memcpy.len reg; rw [reg_of hm1 hdx]; rfl
  have hzone : Memcpy.zone st1.data = F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40 := by
    unfold Memcpy.zone; rw [hsp1]
  have hdf1 : st1.data.df = false := hm1.df.trans (hI.fx.cf.df.trans hpre.df)
  have hz := zoneP hpre
  have hP : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdf1⟩
    all_goals simp -failIfUnchanged only [hdst, hsrc, hlen, hzone]
    · exact (mapped_sub hmO (by rw [NoWrap]; omega) (by omega) (by omega)).of_kept hk1
    · rw [NoWrap]; omega
    · mapped_auto hk1
    · rw [NoWrap, f_add hpre (by decide)]; omega
    · rw [Apart, f_add hpre (by decide)]; omega
    · exact (mapped_sub hmT (by rw [NoWrap]; omega) (by rw [hz]; omega) (by rw [hz]; omega)).of_kept hk1
    · rw [NoWrap, hz]; omega
    · rw [Apart, hz]; omega
    · rw [Apart, hz, f_add hpre (by decide)]; omega
    · rw [hsp1, f_add hpre (by decide)]; omega
  have hX : ∀ p, InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) p ∨ InRange (Memcpy.zone st1.data) 40 p →
      InRange (slotA m i) 5184 p ∨ Lo m p ∧ Cs m p := fun p h => by
    rw [hdst, hlen, hzone] at h
    rcases h with h | h
    · exact .inl h
    · rw [inRange_iff (by rw [hz]; omega), hz] at h
      unfold Lo Cs
      exact .inr ⟨by omega, by omega⟩
  have hXs : ∀ p, InRange (slotA m i) 5184 p → InRange (outS m) (oN m) p := fun p h => by
    rw [inRange_iff (by omega), hs0] at h
    rw [inRange_iff (by omega)]
    omega
  refine CallFrame.step (env := E) hF1.cf hpc1 hmc hP (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩)
    (fun p hp j hj h => ?_) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · rcases hX _ h with h | h
    · have := hXs _ h
      have hp8 : p.1 + 8 ≤ 56 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega)] at this
      omega
    · exact ws_avoid hpre (X := Lo m) (fun _ h => h) p hp j hj h.1
  have hF2 := fx_keepO hpre hF1 hq.2.2.1 (fun p h => (hX p h).elim (fun h => .inr (hXs p h)) .inl) (hcs2 .rbp rfl)
    (hcf2.df.trans hF1.cf.df.symm) hq.2.2.2.2.1
  have hS : Mapped st1.data.dmem (Memcpy.src st1.data) (Memcpy.len st1.data) := by
    rw [hsrc, hlen]; mapped_auto hk1
  have hD : Mapped st2.data.dmem (Memcpy.dst st1.data) (Memcpy.len st1.data) :=
    (hP.dMap).of_kept hq.2.2.2.2.1
  refine ⟨hpc2, hI.ge, hI.lt, by rw [rsp_back hsp1 hsp2], by rw [hcs2 .r12 rfl]; reg_auto [hI.r12], hF2,
    ⟨fun i' h1 h2 w hw => ?_, ?_⟩, ?_, by rw [hcs2 .r13 rfl]; reg_auto [hA.r13],
    ?_, by rw [hcs2 .r15 rfl]; reg_auto [hA.r15]⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | rfl
    · rw [← hD1.done i' h1 h2 w hw]
      refine hq.2.2.1.word fun j hj h => ?_
      have hn := slot_nat hpre (o := 8 * w) h1 (by omega) (by omega)
      have hsl' := slot_le h1 (show i' < eOf m by omega)
      rw [hdst, hlen, hzone] at h
      rcases h with h | h
      · rw [inRange_iff (by omega), hs0, toNat_add_ofNat _ _ (by omega), hn] at h
        omega
      · rw [inRange_iff (by rw [hz]; omega), hz, toNat_add_ofNat _ _ (by omega), hn] at h
        omega
    · have h0 := word_of_bytesOf hq.1 hS hD (o := 8 * w) (by rw [hlen]; omega)
      rw [hdst, hsrc, BitVec.add_assoc, ← BitVec.ofNat_add] at h0
      exact h0.trans (hcp1 w hw)
  · refine (hD1.frame.trans hq.2.2.1).mono fun p h => ?_
    have hm1' : 5184 * (i - sOf m) + 5184 = 5184 * (i + 1 - sOf m) := by
      rw [show i + 1 - sOf m = (i - sOf m) + 1 by omega, Nat.mul_succ]
    unfold Wr
    rcases h with h | h
    · rcases h with h | h
      · rw [inRange_iff (by omega)] at h
        exact .inl (by rw [inRange_iff (by omega)]; omega)
      · exact .inr h
    · rw [hdst, hlen, hzone] at h
      rcases h with h | h
      · rw [inRange_iff (by omega), hs0] at h
        exact .inl (by rw [inRange_iff (by omega)]; omega)
      · rw [inRange_iff (by rw [hz]; omega), hz] at h
        exact .inr (by rw [inRange_iff (by omega)]; omega)
  · rw [hcs2 .rbx rfl, reg_of hm1 hbx, show (Sym.reg .r14).eval E = _ from hA.r14]
    have e1 : (m.regs.get64 .rdx).toNat < 2 ^ 64 := (m.regs.get64 .rdx).isLt
    have e2 := hI.lt
    unfold eOf at e2
    exact succ64 (by omega)
  · rw [hcs2 .r14 rfl, reg_of hm1 h14, show (Sym.load 0 80 8).eval E = E.load 0 80 8 from rfl,
      load_eq rfl hmF (by decide)]
    exact hI.fx.c80

/-- **Back from the second copy**: the next item's head, or the exit. -/
theorem nstep {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hA : A513 k c m i st) : Eventually (step1 Host.exe) (fun st' => H32 k c m (i + 1) st' ∨ X516 k c m st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hk := hA.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  pre_facts hpre
  let E := Env.ofMachine st.data [(F m, 92032), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SN st.data := by match_auto using [SN, fr] [hA.rsp, hA.fx.rbp]
  ok_split wN_ok with f0 kp0 ww0 rg0
  unfold kp at kp0
  unfold frOk at f0
  ok_split f0 with hsp hbp
  have hl96 : E.load 0 96 8 = m.regs.get64 .rdx := (load_eq rfl hmF (by decide)).trans hA.fx.c96
  have heb : (m.regs.get64 .rdx).toNat < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hlt := hA.lt
  have hge := hA.ge
  have hcom : ∀ st' : MachineState, Match E wN.S0 st'.data → Fx m st' ∧ Dn c m (i + 1) st'.data.dmem := by
    intro st' hm'
    have hf1 := frW hm' hwf ww0 rfl (by decide)
    have hrbp1 : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp := by reg_auto [hA.fx.rbp]
    exact ⟨fx_keep hpre hA.fx hf1 (fun p hp => ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) p hp⟩)
      hrbp1 hm'.df (hm'.kept hwf), dn_keep hpre (by omega) hA.dn hf1 (limF_lo g1 (by decide))⟩
  walk_leaves hp wN hwf hA.pc hm []
  all_goals obtain ⟨hF1, hD1⟩ := hcom st' hm'
  · have hne : i + 1 ≠ eOf m := by unfold eOf; leaf_nat hc [hA.rbx, hl96]
    exact .done _ (.inl ⟨hpc', ⟨by omega, by omega, by reg_auto [hA.rsp], by reg_auto [hA.r12], hF1, hD1⟩,
      by reg_auto [hA.rbx], by reg_auto [hA.r13], by reg_auto [hA.r14], by reg_auto [hA.r15]⟩)
  · have hlt' : i < (m.regs.get64 .rdx).toNat := hlt
    have he : i + 1 = eOf m := by unfold eOf; leaf_nat hc [hA.rbx, hl96]
    exact .done _ (.inr ⟨hpc', by reg_auto [hA.rsp], hF1.rbp, hF1.cf, he ▸ hD1⟩)

/-- **The exit**: the pops and the return, every item done. -/
theorem exit {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hX : X516 k c m st) : Eventually (step1 Host.exe) (Ret c m) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hk := hX.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  pre_facts hpre
  let E := Env.ofMachine st.data [(F m, 92032), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SX st.data := by match_auto using [SX, fr] [hX.rsp, hX.rbp]
  ok_split wX_ok with ex ww0 rg0
  unfold exitOk at ex
  ok_split ex with hsp hpop
  walk_leaves hp wX hwf hX.pc hm []
  have hf1 := frW hm' hwf ww0 rfl (by decide)
  have hcf := hX.cf.keep hf1 (fun _ _ _ _ ⟨q, hq, _⟩ => by simp at hq) hm'.df (hm'.kept hwf)
  refine .done _ ⟨exit_ret (r := 1) rfl hmS (o := 48) (by decide) (hX.cf.word_at (by simp [ws])) hpc',
    exit_rsp hm' rfl hsp (k := 56) (by rw [← sa48 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
    fun i h1 h2 w hw => ?_, hX.dn.frame.trans hf1 |>.mono fun p h => h.elim id fun ⟨q, hq, _⟩ => by simp at hq,
    exit_saved hm' rfl hmS hpop (fun p hp => ?_) (fun q hq hn => ?_), hcf.kept, hcf.df⟩
  · rw [← hX.dn.done i h1 h2 w hw]
    exact hf1.word fun _ _ ⟨q, hq, _⟩ => by simp at hq
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩
    · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩
    · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩
    · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩
    · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩
    · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pops]) hn

end

end

end X86.Pilot.NC4Steps3
