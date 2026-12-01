module

public import X86.Pilot.GrindCheck
public import X86.Pilot.SpongeModel
public meta import X86.Code.F.Grind_check_b736ba0a
public meta import X86.Sym

/-!
# `Transcript::grind_check`: the contract a caller chains

`GrindCheck.Post` lets the whole transcript change. A caller that reads the proof record's pointer (328), the opening
offset (344) or `checked` (352) afterwards needs them kept, and the transcript kept at zero bits: `Post2`, proved over
`GrindCheck`'s walks and steps (`early2` and `finish2` are `early` and `finish` with the two facts added). `grind_spec`
turns it into the model's step: the nonce absorbed with tag 4 and duplexed, the first two lanes held (`nonceSt`).
-/

namespace X86.Pilot.RVGrind

open X86 X86.Sym X86.Model.Keccak X86.Model.Sponge X86.Code.F.Grind_check_b736ba0a X86.Pilot.GrindCheck
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes tbl)
open X86.Pilot.Duplex (selfOf nOf inp)
open X86.Pilot.SpongeModel (spongeOf)

@[expose] public section

/-- `Sponge::absorb_nonce`'s sponge: the nonce absorbed with tag 4, the state duplexed, its first two lanes held. -/
def nonceSt (s : Sponge) (n0 n1 : BitVec 64) : Sponge :=
  ⟨keccakF1600 (duplexIn (absorb s n0 n1 4)), [],
    some ((lane (keccakF1600 (duplexIn (absorb s n0 n1 4))) 0).toBitVec,
      (lane (keccakF1600 (duplexIn (absorb s n0 n1 4))) 1).toBitVec)⟩

/-- The transcript's bytes 328..336 and 344..360: the proof record's pointer, the opening offset, `checked`. -/
def PK (m : MachineData) (d : DataMem) : Prop :=
  ∀ i, (328 ≤ i ∧ i < 336 ∨ 344 ≤ i ∧ i < 360) →
    d.get? (selfOf m + BitVec.ofNat 64 i) = m.dmem.get? (selfOf m + BitVec.ofNat 64 i)

/-- `Post`, the transcript kept at zero bits, and `PK`. -/
def Post2 (m m' : MachineData) : Prop := Post m m' ∧ (bitsOf m = 0 → m'.dmem = m.dmem) ∧ PK m m'.dmem

section
variable [XHostV]

def Ret2 (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post2 m st.data

/-- `early`, with `Post2`. -/
theorem early2 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => Ret2 m st ∨ At13 k m st) ⟨m, Host.addrOf k⟩ := by
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have p0 := hpre.pNw
  have sF := hpre.sF
  have pS := hpre.pS
  have pF := hpre.pF
  have hsp := hpre.sp
  unfold NoWrap at s0 f0 p0
  unfold Apart at sF pS pF
  have hF : (F m).toNat = (rspOf m).toNat - 1000 := by
    unfold F
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
  have hR : Fr m + BitVec.ofNat 64 32 = rspOf m := by
    unfold Fr; rw [← add_ofNat_add]; exact BitVec.sub_add_cancel _ _
  have hR8 : Fr m + BitVec.ofNat 64 40 = rspOf m + 8#64 := by
    rw [← hR, BitVec.add_assoc]
    exact congrArg _ (by decide)
  have hmFr : Mapped m.dmem (Fr m) 40 := hpre.fMap.shift (by omega)
  have hnFr : NoWrap (Fr m) 40 := hpre.fNw.shift (by omega) (by omega)
  have hFr : (Fr m).toNat = (F m).toNat + 968 := by unfold Fr; rw [toNat_add_ofNat _ _ (by omega)]
  have hsFr : Apart (selfOf m) 360 (Fr m) 40 := by unfold Apart; omega
  have hsP : Apart (selfOf m) 360 (proofOf m) 24 := by unfold Apart; omega
  have hFrP : Apart (Fr m) 40 (proofOf m) 24 := by unfold Apart; omega
  let EA := Env.ofMachine m [(selfOf m, 360), (Fr m, 40), (proofOf m, 24)] (fun _ => 0) 0
  have hwf : EA.WF := Env.wf_of ⟨⟨hpre.sMap, hpre.sNw⟩, ⟨hmFr, hnFr⟩, ⟨hpre.pMap, hpre.pNw⟩, trivial⟩
    (by simp [EA, hsFr, hsP, hFrP])
  have hm : Match EA SA m := by
    have h0 : Match EA (init [360, 40, 24] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 32)]) m :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
        hR.symm.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show (Sym.load 0 328 8).eval EA = EA.base 2 + BitVec.ofInt 64 0
    rw [show (Sym.load 0 328 8).eval EA = word m.dmem (selfOf m + BitVec.ofNat 64 328) from
      load_eq (r := 0) rfl hpre.sMap (by decide), Env.base_eq (b := proofOf m) (n := 24) rfl]
    exact (BitVec.add_zero _).symm
  have hbits : (SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rsi) (.reg .rsi)) (.lit 0)).eval EA =
      decide (bitsOf m = 0) := bits_test _
  have hlen' : CmpOp.apply .ult .W64 ((Sym.load 0 336 8).eval EA) ((Sym.load 2 16 8).eval EA) =
      decide ((offOf m).toNat < lenOf m) := by
    rw [show (Sym.load 0 336 8).eval EA = offOf m from load_eq (r := 0) rfl hpre.sMap (by decide),
      show (Sym.load 2 16 8).eval EA = word m.dmem (proofOf m + BitVec.ofNat 64 16) from
        load_eq (r := 2) rfl hpre.pMap (by decide)]
    simp only [CmpOp.apply, low_W64, BitVec.ult]
    rfl
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hax0, hsp0⟩, hcs0⟩, hmem0⟩, hax1⟩, hsp1⟩, hcs1⟩, hww1⟩, hr1⟩, h14⟩, hdx⟩, hcx⟩, hsp2⟩, hk5⟩,
    hs16⟩, hs24⟩, hs32⟩, hww2⟩, hr2⟩ := hok
  have hret : (Sym.load 1 32 8).eval EA = word m.dmem (rspOf m) := by
    rw [← hR]; exact load_eq (r := 1) rfl hmFr (by decide)
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st ⟨hm', hc, hpc⟩ => .done _ (.inl ?_),
    fun st ⟨hm', hc, hpc⟩ => .done _ (.inl ?_), fun st ⟨hm', hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
  · have h0 : decide (bitsOf m = 0) = true := hbits ▸ hc.1
    simp only [decide_eq_true_eq] at h0
    have hd : st.data.dmem = m.dmem := Match.dmem_eq hm' hwf hmem0
    have hpc' : st.pc = Int64.ofBitVec ((Sym.load 1 32 8).eval EA) := hpc
    refine ⟨by rw [hpc', hret]; rfl, (hm'.regs .rsp _ hsp0).trans ((eval_ptr rfl 40).trans hR8),
      ⟨?_, fun h => absurd h0 h, fun p _ => by rw [hd], hm'.calleeSaved hcs0, hd ▸ Kept.refl _, hm'.df⟩,
      fun _ => hd, fun i _ => by rw [hd]⟩
    rw [hm'.regs .rax _ hax0]
    unfold res
    simp only [h0, ↓reduceIte]
    rfl
  · have h0 : decide ((offOf m).toNat < lenOf m) = false := by
      have h : (!(CmpOp.apply .ult .W64 ((Sym.load 0 336 8).eval EA) ((Sym.load 2 16 8).eval EA))) = _ := hc.1
      rw [hlen'] at h
      simpa using h
    have h1 : decide (bitsOf m = 0) = false := hbits ▸ (hc.2.1)
    simp only [decide_eq_false_iff_not] at h0 h1
    have hpc' : st.pc = Int64.ofBitVec ((Sym.load 1 32 8).eval EA) := hpc
    have hf := hm'.sameOutside_range hwf hww1 (r := 1) (sz := 40) (lo := 8) (hi := 32) rfl (hnFr.mono (by omega))
      (by decide)
    refine ⟨by rw [hpc', hret]; rfl, (hm'.regs .rsp _ hsp1).trans ((eval_ptr rfl 40).trans hR8),
      ⟨?_, fun _ h => absurd h h0, hf.mono fun p h => .inr ?_, hm'.calleeSaved hcs1, hm'.kept hwf, hm'.df⟩,
      fun h => absurd h h1, fun i hi => hf _ fun h => ?_⟩
    · rw [hm'.regs .rax _ hax1]
      unfold res
      simp only [h1, show lenOf m ≤ (offOf m).toNat by omega, ↓reduceIte]
      rfl
    · unfold Fr at h
      rw [← add_ofNat_add] at h
      exact h.widen (by omega) (hpre.fNw.mono (by omega)) (by omega)
    · unfold Fr at h
      rw [← add_ofNat_add] at h
      revert h
      range_omega
  · have h0 : decide ((offOf m).toNat < lenOf m) = true := by
      have h : (!(CmpOp.apply .ult .W64 ((Sym.load 0 336 8).eval EA) ((Sym.load 2 16 8).eval EA))) = _ := hc.1
      rw [hlen'] at h
      simpa using h
    have h1 : decide (bitsOf m = 0) = false := hbits ▸ (hc.2.1)
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h0 h1
    have hw : ∀ o, o + 8 ≤ 40 → word st.data.dmem (Fr m + BitVec.ofNat 64 o) = (loadSym wA.S2.mem 1 o 8).eval EA :=
      fun o ho => hm'.word hwf (r := 1) (by rw [hr2]; rfl) rfl ho
    have hf := hm'.sameOutside_range hwf hww2 (r := 1) (sz := 40) (lo := 8) (hi := 32) rfl (hnFr.mono (by omega))
      (by decide)
    refine ⟨hpc, h1, h0, (hm'.regs .rsp _ hsp2).trans (eval_ptr rfl 8),
      (hm'.regs .r14 _ h14).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), ?_, ?_, ?_, fun q hq => ?_, ?_, ?_,
      ?_, hf, hm'.kept hwf, hm'.df⟩
    · exact hm'.regs .rsi _ wA_rsi
    · exact (hm'.regs .rdx _ hdx).trans (load_eq (r := 0) rfl hpre.sMap (by decide))
    · exact (hm'.regs .rcx _ hcx).trans (load_eq (r := 0) rfl hpre.sMap (by decide))
    · exact hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk5 q hq))
    · rw [hw 16 (by decide), hs16]; rfl
    · rw [hw 24 (by decide), hs24]; rfl
    · rw [hw 32 (by decide), hs32, ← hR]
      exact load_eq (r := 1) rfl hmFr (by decide)

/-- `PK` through `absorb`. -/
theorem pk_abs {k : Nat} {m : MachineData} (hpre : Pre m) {st1 st2 : MachineState} (h : AtAbs k m st1)
    (hQ : SpongeAbsorb.Post st1.data st2.data) : PK m st2.data.dmem := by
  obtain ⟨hFr, hF⟩ := fr_nat hpre
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have sF := hpre.sF
  have hsp := hpre.sp
  unfold NoWrap at s0 f0
  unfold Apart at sF
  have hs1 : selfOf st1.data = selfOf m := h.rdi
  have hFA : SpongeAbsorb.F st1.data = F m := by
    unfold SpongeAbsorb.F
    rw [h.rsp]
    unfold Fr
    exact BitVec.add_sub_cancel _ _
  have hfA := hQ.2.2.1
  rw [hs1, hFA] at hfA
  intro i hi
  rw [hfA _ fun h => by revert h; range_omega, h.frame _ fun h => by unfold Fr at h; revert h; range_omega]

/-- `absStep`, with `PK`. -/
theorem absStep2 (hab : Spec (Labels.label absL) SpongeAbsorb.Pre SpongeAbsorb.Post) {k : Nat} {m : MachineData}
    (hpre : Pre m) (st1 : MachineState) (h : AtAbs k m st1) {R : MachineState → Prop}
    (cont : ∀ st2, AtB k m st2 → PK m st2.data.dmem → Eventually (stepX) R st2) : Eventually (stepX) R st1 :=
  call_leaf (env := Env.ofMachine st1.data [] (fun _ => 0) 0) (k := k) (i := 24) ⟨h.pc, h.ret⟩ hab (absPre hpre h)
    fun st2 hpc2 hsp2 hQ => cont st2 (atB_of hpre h hpc2 hsp2 hQ) (pk_abs hpre h hQ)

/-- `PK` through `duplex`. -/
theorem pk_dup {k : Nat} {m : MachineData} (hpre : Pre m) {st2 st3 st4 : MachineState} (hpk : PK m st2.data.dmem)
    (hd : AtDup k m st2 st3) (hQ : Duplex.Post st3.data st4.data) : PK m st4.data.dmem := by
  obtain ⟨hFr, hF⟩ := fr_nat hpre
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have sF := hpre.sF
  have hsp := hpre.sp
  unfold NoWrap at s0 f0
  unfold Apart at sF
  have hs3 : selfOf st3.data = selfOf m := hd.rdi
  have hfD := hQ.2.2.1
  rw [hs3, dupF hd] at hfD
  intro i hi
  rw [hfD _ fun h => by revert h; range_omega, hd.frame _ fun h => by unfold Fr at h; revert h; range_omega]
  exact hpk i hi

/-- `dupStep`, with `PK`. -/
theorem dupStep2 (hdx : Spec (Labels.label dupL) Duplex.Pre Duplex.Post) {k : Nat} {m : MachineData} (hpre : Pre m)
    {st2 : MachineState} (h : AtB k m st2) (hpk : PK m st2.data.dmem) (st3 : MachineState) (hd : AtDup k m st2 st3) :
    Eventually (stepX) (fun st4 => AtRet k m st4 ∧ PK m st4.data.dmem) st3 :=
  call_leaf (env := Env.ofMachine st3.data [] (fun _ => 0) 0) (k := k) (i := 26) ⟨hd.pc, hd.ret⟩ hdx
    (dupPre hpre h hd) fun _ hpc4 hsp4 hQ => .done _ ⟨atRet_of hpre h hd hpc4 hsp4 hQ, pk_dup hpre hpk hd hQ⟩

/-- `finish`, with `Post2`. -/
theorem finish2 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st4 : MachineState)
    (h : AtRet k m st4) (hpk : PK m st4.data.dmem) : Eventually (stepX) (Ret2 m) st4 := by
  obtain ⟨hFr, hF⟩ := fr_nat hpre
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have sF := hpre.sF
  have hsp := hpre.sp
  have hb := hpre.bits
  unfold NoWrap at s0 f0
  unfold Apart at sF
  have hnFr : NoWrap (Fr m) 40 := hpre.fNw.shift (o := 968) (by omega) (by omega)
  have hmFr : Mapped st4.data.dmem (Fr m) 40 := (hpre.fMap.shift (o := 968) (by omega)).of_kept h.kptm
  have hsFr : Apart (selfOf m) 360 (Fr m) 40 := by unfold Apart; omega
  have hR : Fr m + BitVec.ofNat 64 32 = rspOf m := by
    unfold Fr; rw [← add_ofNat_add]; exact BitVec.sub_add_cancel _ _
  have hR8 : Fr m + BitVec.ofNat 64 40 = rspOf m + 8#64 := by
    rw [← hR, BitVec.add_assoc]
    exact congrArg _ (by decide)
  let EC := Env.ofMachine st4.data [(selfOf m, 360), (Fr m, 40)] (fun _ => 0) 0
  have hwf : EC.WF := Env.wf_of ⟨⟨hpre.sMap.of_kept h.kptm, hpre.sNw⟩, ⟨hmFr, hnFr⟩, trivial⟩ (by simp [EC, hsFr])
  have hm : Match EC SB st4.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.r14.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      h.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hL0 : ∀ o, o + 8 ≤ 360 → (Sym.load 0 o 8).eval EC = word st4.data.dmem (selfOf m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl (hpre.sMap.of_kept h.kptm) ho
  have hL1 : ∀ o, o + 8 ≤ 40 → (Sym.load 1 o 8).eval EC = word st4.data.dmem (Fr m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 1) rfl hmFr ho
  have hchk : CmpOp.apply .eq .W8 ((Sym.load 0 352 1).eval EC) (BitVec.ofNat 64 1) = checkedOf m := by
    rw [eval_load1 (r := 0) rfl 352, h.chk]
    exact byte_test _ (UInt8.toNat_lt _)
  have h40 : (Sym.load 0 40 8).eval EC = (lane (K m) 2).toBitVec := (hL0 40 (by decide)).trans (h.lanes 2 (by decide))
  have hok := wC_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hax0, hax1⟩, hall⟩ := hok
  have facts : ∀ S ∈ [wC.S0, wC.S1], ∀ st5 : MachineState, Match EC S st5.data →
      st5.pc = Int64.ofBitVec ((Sym.load 1 32 8).eval EC) →
      st5.pc = retOf m ∧ rspOf st5.data = rspOf m + 8#64 ∧
      (∀ j < 25, word st5.data.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j)) = (lane (K m) j).toBitVec) ∧
      word st5.data.dmem (selfOf m + BitVec.ofNat 64 8) = (lane (K m) 0).toBitVec ∧
      word st5.data.dmem (selfOf m + BitVec.ofNat 64 16) = (lane (K m) 1).toBitVec ∧
      word st5.data.dmem (selfOf m) = 1 ∧ word st5.data.dmem (selfOf m + BitVec.ofNat 64 320) = 0 ∧
      word st5.data.dmem (selfOf m + BitVec.ofNat 64 336) = offOf m + 1 ∧
      SameOutside m.dmem st5.data.dmem (fun p => InRange (selfOf m) 360 p ∨ InRange (F m) 1000 p) ∧
      Saved m st5.data ∧ PK m st5.data.dmem := by
    intro S hS st5 hm5 hpc5
    have hf := List.all_eq_true.mp hall S hS
    simp only [Bool.and_eq_true, beq_iff_eq] at hf
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsp5, hbx5⟩, h145⟩, hk45⟩, hw0⟩, hw8⟩, hw16⟩, hww⟩, hr5⟩ := hf
    have hw : ∀ o, o + 8 ≤ 360 → word st5.data.dmem (selfOf m + BitVec.ofNat 64 o) = (loadSym S.mem 0 o 8).eval EC :=
      fun o ho => hm5.word hwf (r := 0) (by rw [hr5]; rfl) rfl ho
    have hf5 := hm5.sameOutside_range hwf hww (r := 0) (sz := 360) (lo := 0) (hi := 24) rfl (hpre.sNw.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at hf5
    have hkeep : ∀ o, 24 ≤ o → o + 8 ≤ 360 →
        word st5.data.dmem (selfOf m + BitVec.ofNat 64 o) = word st4.data.dmem (selfOf m + BitVec.ofNat 64 o) :=
      fun o h1 h2 => hf5.word fun i hi => by range_omega
    refine ⟨by rw [hpc5, hL1 32 (by decide), h.retS]; rfl, (hm5.regs .rsp _ hsp5).trans ((eval_ptr rfl 40).trans hR8),
      fun j hj => (hkeep _ (by omega) (by omega)).trans (h.lanes j hj), ?_, ?_, ?_,
      (hkeep 320 (by decide) (by decide)).trans h.cnt, (hkeep 336 (by decide) (by decide)).trans h.off, ?_,
      ⟨?_, h.kptm.trans (hm5.kept hwf), hm5.df.trans h.df⟩, fun i hi => ?_⟩
    · rw [hw 8 (by decide), hw8, hL0 24 (by decide)]; exact h.lanes 0 (by decide)
    · rw [hw 16 (by decide), hw16, hL0 32 (by decide)]; exact h.lanes 1 (by decide)
    · rw [show selfOf m = selfOf m + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm, hw 0 (by decide), hw0]; rfl
    · refine (h.frame.trans hf5).mono fun p hp => ?_
      rcases hp with hp | hp
      · exact hp
      · exact .inl (hp.mono (by omega))
    · intro r hr
      have hcases : r = .rbx ∨ r = .r14 ∨ r ∈ kept4 := by cases r <;> simp_all [calleeSaved, kept4]
      rcases hcases with rfl | rfl | hq
      · rw [hm5.regs .rbx _ hbx5, hL1 16 (by decide)]; exact h.rbxS
      · rw [hm5.regs .r14 _ h145, hL1 24 (by decide)]; exact h.r14S
      · exact (hm5.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk45 r hq))).trans (h.kept r hq)
    · rw [hf5 _ fun h => by revert h; range_omega]
      exact hpk i hi
  refine walk_then hp wC hwf (by walk_ret) h.pc hm ⟨fun st5 ⟨hm5, hc, hpc5⟩ => .done _ ?_,
    fun st5 ⟨hm5, hc, hpc5⟩ => .done _ ?_, trivial⟩
  · obtain ⟨hpcR, hspR, hl, h8, h16, h0, h320, h336, hfr, hsv, hpk5⟩ := facts wC.S0 (by simp) st5 hm5 hpc5
    have hc' : (!(CmpOp.apply .eq .W8 ((Sym.load 0 352 1).eval EC) (BitVec.ofNat 64 1))) = true := hc.1
    rw [hchk] at hc'
    refine ⟨hpcR, hspR, ⟨?_, fun _ _ => ⟨hl, h8, h16, h0, h320, h336⟩, hfr, hsv⟩, fun h0 => absurd h0 h.bits, hpk5⟩
    rw [hm5.regs .rax _ hax0]
    unfold res
    simp only [h.bits, show ¬lenOf m ≤ (offOf m).toNat by have := h.lt; omega, ↓reduceIte]
    simp only [Bool.not_eq_true'] at hc'
    simp only [hc', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rfl
  · obtain ⟨hpcR, hspR, hl, h8, h16, h0, h320, h336, hfr, hsv, hpk5⟩ := facts wC.S1 (by simp) st5 hm5 hpc5
    have hc' : (!(CmpOp.apply .eq .W8 ((Sym.load 0 352 1).eval EC) (BitVec.ofNat 64 1))) = false := hc.1
    rw [hchk] at hc'
    simp only [Bool.not_eq_false'] at hc'
    refine ⟨hpcR, hspR, ⟨?_, fun _ _ => ⟨hl, h8, h16, h0, h320, h336⟩, hfr, hsv⟩, fun h0 => absurd h0 h.bits, hpk5⟩
    rw [hm5.regs .rax _ hax1, resS_eval EC h40]
    have hrbx : EC.regs .rbx = UnOp.apply .trunc .W32 (m.regs.get64 .rsi) := h.rbx
    rw [hrbx]
    have hz := bzhi_ok (lane (K m) 2).toBitVec (m.regs.get64 .rsi) hb
    unfold res grindOk
    simp only [h.bits, show ¬lenOf m ≤ (offOf m).toNat by have := h.lt; omega, ↓reduceIte, hc', Bool.true_and]
    unfold bitsOf at hz ⊢
    by_cases hg : (if (m.regs.get64 .rsi).toNat % 2 ^ 32 < 64 then
        (lane (K m) 2).toBitVec.toNat % 2 ^ ((m.regs.get64 .rsi).toNat % 2 ^ 32) = 0
        else (lane (K m) 2).toBitVec.toNat = 0)
    · simp only [hz.mpr hg, ↓reduceIte]
      split <;> simp_all
    · have hne : ¬BinOp.apply .bzhi .W64 (lane (K m) 2).toBitVec (UnOp.apply .trunc .W32 (m.regs.get64 .rsi)) = 0 :=
        fun h => hg (hz.mp h)
      simp only [hne, ↓reduceIte]
      split <;> simp_all

/-- **The contract a caller chains**: `Post`, the transcript kept at zero bits, and `PK`. -/
theorem spec2 {k : Nat} (hp : Placed code k) (hab : Spec (Labels.label absL) SpongeAbsorb.Pre SpongeAbsorb.Post)
    (hdx : Spec (Labels.label dupL) Duplex.Pre Duplex.Post) : Spec (Host.addrOf k) Pre Post2 := by
  intro m hpre
  refine Eventually.bind (early2 hp hpre) fun st h => ?_
  rcases h with h | hA
  · exact .done _ h
  · exact toAbs hp hpre st hA fun st1 h1 => absStep2 hab hpre st1 h1 fun st2 h2 hpk2 =>
      toDup hp hpre st2 h2 fun st3 h3 =>
        Eventually.bind (dupStep2 hdx hpre h2 hpk2 st3 h3) fun st4 h4 => finish2 hp hpre st4 h4.1 h4.2

end

/-- A mapped word equal to one has an odd first byte. -/
theorem byte_odd_of_word {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) (h : word d a = 1) :
    ((d.get? a).getD 0).toNat % 2 = 1 := by
  rw [word_eq hm] at h
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, Nat.ofBytes, List.foldr_cons, List.foldr_nil, BitVec.add_zero] at h'
  rw [show (1 : BitVec 64).toNat = 1 from rfl] at h'
  omega

/-- `absorb_nonce`'s duplex input over the machine is the model's. -/
theorem kIn_eq (m : MachineData) (hn4 : nOf m ≤ 4) :
    kIn m = duplexIn (absorb (spongeOf m.dmem (selfOf m)) (n0Of m) (n1Of m) 4) := by
  have hlen : (spongeOf m.dmem (selfOf m)).pending.length = nOf m := SpongeModel.len_pending _ _
  unfold kIn
  by_cases hn : nOf m < 4
  · simp only [hn, ↓reduceIte]
    have hA : absorb (spongeOf m.dmem (selfOf m)) (n0Of m) (n1Of m) 4 = { spongeOf m.dmem (selfOf m) with
        pending := (spongeOf m.dmem (selfOf m)).pending ++ [(n0Of m, n1Of m, 4)] } := by
      simp only [absorb, hlen, show ¬nOf m = 4 by omega, ↓reduceIte]
    rw [hA]
    unfold SpongeAbsorb.inpAbs duplexIn
    refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
    have hj := j.isLt
    unfold SpongeAbsorb.inWAbs inLane
    by_cases h16 : j.val < 16
    · simp only [h16, ↓reduceIte]
      by_cases hlt : j.val / 4 < nOf m
      · rw [List.getElem?_append_left (by rw [hlen]; exact hlt)]
        simp only [hlt, ↓reduceIte, spongeOf, List.getElem?_map]
        unfold nOf at hlt
        simp only [List.getElem?_range hlt, Option.map_some]
        rfl
      · rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
        by_cases heq : j.val / 4 = nOf m
        · simp only [heq, Nat.sub_self, Nat.lt_irrefl, ↓reduceIte, List.getElem?_cons_zero]
        · simp only [hlt, heq, ↓reduceIte]
          rw [List.getElem?_eq_none (by simp only [List.length_singleton]; omega)]
    · simp only [h16, ↓reduceIte, spongeOf, SpongeModel.lane_ofFn _ hj, UInt64.toBitVec_ofBitVec]
  · have hn' : nOf m = 4 := by omega
    simp only [hn, ↓reduceIte]
    have hA : absorb (spongeOf m.dmem (selfOf m)) (n0Of m) (n1Of m) 4 =
        ⟨keccakF1600 (duplexIn (spongeOf m.dmem (selfOf m))), [(n0Of m, n1Of m, 4)],
          (spongeOf m.dmem (selfOf m)).ground⟩ := by
      simp only [absorb, duplex, hlen, hn', ↓reduceIte, List.nil_append]
    rw [hA]
    unfold SpongeAbsorb.inpAbs4
    rw [duplexIn]
    refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
    have hj := j.isLt
    unfold SpongeAbsorb.inWAbs4 inLane
    by_cases h16 : j.val < 16
    · simp only [h16, ↓reduceIte]
      by_cases h4 : j.val / 4 < 1
      · simp only [↓reduceIte, show j.val / 4 = 0 by omega, List.getElem?_cons_zero, Nat.zero_lt_one]
      · simp only [h4, ↓reduceIte]
        rw [List.getElem?_eq_none (by simp only [List.length_singleton]; omega)]
    · simp only [h16, ↓reduceIte, SpongeModel.inp_eq]

/-- **`grind_check`'s contract is the model's step**: with `bits > 0` and the stream not exhausted, the sponge is
`nonceSt` of the old one at the next scalar, the ground word one. -/
theorem grind_spec [XHostV] {m m' : MachineData} (hpre : Pre m) (hq : Post2 m m') (hb : bitsOf m ≠ 0)
    (hl : (offOf m).toNat < lenOf m) :
    spongeOf m'.dmem (selfOf m) = nonceSt (spongeOf m.dmem (selfOf m)) (n0Of m) (n1Of m) ∧
      word m'.dmem (selfOf m) = 1 ∧ word m'.dmem (selfOf m + BitVec.ofNat 64 336) = offOf m + 1 := by
  obtain ⟨⟨-, hok, -, hsv⟩, -, -⟩ := hq
  obtain ⟨hl25, h8, h16, h0, h320, h336⟩ := hok hb hl
  have hK : K m = keccakF1600 (duplexIn (absorb (spongeOf m.dmem (selfOf m)) (n0Of m) (n1Of m) 4)) := by
    unfold K; rw [kIn_eq m hpre.n4]
  have hk8 : Mapped m'.dmem (selfOf m) 8 := (hpre.sMap.mono (n' := 8) (by decide)).of_kept hsv.2.1
  have hodd := byte_odd_of_word hk8 h0
  refine ⟨Sponge.ext ?_ ?_ ?_, h0, h336⟩
  · show _ = keccakF1600 (duplexIn (absorb (spongeOf m.dmem (selfOf m)) (n0Of m) (n1Of m) 4))
    rw [← hK]
    refine Vector.ext fun j hj => ?_
    simp only [spongeOf, Vector.getElem_ofFn]
    rw [hl25 j hj]
    simp [lane, hj]
  · show List.map _ (List.range (word m'.dmem (selfOf m + BitVec.ofNat 64 320)).toNat) = []
    rw [h320]
    rfl
  · show (if ((m'.dmem.get? (selfOf m)).getD 0).toNat % 2 = 1 then _ else none) = _
    simp only [hodd, ↓reduceIte]
    rw [h8, h16]
    unfold nonceSt
    rw [← hK]

end

end X86.Pilot.RVGrind
