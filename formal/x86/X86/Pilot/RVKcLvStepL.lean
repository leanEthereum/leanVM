module

public import X86.Pilot.RVKcLvDefs
public import X86.Pilot.RVKcStepL
public meta import X86.Code.F.Keccak_replay_keccak_72c08093
public meta import X86.Sym

/-!
# `keccak::replay_keccak` with the registry kept: the segments' scalar, a layer's first half

`s54Lv`, `s76Lv`, `s80Lv`, `s85Lv`, `s89Lv`: `RVKc`'s steps carrying `Lv`. `replay_sumcheck`'s contract is
`ReplayScLv.PostLv`: with no challenges (RCX zero) it keeps the registry (`lvRs`).
-/

namespace X86.Pilot.RVKc

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf)
open X86.Pilot.RVKcWalks X86.Code.F.Keccak_replay_keccak_72c08093
open X86.Pilot.RVKcLv

@[expose] public section

variable [AllocModel] [XHostV]

/-- **Back from the segments' scalar**, the registry carried. -/
theorem s54Lv {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hsh : ShOk m) {x : TS}
    {st : MachineState} (hN : BackN k m 54 (nextScalar (zOf m) x) (body (pOf m) (depOf m)) (RB m) st)
    (hlv : Lv m st.data.dmem) :
    Eventually stepX (fun st' => RetLv m st' ∨ (Hd k m (depOf m) st' ∧ Lv m st'.data.dmem)) st := by
  have hwf := E1_wf hpre hN.b 0
  obtain ⟨r12, r14, r15, rbp, r13⟩ := hN.regs
  have hm : Match (E1 m st.data 0) S54 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hN.b.rsp.trans (eval_ptr rfl 8).symm, r13.trans (eval_ptr rfl 8).symm, trivial⟩
      trivial trivial trivial
  ok_split w54_ok with asp a12 a13 akp amem bret bax
  have htag := tag_eval hpre hN.b 0
  refine walk_then hp w54 hwf (by walk_ret) hN.pc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have hc := hc'.1
    dsimp only at hc
    rw [htag] at hc
    obtain ⟨y, hy⟩ : ∃ y, nextScalar (zOf m) x = .ok y := by
      cases h : nextScalar (zOf m) x with
      | ok y => exact ⟨y, rfl⟩
      | error e => rw [(hN.err e h).1] at hc; exact absurd hc (by decide)
    obtain ⟨-, hMy, hgy⟩ := hN.ok y hy
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf amem
    have hcs : ∀ q ∈ [Reg64.rbx, .rbp, .r14, .r15], reg st'.data q = reg st.data q := fun q hq => reg_all hm' akp hq
    refine ⟨⟨Nat.pos_of_ne_zero hpre.dep, Nat.le_refl _, y, hpc', ⟨(hcs .rbx (by simp)).trans hN.b.rbx,
      (reg_of hm' asp).trans (eval_ptr rfl 8), by rw [hd]; exact hN.b.words, hm'.df.trans hN.b.df,
      by rw [hd]; exact hN.b.fr, by rw [hd]; exact hN.b.ko⟩, by rw [hN.run, hy]; rfl, ?_, by rw [hd]; exact hMy,
      by rw [hd]; exact hgy⟩, hlv.eq hd⟩
    refine rl_entry hsh ((reg_of hm' a12).trans ?_) ((reg_of hm' a13).trans r15)
      ((hcs .r14 (by simp)).trans r14) ((hcs .r15 (by simp)).trans r15)
    show BinOp.apply .add .W64 _ (BinOp.apply .sub .W64 (reg st.data .r12) (reg st.data .rbp)) = _
    rw [r12, rbp]
    rfl
  · have hc := hc'.1
    dsimp only at hc
    rw [htag] at hc
    obtain ⟨e, he⟩ : ∃ e, nextScalar (zOf m) x = .error e := by
      cases h : nextScalar (zOf m) x with
      | ok y => rw [(hN.ok y h).1] at hc; exact absurd hc (by decide)
      | error e => exact ⟨e, rfl⟩
    have hrun : runOf m = .error e := by rw [hN.run, he]; rfl
    refine ⟨exitRet hpre hN.b hm' bret hpc' ?_ (fun y hy => by rw [hrun] at hy; cases hy),
      lv_ret hpre hN.b hm' bret hlv⟩
    rw [hrun, show reg st'.data .rax = _ from reg_of hm' bax, E1_load hpre hN.b 0 (by decide), (hN.err e he).2]
    rfl

/-- **From the loop's head**, the registry carried: `skip_scalars(PRODUCT_BITS)`. -/
theorem s76Lv {k : Nat} (hp : Placed code k) (hss : Spec (Labels.label sscL) SkipScalars.Pre SkipScalars.Post)
    {m : MachineData} (hpre : Pre m) {n : Nat} {x : TS} {st : MachineState}
    (hA : At k m 76 x (body (pOf m) (n + 1)) (RL m (n + 1)) st) (hlv : Lv m st.data.dmem) :
    Eventually stepX (fun st' => Back k m 80 (skipScalars (zOf m) 47 x) (KL m n (ly2 (pOf m))) (RL m (n + 1)) true st'
      ∧ Lv m st'.data.dmem) st := by
  have hwf := E1_wf hpre hA.b (Host.addrOf (k + 80)).toBitVec
  have hm := E1_match hA.b (Host.addrOf (k + 80)).toBitVec
  ok_split w76_ok with hcall hkp hsi
  refine walk_then hp w76 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨hf1, hk1, hdi1, hsp1, hdf1⟩ := callFacts hpre hA.b hm1 hcall
  have hM1 := hA.mem.slot hpre hf1 hk1
  have hg1 : X86.word st1.data.dmem (selfOf m) = 0 := by
    rw [hf1.word fun i hi h => self_notW hpre (by omega) (by omega) (slot_W hpre h)]
    exact hA.gnd
  have hcs : ∀ q ∈ allCs, reg st1.data q = reg st.data q := fun q hq => reg_all hm1 hkp hq
  have hc : SkipScalars.cntOf st1.data = 47 := by
    unfold SkipScalars.cntOf
    rw [show st1.data.regs.get64 .rsi = _ from reg_of hm1 hsi]
    rfl
  refine call_leaf hpc1 hss (sscPre hpre hM1 hg1 hdi1 hsp1 (hdf1.trans (hA.b.df.trans hpre.stk.df)))
    fun st2 hpc2 hsp2 hq => .done _ ⟨?_, hlv.call hpre hf1 (lvSsc hpre hdi1 hsp1 hq)⟩
  obtain ⟨hax, hok, hg2, hxc, hsv⟩ := sscStep hpre hM1 hdi1 hsp1 hc hq
  refine ⟨hpc2, ptb_call hpre hA.b hf1 hk1 hsp1 hdf1 (hcs .rbx (by simp [allCs])) hxc hsv hsp2, ?_, hax,
    fun e he => skip_ne he, hA.regs.call hcs hsv, fun y hy => ⟨hok y hy, fun _ => hg2⟩⟩
  rw [hA.run]
  show (((skipScalars _ 47 x).bind (ly2 _)).bind (layers _ n)).bind (tl0 _) = _
  rw [bind_assoc, bind_assoc]
  rfl

/-- **Back from `skip_scalars(PRODUCT_BITS)`**, the registry carried: `grind_check(3)`. -/
theorem s80Lv {k : Nat} (hp : Placed code k) (hgr : Spec (Labels.label grL) GrindCheck.Pre RVGrind.Post2)
    {m : MachineData} (hpre : Pre m) {n : Nat} {r : Res} {st : MachineState}
    (hB : Back k m 80 r (KL m n (ly2 (pOf m))) (RL m (n + 1)) true st) (hlv : Lv m st.data.dmem) :
    Eventually stepX (fun st' => RetLv m st' ∨ ∃ y, r = .ok y ∧
      Back k m 85 (grindCheck (zOf m) 3 y) (KL m n (ly3 (pOf m))) (RL m (n + 1)) false st' ∧
        Lv m st'.data.dmem) st := by
  have hwf := E1_wf hpre hB.b (Host.addrOf (k + 85)).toBitVec
  have hm := E1_match hB.b (Host.addrOf (k + 85)).toBitVec
  have hok := w80_ok
  simp only [errCall, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hret, hkax⟩, hcall⟩, hkp⟩, hsi⟩ := hok
  refine walk_then hp w80 hwf (by walk_ret) hB.pc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl
    ⟨errLeaf hpre hB hm' hret hkax hpc' hc'.1, lv_ret hpre hB.b hm' hret hlv⟩), fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    trivial⟩
  obtain ⟨y, hy⟩ := back_ok hB hc1.1
  obtain ⟨hMy, hgy⟩ := hB.ok y hy
  obtain ⟨hf1, hk1, hdi1, hsp1, hdf1⟩ := callFacts hpre hB.b hm1 hcall
  have hM1 := hMy.slot hpre hf1 hk1
  have hg1 : X86.word st1.data.dmem (selfOf m) = 0 := by
    rw [hf1.word fun i hi h => self_notW hpre (by omega) (by omega) (slot_W hpre h)]
    exact hgy rfl
  have hcs : ∀ q ∈ allCs, reg st1.data q = reg st.data q := fun q hq => reg_all hm1 hkp hq
  have hbits : GrindCheck.bitsOf st1.data = 3 := by
    unfold GrindCheck.bitsOf
    rw [show st1.data.regs.get64 .rsi = _ from reg_of hm1 hsi]
    rfl
  have hdf1' : st1.data.df = false := hdf1.trans (hB.b.df.trans hpre.stk.df)
  refine call_leaf hpc1 hgr (grindPre hpre hM1 hg1 hdi1 hsp1 hdf1' (by rw [hbits]; decide))
    fun st2 hpc2 hsp2 hq => .done _ (.inr ⟨y, hy, ?_, hlv.call hpre hf1 (lvGrind hpre hdi1 hsp1 hq)⟩)
  obtain ⟨hax, hok, hxc, hsv⟩ := grindStep hpre hM1 hg1 hdi1 hsp1 hdf1' hbits (by decide) hq
  refine ⟨hpc2, ptb_call hpre hB.b hf1 hk1 hsp1 hdf1 (hcs .rbx (by simp [allCs])) hxc hsv hsp2, ?_, hax,
    fun e he => grind_ne he, hB.regs.call hcs hsv, fun z hz => ⟨(hok z hz).1, fun h => absurd h (by decide)⟩⟩
  rw [hB.run, hy]
  show ((grindCheck _ (grindingBits 46) y).bind (ly3 _)).bind (fun x => (layers _ n x).bind (tl0 _)) = _
  rw [gb46, bind_assoc]
  rfl

/-- **Back from `grind_check(3)`**, the registry carried: `sample`. -/
theorem s85Lv {k : Nat} (hp : Placed code k) (hsm : Spec (Labels.label smL) SpongeSample.Pre SpongeSample.Post)
    {m : MachineData} (hpre : Pre m) {n : Nat} {r : Res} {st : MachineState}
    (hB : Back k m 85 r (KL m n (ly3 (pOf m))) (RL m (n + 1)) false st) (hlv : Lv m st.data.dmem) :
    Eventually stepX (fun st' => RetLv m st' ∨ ∃ y, r = .ok y ∧ At k m 89 ((sample y.1).1, y.2)
      (KL m n fun w => (replaySumcheck (pOf m).z 3 (pOf m).r1 w).bind (ly4 (pOf m))) (RL m (n + 1)) st' ∧
        Lv m st'.data.dmem) st := by
  have hwf := E1_wf hpre hB.b (Host.addrOf (k + 89)).toBitVec
  have hm := E1_match hB.b (Host.addrOf (k + 89)).toBitVec
  have hok := w85_ok
  simp only [errCall, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hret, hkax⟩, hcall⟩, hkp⟩ := hok
  refine walk_then hp w85 hwf (by walk_ret) hB.pc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl
    ⟨errLeaf hpre hB hm' hret hkax hpc' hc'.1, lv_ret hpre hB.b hm' hret hlv⟩), fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    trivial⟩
  obtain ⟨y, hy⟩ := back_ok hB hc1.1
  obtain ⟨hMy, -⟩ := hB.ok y hy
  obtain ⟨hf1, hk1, hdi1, hsp1, hdf1⟩ := callFacts hpre hB.b hm1 hcall
  have hM1 := hMy.slot hpre hf1 hk1
  have hcs : ∀ q ∈ allCs, reg st1.data q = reg st.data q := fun q hq => reg_all hm1 hkp hq
  have hdf1' : st1.data.df = false := hdf1.trans (hB.b.df.trans hpre.stk.df)
  refine call_leaf hpc1 hsm (smpPre hpre hM1 hdi1 hsp1 hdf1') fun st2 hpc2 hsp2 hq => .done _ (.inr ⟨y, hy, ?_,
    hlv.call hpre hf1 (lvSmp hpre hdi1 hsp1 hq)⟩)
  obtain ⟨hM2, hg2, hxc, hsv⟩ := smpStep hpre hM1 hdi1 hsp1 hdf1' hq
  exact ⟨hpc2, ptb_call hpre hB.b hf1 hk1 hsp1 hdf1 (hcs .rbx (by simp [allCs])) hxc hsv hsp2,
    by rw [hB.run, hy]; rfl, hB.regs.call hcs hsv, hM2, hg2⟩

/-- **After the grind's `sample`**, the registry carried: `replay_sumcheck(3, pack_bits + segment_bits)`. -/
theorem s89Lv {k : Nat} (hp : Placed code k) (hrs : Spec (Labels.label rsL) ReplaySc.Pre ReplayScLv.PostLv)
    {m : MachineData} (hpre : Pre m) {n : Nat} {x : TS} {st : MachineState}
    (hA : At k m 89 x (KL m n fun w => (replaySumcheck (pOf m).z 3 (pOf m).r1 w).bind (ly4 (pOf m)))
      (RL m (n + 1)) st) (hlv : Lv m st.data.dmem) :
    Eventually stepX (fun st' => Back k m 94 (replaySumcheck (zOf m) 3 (pOf m).r1 x) (KL m n (ly4 (pOf m)))
      (RL m (n + 1)) true st' ∧ Lv m st'.data.dmem) st := by
  have hwf := E1_wf hpre hA.b (Host.addrOf (k + 94)).toBitVec
  have hm := E1_match hA.b (Host.addrOf (k + 94)).toBitVec
  ok_split w89_ok with hcall hkp hsi hdx hcx
  refine walk_then hp w89 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨hf1, hk1, hdi1, hsp1, hdf1⟩ := callFacts hpre hA.b hm1 hcall
  have hM1 := hA.mem.slot hpre hf1 hk1
  have hg1 : X86.word st1.data.dmem (selfOf m) = 0 := by
    rw [hf1.word fun i hi h => self_notW hpre (by omega) (by omega) (slot_W hpre h)]
    exact hA.gnd
  have hcs : ∀ q ∈ allCs, reg st1.data q = reg st.data q := fun q hq => reg_all hm1 hkp hq
  have hc : ReplaySc.cntOf st1.data = 3 := by
    unfold ReplaySc.cntOf
    rw [show reg st1.data .rsi = _ from reg_of hm1 hsi]
    rfl
  have hR : ReplaySc.rndOf st1.data = (pOf m).r1 := by
    unfold ReplaySc.rndOf
    rw [show reg st1.data .rdx = _ from reg_of hm1 hdx,
      show (Sym.reg .r12).eval (E1 m st.data (Host.addrOf (k + 94)).toBitVec) = reg st.data .r12 from rfl,
      hA.regs.1, toNat_lit (r1_lt m)]
  have hcx1 : reg st1.data .rcx = 0 := reg_of hm1 hcx
  have hdf1' : st1.data.df = false := hdf1.trans (hA.b.df.trans hpre.stk.df)
  refine call_leaf hpc1 hrs (rsPre hpre hM1 hg1 hdi1 hsp1 hdf1' hcx1 (by rw [hc]; decide))
    fun st2 hpc2 hsp2 hq => .done _ ⟨?_, hlv.call hpre hf1 (lvRs hcx1 hq)⟩
  obtain ⟨hax, hok, hg2, hxc, hsv⟩ := rsStep hpre hM1 hdi1 hsp1 hcx1 hc hR hq.1
  refine ⟨hpc2, ptb_call hpre hA.b hf1 hk1 hsp1 hdf1 (hcs .rbx (by simp [allCs])) hxc hsv hsp2, ?_, hax,
    fun e he => rs_ne he, hA.regs.call hcs hsv, fun y hy => ⟨hok y hy, fun _ => hg2⟩⟩
  rw [hA.run]
  show ((replaySumcheck _ 3 _ x).bind (ly4 _)).bind (fun x => (layers _ n x).bind (tl0 _)) = _
  rw [bind_assoc]
  rfl

end

end X86.Pilot.RVKc
