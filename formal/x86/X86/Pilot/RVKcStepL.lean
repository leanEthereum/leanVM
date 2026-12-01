module

public import X86.Pilot.RVKcStepA
public import X86.Code.F.Skip_scalars_b37c0158
public import X86.Code.F.Sample_527dd245
public import X86.Code.F.Transcript_replay_sumcheck_d20929a6
public meta import X86.Code.F.Keccak_replay_keccak_72c08093
public meta import X86.Sym

/-!
# `keccak::replay_keccak`: the segments' scalar, a layer's first half

`s54`: `next_scalar`'s error returned, or the loop's head. A layer from the head (`n` layers left, `n'` after it):
`s76` `skip_scalars(PRODUCT_BITS)`, `s80` `grind_check(3)`, `s85` `sample`, `s89` `replay_sumcheck(3, pack_bits +
segment_bits)`. Each point's continuation is `KL m n' f`: the rest of the layer `f`, the layers left, the tail.
-/

namespace X86.Pilot.RVKc

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf)
open X86.Pilot.RVKcWalks X86.Code.F.Keccak_replay_keccak_72c08093

@[expose] public section

def sscL : Label := X86.Code.F.Skip_scalars_b37c0158.sym
def smL : Label := X86.Code.F.Sample_527dd245.sym
def rsL : Label := X86.Code.F.Transcript_replay_sumcheck_d20929a6.sym

/-- The rest of a layer `f`, then `n` layers, then the tail. -/
def KL (m : MachineData) (n : Nat) (f : TS → Res) (y : TS) : Res :=
  (f y).bind fun x => (layers (pOf m) n x).bind (tl0 (pOf m))

theorem RL.call {m : MachineData} {n : Nat} {st st1 st2 : MachineData} (h : RL m n st)
    (hcs : ∀ q ∈ allCs, reg st1 q = reg st q) (hsv : Saved st1 st2) : RL m n st2 :=
  ⟨(hsv.1 .r12 rfl).trans ((hcs .r12 (by simp [allCs])).trans h.1),
    (hsv.1 .r13 rfl).trans ((hcs .r13 (by simp [allCs])).trans h.2.1),
    (hsv.1 .r14 rfl).trans ((hcs .r14 (by simp [allCs])).trans h.2.2.1),
    (hsv.1 .r15 rfl).trans ((hcs .r15 (by simp [allCs])).trans h.2.2.2)⟩

theorem toNat_lit {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem r1_lt (m : MachineData) : (pOf m).r1 < 2 ^ 64 := Nat.mod_lt _ (by decide)

variable [AllocModel] [XHostV]

/-- **Back from the segments' scalar**: its error returned, or the loop's head. -/
theorem s54 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hsh : ShOk m) {x : TS}
    {st : MachineState} (hN : BackN k m 54 (nextScalar (zOf m) x) (body (pOf m) (depOf m)) (RB m) st) :
    Eventually stepX (fun st' => Ret m st' ∨ Hd k m (depOf m) st') st := by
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
    refine ⟨Nat.pos_of_ne_zero hpre.dep, Nat.le_refl _, y, hpc', ⟨(hcs .rbx (by simp)).trans hN.b.rbx,
      (reg_of hm' asp).trans (eval_ptr rfl 8), by rw [hd]; exact hN.b.words, hm'.df.trans hN.b.df,
      by rw [hd]; exact hN.b.fr, by rw [hd]; exact hN.b.ko⟩, by rw [hN.run, hy]; rfl, ?_, by rw [hd]; exact hMy,
      by rw [hd]; exact hgy⟩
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
    refine exitRet hpre hN.b hm' bret hpc' ?_ fun y hy => by rw [hrun] at hy; cases hy
    rw [hrun, show reg st'.data .rax = _ from reg_of hm' bax, E1_load hpre hN.b 0 (by decide), (hN.err e he).2]
    rfl

/-- **From the loop's head**: `skip_scalars(PRODUCT_BITS)`. -/
theorem s76 {k : Nat} (hp : Placed code k) (hss : Spec (Labels.label sscL) SkipScalars.Pre SkipScalars.Post)
    {m : MachineData} (hpre : Pre m) {n : Nat} {x : TS} {st : MachineState}
    (hA : At k m 76 x (body (pOf m) (n + 1)) (RL m (n + 1)) st) :
    Eventually stepX (Back k m 80 (skipScalars (zOf m) 47 x) (KL m n (ly2 (pOf m))) (RL m (n + 1)) true) st := by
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
    fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hax, hok, hg2, hxc, hsv⟩ := sscStep hpre hM1 hdi1 hsp1 hc hq
  refine ⟨hpc2, ptb_call hpre hA.b hf1 hk1 hsp1 hdf1 (hcs .rbx (by simp [allCs])) hxc hsv hsp2, ?_, hax,
    fun e he => skip_ne he, hA.regs.call hcs hsv, fun y hy => ⟨hok y hy, fun _ => hg2⟩⟩
  rw [hA.run]
  show (((skipScalars _ 47 x).bind (ly2 _)).bind (layers _ n)).bind (tl0 _) = _
  rw [bind_assoc, bind_assoc]
  rfl

/-- **Back from `skip_scalars(PRODUCT_BITS)`**: `grind_check(3)`. -/
theorem s80 {k : Nat} (hp : Placed code k) (hgr : Spec (Labels.label grL) GrindCheck.Pre RVGrind.Post2)
    {m : MachineData} (hpre : Pre m) {n : Nat} {r : Res} {st : MachineState}
    (hB : Back k m 80 r (KL m n (ly2 (pOf m))) (RL m (n + 1)) true st) :
    Eventually stepX (fun st' => Ret m st' ∨ ∃ y, r = .ok y ∧
      Back k m 85 (grindCheck (zOf m) 3 y) (KL m n (ly3 (pOf m))) (RL m (n + 1)) false st') st := by
  have hwf := E1_wf hpre hB.b (Host.addrOf (k + 85)).toBitVec
  have hm := E1_match hB.b (Host.addrOf (k + 85)).toBitVec
  have hok := w80_ok
  simp only [errCall, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hret, hkax⟩, hcall⟩, hkp⟩, hsi⟩ := hok
  refine walk_then hp w80 hwf (by walk_ret) hB.pc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl
    (errLeaf hpre hB hm' hret hkax hpc' hc'.1)), fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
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
    fun st2 hpc2 hsp2 hq => .done _ (.inr ⟨y, hy, ?_⟩)
  obtain ⟨hax, hok, hxc, hsv⟩ := grindStep hpre hM1 hg1 hdi1 hsp1 hdf1' hbits (by decide) hq
  refine ⟨hpc2, ptb_call hpre hB.b hf1 hk1 hsp1 hdf1 (hcs .rbx (by simp [allCs])) hxc hsv hsp2, ?_, hax,
    fun e he => grind_ne he, hB.regs.call hcs hsv, fun z hz => ⟨(hok z hz).1, fun h => absurd h (by decide)⟩⟩
  rw [hB.run, hy]
  show ((grindCheck _ (grindingBits 46) y).bind (ly3 _)).bind (fun x => (layers _ n x).bind (tl0 _)) = _
  rw [gb46, bind_assoc]
  rfl

/-- **Back from `grind_check(3)`**: `sample`. -/
theorem s85 {k : Nat} (hp : Placed code k) (hsm : Spec (Labels.label smL) SpongeSample.Pre SpongeSample.Post)
    {m : MachineData} (hpre : Pre m) {n : Nat} {r : Res} {st : MachineState}
    (hB : Back k m 85 r (KL m n (ly3 (pOf m))) (RL m (n + 1)) false st) :
    Eventually stepX (fun st' => Ret m st' ∨ ∃ y, r = .ok y ∧ At k m 89 ((sample y.1).1, y.2)
      (KL m n fun w => (replaySumcheck (pOf m).z 3 (pOf m).r1 w).bind (ly4 (pOf m))) (RL m (n + 1)) st') st := by
  have hwf := E1_wf hpre hB.b (Host.addrOf (k + 89)).toBitVec
  have hm := E1_match hB.b (Host.addrOf (k + 89)).toBitVec
  have hok := w85_ok
  simp only [errCall, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hret, hkax⟩, hcall⟩, hkp⟩ := hok
  refine walk_then hp w85 hwf (by walk_ret) hB.pc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl
    (errLeaf hpre hB hm' hret hkax hpc' hc'.1)), fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  obtain ⟨y, hy⟩ := back_ok hB hc1.1
  obtain ⟨hMy, -⟩ := hB.ok y hy
  obtain ⟨hf1, hk1, hdi1, hsp1, hdf1⟩ := callFacts hpre hB.b hm1 hcall
  have hM1 := hMy.slot hpre hf1 hk1
  have hcs : ∀ q ∈ allCs, reg st1.data q = reg st.data q := fun q hq => reg_all hm1 hkp hq
  have hdf1' : st1.data.df = false := hdf1.trans (hB.b.df.trans hpre.stk.df)
  refine call_leaf hpc1 hsm (smpPre hpre hM1 hdi1 hsp1 hdf1') fun st2 hpc2 hsp2 hq => .done _ (.inr ⟨y, hy, ?_⟩)
  obtain ⟨hM2, hg2, hxc, hsv⟩ := smpStep hpre hM1 hdi1 hsp1 hdf1' hq
  exact ⟨hpc2, ptb_call hpre hB.b hf1 hk1 hsp1 hdf1 (hcs .rbx (by simp [allCs])) hxc hsv hsp2,
    by rw [hB.run, hy]; rfl, hB.regs.call hcs hsv, hM2, hg2⟩

/-- **After the grind's `sample`**: `replay_sumcheck(3, pack_bits + segment_bits)`. -/
theorem s89 {k : Nat} (hp : Placed code k) (hrs : Spec (Labels.label rsL) ReplaySc.Pre ReplaySc.Post)
    {m : MachineData} (hpre : Pre m) {n : Nat} {x : TS} {st : MachineState}
    (hA : At k m 89 x (KL m n fun w => (replaySumcheck (pOf m).z 3 (pOf m).r1 w).bind (ly4 (pOf m)))
      (RL m (n + 1)) st) :
    Eventually stepX (Back k m 94 (replaySumcheck (zOf m) 3 (pOf m).r1 x) (KL m n (ly4 (pOf m))) (RL m (n + 1))
      true) st := by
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
    fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hax, hok, hg2, hxc, hsv⟩ := rsStep hpre hM1 hdi1 hsp1 hcx1 hc hR hq
  refine ⟨hpc2, ptb_call hpre hA.b hf1 hk1 hsp1 hdf1 (hcs .rbx (by simp [allCs])) hxc hsv hsp2, ?_, hax,
    fun e he => rs_ne he, hA.regs.call hcs hsv, fun y hy => ⟨hok y hy, fun _ => hg2⟩⟩
  rw [hA.run]
  show ((replaySumcheck _ 3 _ x).bind (ly4 _)).bind (fun x => (layers _ n x).bind (tl0 _)) = _
  rw [bind_assoc]
  rfl

end

end X86.Pilot.RVKc
