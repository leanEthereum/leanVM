module

public import X86.Pilot.RVKcStepL
public meta import X86.Code.F.Keccak_replay_keccak_72c08093
public meta import X86.Sym

/-!
# `keccak::replay_keccak`: a layer's second half

`s94` `replay_sumcheck(4, LOCAL_BITS)`, `s101` `skip_scalars(3)`, `s106` `sample` (the grind of zero bits is nothing),
`s110` the loop's test: the head again, or after the last layer the tail: with one segment its start (132), else
`replay_sumcheck(3, slot_bits)`.
-/

namespace X86.Pilot.RVKc

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf)
open X86.Pilot.RVKcWalks X86.Code.F.Keccak_replay_keccak_72c08093

@[expose] public section

theorem slot_lt : ∀ s < 25, log2Ceil (25 * s) < 64 := by decide +kernel

section
variable [Labels]

theorem cnt_eval (E : Env) : (SBool.not (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r13) (.lit 1)) (.lit 0))).eval E =
    !(CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (E.regs .r13) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) := rfl

end

theorem cnt_dec {n : Nat} (h : n + 1 < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 (n + 1)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 n := by
  rw [subN (by omega)]
  rfl

theorem cnt_zero {n : Nat} (h : n < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 0) = decide (n = 0) := by
  rw [eqN, toNat_lit h]
  rfl

variable [AllocModel] [XHostV]

/-- **Back from `replay_sumcheck(3, ..)`**: `replay_sumcheck(4, LOCAL_BITS)`. -/
theorem s94 {k : Nat} (hp : Placed code k) (hrs : Spec (Labels.label rsL) ReplaySc.Pre ReplaySc.Post)
    {m : MachineData} (hpre : Pre m) {n : Nat} {r : Res} {st : MachineState}
    (hB : Back k m 94 r (KL m n (ly4 (pOf m))) (RL m (n + 1)) true st) :
    Eventually stepX (fun st' => Ret m st' ∨ ∃ y, r = .ok y ∧
      Back k m 101 (replaySumcheck (zOf m) 4 11 y) (KL m n (ly5 (pOf m))) (RL m (n + 1)) true st') st := by
  have hwf := E1_wf hpre hB.b (Host.addrOf (k + 101)).toBitVec
  have hm := E1_match hB.b (Host.addrOf (k + 101)).toBitVec
  have hok := w94_ok
  simp only [errCall, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hret, hkax⟩, hcall⟩, hkp⟩, hsi⟩, hdx⟩, hcx⟩ := hok
  refine walk_then hp w94 hwf (by walk_ret) hB.pc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl
    (errLeaf hpre hB hm' hret hkax hpc' hc'.1)), fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  obtain ⟨y, hy⟩ := back_ok hB hc1.1
  obtain ⟨hMy, hgy⟩ := hB.ok y hy
  obtain ⟨hf1, hk1, hdi1, hsp1, hdf1⟩ := callFacts hpre hB.b hm1 hcall
  have hM1 := hMy.slot hpre hf1 hk1
  have hg1 : X86.word st1.data.dmem (selfOf m) = 0 := by
    rw [hf1.word fun i hi h => self_notW hpre (by omega) (by omega) (slot_W hpre h)]
    exact hgy rfl
  have hcs : ∀ q ∈ allCs, reg st1.data q = reg st.data q := fun q hq => reg_all hm1 hkp hq
  have hc : ReplaySc.cntOf st1.data = 4 := by
    unfold ReplaySc.cntOf; rw [show reg st1.data .rsi = _ from reg_of hm1 hsi]; rfl
  have hR : ReplaySc.rndOf st1.data = 11 := by
    unfold ReplaySc.rndOf; rw [show reg st1.data .rdx = _ from reg_of hm1 hdx]; rfl
  have hcx1 : reg st1.data .rcx = 0 := reg_of hm1 hcx
  have hdf1' : st1.data.df = false := hdf1.trans (hB.b.df.trans hpre.stk.df)
  refine call_leaf hpc1 hrs (rsPre hpre hM1 hg1 hdi1 hsp1 hdf1' hcx1 (by rw [hc]; decide))
    fun st2 hpc2 hsp2 hq => .done _ (.inr ⟨y, hy, ?_⟩)
  obtain ⟨hax, hok, hg2, hxc, hsv⟩ := rsStep hpre hM1 hdi1 hsp1 hcx1 hc hR hq
  refine ⟨hpc2, ptb_call hpre hB.b hf1 hk1 hsp1 hdf1 (hcs .rbx (by simp [allCs])) hxc hsv hsp2, ?_, hax,
    fun e he => rs_ne he, hB.regs.call hcs hsv, fun z hz => ⟨hok z hz, fun _ => hg2⟩⟩
  rw [hB.run, hy]
  show ((replaySumcheck _ 4 11 y).bind (ly5 _)).bind (fun x => (layers _ n x).bind (tl0 _)) = _
  rw [bind_assoc]
  rfl

/-- **Back from `replay_sumcheck(4, ..)`**: `skip_scalars(3)`. -/
theorem s101 {k : Nat} (hp : Placed code k) (hss : Spec (Labels.label sscL) SkipScalars.Pre SkipScalars.Post)
    {m : MachineData} (hpre : Pre m) {n : Nat} {r : Res} {st : MachineState}
    (hB : Back k m 101 r (KL m n (ly5 (pOf m))) (RL m (n + 1)) true st) :
    Eventually stepX (fun st' => Ret m st' ∨ ∃ y, r = .ok y ∧
      Back k m 106 (skipScalars (zOf m) 3 y) (KL m n (ly6 (pOf m))) (RL m (n + 1)) true st') st := by
  have hwf := E1_wf hpre hB.b (Host.addrOf (k + 106)).toBitVec
  have hm := E1_match hB.b (Host.addrOf (k + 106)).toBitVec
  have hok := w101_ok
  simp only [errCall, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hret, hkax⟩, hcall⟩, hkp⟩, hsi⟩ := hok
  refine walk_then hp w101 hwf (by walk_ret) hB.pc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl
    (errLeaf hpre hB hm' hret hkax hpc' hc'.1)), fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  obtain ⟨y, hy⟩ := back_ok hB hc1.1
  obtain ⟨hMy, hgy⟩ := hB.ok y hy
  obtain ⟨hf1, hk1, hdi1, hsp1, hdf1⟩ := callFacts hpre hB.b hm1 hcall
  have hM1 := hMy.slot hpre hf1 hk1
  have hg1 : X86.word st1.data.dmem (selfOf m) = 0 := by
    rw [hf1.word fun i hi h => self_notW hpre (by omega) (by omega) (slot_W hpre h)]
    exact hgy rfl
  have hcs : ∀ q ∈ allCs, reg st1.data q = reg st.data q := fun q hq => reg_all hm1 hkp hq
  have hc : SkipScalars.cntOf st1.data = 3 := by
    unfold SkipScalars.cntOf; rw [show st1.data.regs.get64 .rsi = _ from reg_of hm1 hsi]; rfl
  refine call_leaf hpc1 hss (sscPre hpre hM1 hg1 hdi1 hsp1 (hdf1.trans (hB.b.df.trans hpre.stk.df)))
    fun st2 hpc2 hsp2 hq => .done _ (.inr ⟨y, hy, ?_⟩)
  obtain ⟨hax, hok, hg2, hxc, hsv⟩ := sscStep hpre hM1 hdi1 hsp1 hc hq
  refine ⟨hpc2, ptb_call hpre hB.b hf1 hk1 hsp1 hdf1 (hcs .rbx (by simp [allCs])) hxc hsv hsp2, ?_, hax,
    fun e he => skip_ne he, hB.regs.call hcs hsv, fun z hz => ⟨hok z hz, fun _ => hg2⟩⟩
  rw [hB.run, hy]
  show ((skipScalars _ 3 y).bind (ly6 _)).bind (fun x => (layers _ n x).bind (tl0 _)) = _
  rw [bind_assoc]
  rfl

/-- **Back from `skip_scalars(3)`**: `sample`, the layer done. -/
theorem s106 {k : Nat} (hp : Placed code k) (hsm : Spec (Labels.label smL) SpongeSample.Pre SpongeSample.Post)
    {m : MachineData} (hpre : Pre m) {n : Nat} {r : Res} {st : MachineState}
    (hB : Back k m 106 r (KL m n (ly6 (pOf m))) (RL m (n + 1)) true st) :
    Eventually stepX (fun st' => Ret m st' ∨ ∃ y, r = .ok y ∧
      At k m 110 ((sample y.1).1, y.2) (body (pOf m) n) (RL m (n + 1)) st') st := by
  have hwf := E1_wf hpre hB.b (Host.addrOf (k + 110)).toBitVec
  have hm := E1_match hB.b (Host.addrOf (k + 110)).toBitVec
  have hok := w106_ok
  simp only [errCall, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hret, hkax⟩, hcall⟩, hkp⟩ := hok
  refine walk_then hp w106 hwf (by walk_ret) hB.pc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl
    (errLeaf hpre hB hm' hret hkax hpc' hc'.1)), fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  obtain ⟨y, hy⟩ := back_ok hB hc1.1
  obtain ⟨hMy, -⟩ := hB.ok y hy
  obtain ⟨hf1, hk1, hdi1, hsp1, hdf1⟩ := callFacts hpre hB.b hm1 hcall
  have hM1 := hMy.slot hpre hf1 hk1
  have hcs : ∀ q ∈ allCs, reg st1.data q = reg st.data q := fun q hq => reg_all hm1 hkp hq
  have hdf1' : st1.data.df = false := hdf1.trans (hB.b.df.trans hpre.stk.df)
  refine call_leaf hpc1 hsm (smpPre hpre hM1 hdi1 hsp1 hdf1') fun st2 hpc2 hsp2 hq => .done _ (.inr ⟨y, hy, ?_⟩)
  obtain ⟨hM2, hg2, hxc, hsv⟩ := smpStep hpre hM1 hdi1 hsp1 hdf1' hq
  refine ⟨hpc2, ptb_call hpre hB.b hf1 hk1 hsp1 hdf1 (hcs .rbx (by simp [allCs])) hxc hsv hsp2, ?_,
    hB.regs.call hcs hsv, hM2, hg2⟩
  rw [hB.run, hy]
  show (ly6 (pOf m) y).bind (fun x => (layers (pOf m) n x).bind (tl0 (pOf m))) = _
  unfold ly6
  rw [gb2]
  rfl

/-- **The loop's test**: the head again, or after the last layer the tail. -/
theorem s110 {k : Nat} (hp : Placed code k) (hrs : Spec (Labels.label rsL) ReplaySc.Pre ReplaySc.Post)
    {m : MachineData} (hpre : Pre m) {n : Nat} (hn : n + 1 ≤ depOf m) {x : TS} {st : MachineState}
    (hA : At k m 110 x (body (pOf m) n) (RL m (n + 1)) st) :
    Eventually stepX (fun st' => Hd k m n st' ∨ (n = 0 ∧ (At k m 132 x (tl2 (pOf m)) (RT m) st' ∨
      Back k m 124 (replaySumcheck (zOf m) 3 (pOf m).slot x) (tl1 (pOf m)) (RT m) true st'))) st := by
  have hwf := E1_wf hpre hA.b (Host.addrOf (k + 124)).toBitVec
  have hm := E1_match hA.b (Host.addrOf (k + 124)).toBitVec
  ok_split w110_ok with asp a13 akp amem bsp bkp bmem ccall ckp csi cdx ccx
  have hdep := hpre.dep
  have hlt : n + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hn (reg m .rdx).isLt
  obtain ⟨r12, r13, r14, r15⟩ := hA.regs
  have hcnt : (SBool.not (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r13) (.lit 1)) (.lit 0))).eval
      (E1 m st.data (Host.addrOf (k + 124)).toBitVec) = !decide (n = 0) := by
    rw [cnt_eval, show (E1 m st.data _).regs .r13 = reg st.data .r13 from rfl, r13, cnt_dec hlt,
      cnt_zero (by omega)]
  have hbig : (SBool.and (.not (.cmp .ult .W64 (.reg .r15) (.lit 12))) (.not (.cmp .eq .W64 (.reg .r15)
      (.lit 12)))).eval (E1 m st.data (Host.addrOf (k + 124)).toBitVec) = decide (12 < depOf m) := by
    rw [big_eval, show (E1 m st.data _).regs .r15 = reg st.data .r15 from rfl, r15]
    rfl
  refine walk_then hp w110 hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inr ?_), fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · have hc := hc'.1
    dsimp only at hc
    rw [hcnt] at hc
    have hn0 : n ≠ 0 := fun h => by rw [h] at hc; exact absurd hc (by decide)
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf amem
    have hcs : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r14, .r15], reg st'.data q = reg st.data q :=
      fun q hq => reg_all hm' akp hq
    refine ⟨Nat.pos_of_ne_zero hn0, by omega, x, hpc', ⟨(hcs .rbx (by simp)).trans hA.b.rbx,
      (reg_of hm' asp).trans (eval_ptr rfl 8), by rw [hd]; exact hA.b.words, hm'.df.trans hA.b.df,
      by rw [hd]; exact hA.b.fr, by rw [hd]; exact hA.b.ko⟩, hA.run, ⟨(hcs .r12 (by simp)).trans r12, ?_,
      (hcs .r14 (by simp)).trans r14, (hcs .r15 (by simp)).trans r15⟩, by rw [hd]; exact hA.mem,
      by rw [hd]; exact hA.gnd⟩
    refine (reg_of hm' a13).trans ?_
    show BinOp.apply .sub .W64 (reg st.data .r13) (BitVec.ofNat 64 1) = _
    rw [r13, cnt_dec hlt]
  · have hc := hc'.2.1
    dsimp only at hc
    rw [hcnt] at hc
    have hn0 : n = 0 := by simpa using hc
    have hb := hc'.1
    dsimp only at hb
    rw [hbig] at hb
    have hb' : 12 < depOf m := of_decide_eq_true hb
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf bmem
    have hcs : ∀ q ∈ [Reg64.rbx, .r14], reg st'.data q = reg st.data q := fun q hq => reg_all hm' bkp hq
    refine ⟨hn0, .inl ⟨hpc', ⟨(hcs .rbx (by simp)).trans hA.b.rbx,
      (reg_of hm' bsp).trans (eval_ptr rfl 8), by rw [hd]; exact hA.b.words, hm'.df.trans hA.b.df,
      by rw [hd]; exact hA.b.fr, by rw [hd]; exact hA.b.ko⟩, ?_, (hcs .r14 (by simp)).trans r14,
      by rw [hd]; exact hA.mem, by rw [hd]; exact hA.gnd⟩⟩
    rw [hA.run, hn0]
    show tl0 (pOf m) x = _
    unfold tl0
    simp only [show (pOf m).segs = 24 / depOf m from rfl, show ¬1 < 24 / depOf m from fun h => (seg_iff hdep).mp h hb',
      ↓reduceIte]
  · have hc := hc1.2.1
    dsimp only at hc
    rw [hcnt] at hc
    have hn0 : n = 0 := by simpa using hc
    have hb := hc1.1
    dsimp only at hb
    rw [hbig] at hb
    have hseg : 1 < 24 / depOf m := (seg_iff hdep).mpr fun h => by rw [decide_eq_true h] at hb; exact absurd hb (by
        decide)
    obtain ⟨hf1, hk1, hdi1, hsp1, hdf1⟩ := callFacts hpre hA.b hm1 ccall
    have hM1 := hA.mem.slot hpre hf1 hk1
    have hg1 : X86.word st1.data.dmem (selfOf m) = 0 := by
      rw [hf1.word fun i hi h => self_notW hpre (by omega) (by omega) (slot_W hpre h)]
      exact hA.gnd
    have hcs : ∀ q ∈ [Reg64.rbx, .r14], reg st1.data q = reg st.data q := fun q hq => reg_all hm1 ckp hq
    have hc3 : ReplaySc.cntOf st1.data = 3 := by
      unfold ReplaySc.cntOf; rw [show reg st1.data .rsi = _ from reg_of hm1 csi]; rfl
    have hR : ReplaySc.rndOf st1.data = (pOf m).slot := by
      unfold ReplaySc.rndOf
      rw [show reg st1.data .rdx = _ from reg_of hm1 cdx, slotS1_eval,
        show (E1 m st.data _).regs .r14 = reg st.data .r14 from rfl, r14, segB_eq,
        slot1_tab _ (seg_le _) hseg, toNat_lit (Nat.lt_trans (slot_lt _ (seg_le _)) (by decide))]
      rfl
    have hcx1 : reg st1.data .rcx = 0 := reg_of hm1 ccx
    have hdf1' : st1.data.df = false := hdf1.trans (hA.b.df.trans hpre.stk.df)
    refine call_leaf hpc1 hrs (rsPre hpre hM1 hg1 hdi1 hsp1 hdf1' hcx1 (by rw [hc3]; decide))
      fun st2 hpc2 hsp2 hq => .done _ (.inr ⟨hn0, .inr ?_⟩)
    obtain ⟨hax, hok, hg2, hxc, hsv⟩ := rsStep hpre hM1 hdi1 hsp1 hcx1 hc3 hR hq
    refine ⟨hpc2, ptb_call hpre hA.b hf1 hk1 hsp1 hdf1 (hcs .rbx (by simp)) hxc hsv hsp2, ?_, hax,
      fun e he => rs_ne he, (hsv.1 .r14 rfl).trans ((hcs .r14 (by simp)).trans r14), fun z hz => ⟨hok z hz,
        fun _ => hg2⟩⟩
    rw [hA.run, hn0]
    show tl0 (pOf m) x = _
    unfold tl0
    simp only [show (pOf m).segs = 24 / depOf m from rfl, hseg, ↓reduceIte]
    rfl

end

end X86.Pilot.RVKc
