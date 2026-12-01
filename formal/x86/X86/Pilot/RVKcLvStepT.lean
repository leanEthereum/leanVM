module

public import X86.Pilot.RVKcLvDefs
public import X86.Pilot.RVKcStepT
public meta import X86.Code.F.Keccak_replay_keccak_72c08093
public meta import X86.Sym

/-!
# `keccak::replay_keccak` with the registry kept: the tail

`s124Lv`, `s130Lv`, `s132Lv`, `s138Lv`, `s152Lv`, `s157Lv`: `RVKc`'s steps carrying `Lv`.
-/

namespace X86.Pilot.RVKc

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf)
open X86.Pilot.RVKcWalks X86.Code.F.Keccak_replay_keccak_72c08093
open X86.Pilot.RVKcLv

@[expose] public section

variable [AllocModel] [XHostV]

/-- **Back from `replay_sumcheck(3, slot_bits)`**, the registry carried: `next_scalar`. -/
theorem s124Lv {k : Nat} (hp : Placed code k) (hns : Spec (Labels.label nsL) NextScalar.Pre NextScalar.Post)
    {m : MachineData} (hpre : Pre m) {r : Res} {st : MachineState}
    (hB : Back k m 124 r (tl1 (pOf m)) (RT m) true st) (hlv : Lv m st.data.dmem) :
    Eventually stepX (fun st' => RetLv m st' ∨ ∃ y, r = .ok y ∧
      BackN k m 130 (nextScalar (zOf m) y) (tl2 (pOf m)) (RN m) st' ∧ Lv m st'.data.dmem) st := by
  have hwf := E1_wf hpre hB.b (Host.addrOf (k + 130)).toBitVec
  have hm := E1_match hB.b (Host.addrOf (k + 130)).toBitVec
  ok_split w124_ok with hret hkax bsi bdi bsp b15 bkp bret bww brg
  refine walk_then hp w124 hwf (by walk_ret) hB.pc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl
    ⟨errLeaf hpre hB hm' hret hkax hpc' hc'.1, lv_ret hpre hB.b hm' hret hlv⟩), fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    trivial⟩
  obtain ⟨y, hy⟩ := back_ok hB hc1.1
  obtain ⟨hMy, hgy⟩ := hB.ok y hy
  have hf1 := slot_of hpre hB.b hm1 bww
  have hk1 := hm1.kept hwf
  have hM1 := hMy.slot hpre hf1 hk1
  have hsi1 : reg st1.data .rsi = selfOf m := (reg_of hm1 bsi).trans hB.b.rbx
  have hdi1 : reg st1.data .rdi = B m + BitVec.ofNat 64 8 := (reg_of hm1 bdi).trans (eval_ptr rfl 8)
  have hsp1 : rspOf st1.data = B m := (reg_of hm1 bsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  have hdf1 : st1.data.df = false := hm1.df.trans (hB.b.df.trans hpre.stk.df)
  have hg1 : X86.word st1.data.dmem (selfOf m) = 0 := by
    rw [hf1.word fun i hi h => self_notW hpre (by omega) (by omega) (slot_W hpre h)]
    exact hgy rfl
  have hcs : ∀ q ∈ [Reg64.rbx, .r14], reg st1.data q = reg st.data q := fun q hq => reg_all hm1 bkp hq
  refine call_leaf hpc1 hns (nsPre hpre hM1 hg1 hsi1 hdi1 hsp1 hdf1) fun st2 hpc2 hsp2 hq => .done _ (.inr ⟨y, hy,
    ?_, hlv.call hpre hf1 (lvNs hpre hsi1 hdi1 hsp1 hq)⟩)
  obtain ⟨hok, herr, hg2, hxc, hsv⟩ := nsStep hpre hM1 hg1 hsi1 hdi1 hsp1 hq
  refine ⟨hpc2, ptb_call hpre hB.b hf1 hk1 hsp1 hm1.df (hcs .rbx (by simp)) hxc hsv hsp2, by rw [hB.run, hy]; rfl,
    ⟨(hsv.1 .r14 rfl).trans ((hcs .r14 (by simp)).trans hB.regs), (hsv.1 .r15 rfl).trans ((reg_of hm1 b15).trans
      (eval_ptr rfl 8))⟩, fun z hz => ?_, fun e he => ?_⟩
  · by_cases hlt : y.2 < lenN m
    · obtain ⟨h0, hn, hM⟩ := hok hlt
      have hn' : nextScalar (zOf m) y = _ := hn
      rw [hn'] at hz
      cases hz
      exact ⟨h0, hM, hg2⟩
    · have hn' : nextScalar (zOf m) y = _ := (herr (by omega)).2.2
      rw [hn'] at hz
      cases hz
  · by_cases hlt : y.2 < lenN m
    · have hn' : nextScalar (zOf m) y = _ := (hok hlt).2.1
      rw [hn'] at he
      cases he
    · obtain ⟨h1, h2, hn⟩ := herr (by omega)
      have hn' : nextScalar (zOf m) y = _ := hn
      rw [hn'] at he
      cases he
      refine ⟨h1, ?_⟩
      rw [show B m + BitVec.ofNat 64 16 = B m + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 by rw [BitVec.add_assoc]; rfl]
      exact h2

/-- **Back from the tail's `next_scalar`**, the registry carried: its error returned, or the tail's start. -/
theorem s130Lv {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {r : Res} {st : MachineState}
    (hN : BackN k m 130 r (tl2 (pOf m)) (RN m) st) (hlv : Lv m st.data.dmem) :
    Eventually stepX (fun st' => RetLv m st' ∨ ∃ y, r = .ok y ∧ At k m 132 y (tl2 (pOf m)) (RT m) st' ∧
      Lv m st'.data.dmem) st := by
  have hwf := E1_wf hpre hN.b 0
  obtain ⟨r14, r15⟩ := hN.regs
  have hm : Match (E1 m st.data 0) S130 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hN.b.rsp.trans (eval_ptr rfl 8).symm, r15.trans (eval_ptr rfl 8).symm, trivial⟩
      trivial trivial trivial
  ok_split w130_ok with aret aax bsp bkp bmem
  have htag := tag_eval hpre hN.b 0
  refine walk_then hp w130 hwf (by walk_ret) hN.pc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hc := hc'.1
    dsimp only at hc
    rw [show ∀ b : SBool, (SBool.not b).eval (E1 m st.data 0) = !b.eval (E1 m st.data 0) from fun _ => rfl, htag] at hc
    obtain ⟨e, he⟩ : ∃ e, r = .error e := by
      cases h : r with
      | ok y => rw [(hN.ok y h).1] at hc; exact absurd hc (by decide)
      | error e => exact ⟨e, rfl⟩
    have hrun : runOf m = .error e := by rw [hN.run, he]; rfl
    refine ⟨exitRet hpre hN.b hm' aret hpc' ?_ (fun y hy => by rw [hrun] at hy; cases hy),
      lv_ret hpre hN.b hm' aret hlv⟩
    rw [hrun, show reg st'.data .rax = _ from reg_of hm' aax, E1_load hpre hN.b 0 (by decide), (hN.err e he).2]
    rfl
  · have hc := hc'.1
    dsimp only at hc
    rw [show ∀ b : SBool, (SBool.not b).eval (E1 m st.data 0) = !b.eval (E1 m st.data 0) from fun _ => rfl, htag] at hc
    obtain ⟨y, hy⟩ : ∃ y, r = .ok y := by
      cases h : r with
      | ok y => exact ⟨y, rfl⟩
      | error e => rw [(hN.err e h).1] at hc; exact absurd hc (by decide)
    obtain ⟨-, hMy, hgy⟩ := hN.ok y hy
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf bmem
    have hcs : ∀ q ∈ [Reg64.rbx, .r14], reg st'.data q = reg st.data q := fun q hq => reg_all hm' bkp hq
    exact ⟨y, hy, ⟨hpc', ⟨(hcs .rbx (by simp)).trans hN.b.rbx, (reg_of hm' bsp).trans (eval_ptr rfl 8),
      by rw [hd]; exact hN.b.words, hm'.df.trans hN.b.df, by rw [hd]; exact hN.b.fr, by rw [hd]; exact hN.b.ko⟩,
      by rw [hN.run, hy]; rfl, (hcs .r14 (by simp)).trans r14, by rw [hd]; exact hMy, by rw [hd]; exact hgy⟩,
      hlv.eq hd⟩

/-- **The tail's start**, the registry carried: `replay_sumcheck(3, PACK_BITS)`. -/
theorem s132Lv {k : Nat} (hp : Placed code k) (hrs : Spec (Labels.label rsL) ReplaySc.Pre ReplayScLv.PostLv)
    {m : MachineData} (hpre : Pre m) {x : TS} {st : MachineState} (hA : At k m 132 x (tl2 (pOf m)) (RT m) st)
    (hlv : Lv m st.data.dmem) :
    Eventually stepX (fun st' => Back k m 138 (replaySumcheck (zOf m) 3 4 x) (tl3 (pOf m)) (RT m) true st' ∧
      Lv m st'.data.dmem) st := by
  have hwf := E1_wf hpre hA.b (Host.addrOf (k + 138)).toBitVec
  have hm := E1_match hA.b (Host.addrOf (k + 138)).toBitVec
  ok_split w132_ok with hcall hkp hsi hdx hcx
  refine walk_then hp w132 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨hf1, hk1, hdi1, hsp1, hdf1⟩ := callFacts hpre hA.b hm1 hcall
  have hM1 := hA.mem.slot hpre hf1 hk1
  have hg1 : X86.word st1.data.dmem (selfOf m) = 0 := by
    rw [hf1.word fun i hi h => self_notW hpre (by omega) (by omega) (slot_W hpre h)]
    exact hA.gnd
  have hcs : ∀ q ∈ [Reg64.rbx, .r14], reg st1.data q = reg st.data q := fun q hq => reg_all hm1 hkp hq
  have hc : ReplaySc.cntOf st1.data = 3 := by
    unfold ReplaySc.cntOf; rw [show reg st1.data .rsi = _ from reg_of hm1 hsi]; rfl
  have hR : ReplaySc.rndOf st1.data = 4 := by
    unfold ReplaySc.rndOf; rw [show reg st1.data .rdx = _ from reg_of hm1 hdx]; rfl
  have hcx1 : reg st1.data .rcx = 0 := reg_of hm1 hcx
  have hdf1' : st1.data.df = false := hdf1.trans (hA.b.df.trans hpre.stk.df)
  refine call_leaf hpc1 hrs (rsPre hpre hM1 hg1 hdi1 hsp1 hdf1' hcx1 (by rw [hc]; decide))
    fun st2 hpc2 hsp2 hq => .done _ ⟨?_, hlv.call hpre hf1 (lvRs hcx1 hq)⟩
  obtain ⟨hax, hok, hg2, hxc, hsv⟩ := rsStep hpre hM1 hdi1 hsp1 hcx1 hc hR hq.1
  exact ⟨hpc2, ptb_call hpre hA.b hf1 hk1 hsp1 hdf1 (hcs .rbx (by simp)) hxc hsv hsp2, hA.run, hax,
    fun e he => rs_ne he, (hsv.1 .r14 rfl).trans ((hcs .r14 (by simp)).trans hA.regs), fun z hz => ⟨hok z hz,
      fun _ => hg2⟩⟩

/-- **Back from `replay_sumcheck(3, PACK_BITS)`**, the registry carried: `replay_sumcheck(3, slot_bits)`. -/
theorem s138Lv {k : Nat} (hp : Placed code k) (hrs : Spec (Labels.label rsL) ReplaySc.Pre ReplayScLv.PostLv)
    {m : MachineData} (hpre : Pre m) {r : Res} {st : MachineState} (hB : Back k m 138 r (tl3 (pOf m)) (RT m) true st)
    (hlv : Lv m st.data.dmem) :
    Eventually stepX (fun st' => RetLv m st' ∨ ∃ y, r = .ok y ∧ Back k m 152 (replaySumcheck (zOf m) 3 (pOf m).slot y)
      (skipScalars (zOf m) 64) (fun _ => True) true st' ∧ Lv m st'.data.dmem) st := by
  have hwf := E1_wf hpre hB.b (Host.addrOf (k + 152)).toBitVec
  have hm := E1_match hB.b (Host.addrOf (k + 152)).toBitVec
  have hok := w138_ok
  simp only [errCall, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hret, hkax⟩, hcall⟩, hkp⟩, hsi⟩, hdx⟩, hcx⟩ := hok
  refine walk_then hp w138 hwf (by walk_ret) hB.pc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl
    ⟨errLeaf hpre hB hm' hret hkax hpc' hc'.1, lv_ret hpre hB.b hm' hret hlv⟩), fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    trivial⟩
  obtain ⟨y, hy⟩ := back_ok hB hc1.1
  obtain ⟨hMy, hgy⟩ := hB.ok y hy
  obtain ⟨hf1, hk1, hdi1, hsp1, hdf1⟩ := callFacts hpre hB.b hm1 hcall
  have hM1 := hMy.slot hpre hf1 hk1
  have hg1 : X86.word st1.data.dmem (selfOf m) = 0 := by
    rw [hf1.word fun i hi h => self_notW hpre (by omega) (by omega) (slot_W hpre h)]
    exact hgy rfl
  have hcs : ∀ q ∈ [Reg64.rbx, .r14], reg st1.data q = reg st.data q := fun q hq => reg_all hm1 hkp hq
  have hc : ReplaySc.cntOf st1.data = 3 := by
    unfold ReplaySc.cntOf; rw [show reg st1.data .rsi = _ from reg_of hm1 hsi]; rfl
  have hR : ReplaySc.rndOf st1.data = (pOf m).slot := by
    unfold ReplaySc.rndOf
    rw [show reg st1.data .rdx = _ from reg_of hm1 hdx, slotS_eval,
      show (E1 m st.data _).regs .r14 = reg st.data .r14 from rfl, hB.regs, segB_eq,
      slot_tab _ (seg_le _), toNat_lit (Nat.lt_trans (slot_lt _ (seg_le _)) (by decide))]
    rfl
  have hcx1 : reg st1.data .rcx = 0 := reg_of hm1 hcx
  have hdf1' : st1.data.df = false := hdf1.trans (hB.b.df.trans hpre.stk.df)
  refine call_leaf hpc1 hrs (rsPre hpre hM1 hg1 hdi1 hsp1 hdf1' hcx1 (by rw [hc]; decide))
    fun st2 hpc2 hsp2 hq => .done _ (.inr ⟨y, hy, ?_, hlv.call hpre hf1 (lvRs hcx1 hq)⟩)
  obtain ⟨hax, hok, hg2, hxc, hsv⟩ := rsStep hpre hM1 hdi1 hsp1 hcx1 hc hR hq.1
  exact ⟨hpc2, ptb_call hpre hB.b hf1 hk1 hsp1 hdf1 (hcs .rbx (by simp)) hxc hsv hsp2, by rw [hB.run, hy]; rfl, hax,
    fun e he => rs_ne he, trivial, fun z hz => ⟨hok z hz, fun _ => hg2⟩⟩

/-- **Back from `replay_sumcheck(3, slot_bits)`**, the registry carried: `skip_scalars(K_BITS)`. -/
theorem s152Lv {k : Nat} (hp : Placed code k) (hss : Spec (Labels.label sscL) SkipScalars.Pre SkipScalars.Post)
    {m : MachineData} (hpre : Pre m) {r : Res} {st : MachineState}
    (hB : Back k m 152 r (skipScalars (zOf m) 64) (fun _ => True) true st) (hlv : Lv m st.data.dmem) :
    Eventually stepX (fun st' => RetLv m st' ∨ ∃ y, r = .ok y ∧
      Back k m 157 (skipScalars (zOf m) 64 y) Except.ok (fun _ => True) true st' ∧ Lv m st'.data.dmem) st := by
  have hwf := E1_wf hpre hB.b (Host.addrOf (k + 157)).toBitVec
  have hm := E1_match hB.b (Host.addrOf (k + 157)).toBitVec
  have hok := w152_ok
  simp only [errCall, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hret, hkax⟩, hcall⟩, hkp⟩, hsi⟩ := hok
  refine walk_then hp w152 hwf (by walk_ret) hB.pc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl
    ⟨errLeaf hpre hB hm' hret hkax hpc' hc'.1, lv_ret hpre hB.b hm' hret hlv⟩), fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    trivial⟩
  obtain ⟨y, hy⟩ := back_ok hB hc1.1
  obtain ⟨hMy, hgy⟩ := hB.ok y hy
  obtain ⟨hf1, hk1, hdi1, hsp1, hdf1⟩ := callFacts hpre hB.b hm1 hcall
  have hM1 := hMy.slot hpre hf1 hk1
  have hg1 : X86.word st1.data.dmem (selfOf m) = 0 := by
    rw [hf1.word fun i hi h => self_notW hpre (by omega) (by omega) (slot_W hpre h)]
    exact hgy rfl
  have hcs : ∀ q ∈ [Reg64.rbx], reg st1.data q = reg st.data q := fun q hq => reg_all hm1 hkp hq
  have hc : SkipScalars.cntOf st1.data = 64 := by
    unfold SkipScalars.cntOf; rw [show st1.data.regs.get64 .rsi = _ from reg_of hm1 hsi]; rfl
  refine call_leaf hpc1 hss (sscPre hpre hM1 hg1 hdi1 hsp1 (hdf1.trans (hB.b.df.trans hpre.stk.df)))
    fun st2 hpc2 hsp2 hq => .done _ (.inr ⟨y, hy, ?_, hlv.call hpre hf1 (lvSsc hpre hdi1 hsp1 hq)⟩)
  obtain ⟨hax, hok, hg2, hxc, hsv⟩ := sscStep hpre hM1 hdi1 hsp1 hc hq
  exact ⟨hpc2, ptb_call hpre hB.b hf1 hk1 hsp1 hdf1 (hcs .rbx (by simp)) hxc hsv hsp2,
    by rw [hB.run, hy, bind_ok_right]; rfl, hax, fun e he => skip_ne he, trivial, fun z hz => ⟨hok z hz, fun _ => hg2⟩⟩

/-- **The return** with `skip_scalars`' result, the registry carried. -/
theorem s157Lv {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {r : Res} {st : MachineState}
    (hB : Back k m 157 r Except.ok (fun _ => True) true st) (hlv : Lv m st.data.dmem) :
    Eventually stepX (RetLv m) st := by
  have hwf := E1_wf hpre hB.b 0
  have hm := E1_match hB.b 0
  ok_split w157_ok with hret hkax
  refine walk_then hp w157 hwf (by walk_ret) hB.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _
    ⟨?_, lv_ret hpre hB.b hm' hret hlv⟩, trivial⟩
  have hrun : runOf m = r := by rw [hB.run, bind_ok_right]
  refine exitRet hpre hB.b hm' hret hpc' ?_ fun x hx => ?_
  · rw [hrun, show reg st'.data .rax = _ from reg_all hm' hkax (by simp)]
    exact hB.rax
  · rw [hrun] at hx
    obtain ⟨hM, hg⟩ := hB.ok x hx
    exact ⟨hM.sp, hM.off, hg rfl⟩

end

end X86.Pilot.RVKc
