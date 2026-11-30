module

public import X86.Pilot.PSumCoef
public import X86.Pilot.PSumHead
public meta import X86.Code.F.Sumcheck_product_sumcheck
public meta import X86.Sym

/-!
# `sumcheck::product_sumcheck`: the challenge (167 to 169)

`w167` (`ps` to RDI, the call), then `sample` by its contract: it writes the prover state's first 232 bytes and its
window below the return slot (`X3`); the challenge held or drawn (`StackOpenHead.sample_runs2`) is the model's next
move, `Mv.sampleE`.
-/

namespace X86.Pilot.PSumSmp

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.PSum X86.Pilot.PSumDefs X86.Pilot.PSumCuts X86.Pilot.PSumKit X86.Pilot.PSumKeep
  X86.Pilot.PSumChunk X86.Pilot.PSumStep X86.Pilot.PSumWalks X86.Code.F.Sumcheck_product_sumcheck
open X86.Pilot.StackOpenDefs (psOf PSOk at')
open X86.Pilot.ADCallees (InAny blkR ImgByte)

@[expose] public section

theorem rcImg : ((X86.Code.image.find KeccakF.rcL).map fun p => usizes p.1) = some 192 := by decide +kernel

/-- `sample` with nothing held leaves the count at zero, a held challenge leaves it. -/
theorem runs_sample_n {s s' : PS} {c : V} (h : Runs Mv.sampleE s c s') : s'.t.n = s.t.n ∨ s'.t.n = 0 := by
  cases h with
  | sampleHeld hg h => cases h; exact .inl rfl
  | sampleNew hg h => cases h; exact .inr rfl

section
variable [AllocModel] [XHost]

/-- A byte of the stack misses the prover state. -/
theorem stk_notPs {m : MachineData} (hpre : Pre m) {q : BitVec 64} (hq : InRange (Stack m).1 (Stack m).2 q) :
    ¬InRange (psP m) 256 q := fun h => by
  have := ps_out hpre (m := m) (i := (q - psP m).toNat) h
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  exact this hq

/-- A frame byte lies in the stack. -/
theorem fa_stack {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < 216) :
    InRange (Stack m).1 (Stack m).2 (B m + BitVec.ofNat 64 o) := by
  rw [stack_iff hpre, fa_nat hpre ho]
  obtain ⟨hsp, -, -, -, -, -, -⟩ := geo hpre
  have hk : KS = 856 := rfl
  omega

/-- A part of the stack, mapped. -/
theorem stack_part {m : MachineData} (hpre : Pre m) {d : DataMem} (hst : Mapped d (Stack m).1 (Stack m).2)
    {a : BitVec 64} {n : Nat} (h1 : (Stack m).1.toNat ≤ a.toNat) (h2 : a.toNat + n ≤ (Stack m).1.toNat + (Stack m).2) :
    Mapped d a n := by
  have hN := hpre.sN
  unfold NoWrap at hN
  have ha : a = (Stack m).1 + BitVec.ofNat 64 (a.toNat - (Stack m).1.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  rw [ha]
  exact hst.shift (by omega)

/-- The prover state through writes outside its first 232 bytes' complement: from its parts. -/
theorem psAt_keep' {m : MachineData} (hpre : Pre m) {X : BitVec 64 → Prop} (hX : InStk m X 0) {d d' : DataMem}
    (hfr : SameOutside m.dmem d (Wr m)) (hfr' : SameOutside m.dmem d' (Wr m)) {vs : List (BitVec 64)}
    (hm : Mem m d vs) (hs : sV m ∈ vs) (hf : SameOutside d d' X) : psAt m d' = psAt m d := by
  refine StackOpenHead.psOf_eq (fun q hq => hf q (hX.out' ?_ fun h => by unfold InRange at h; omega)) ?_
    ((mk_fr hpre hfr').trans (mk_fr hpre hfr).symm)
  · have hnw := ps_nw hpre
    unfold NoWrap at hnw
    have hq' := hq
    unfold InRange at hq'
    have := ps_out hpre (m := m) (i := (q - psP m).toNat) (by omega)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  · exact stream_keep hf hm.ps.stream (fun i hi => by rw [at_add]; exact hX.ps hpre (by omega) (by omega))
      (hX.blk hpre hm hs)

/-- **The challenge.** -/
theorem smpOk {k : Nat} (hp : Placed code k) (hs : Spec (Labels.label Round.smpL) Sample.Pre Sample.Post) :
    SmpOk k := by
  intro m g st hpre hA
  have bd := hA.rd.bd
  obtain ⟨hsp0, hhi, hb0, hr0, hs0, hsz0, -⟩ := geo hpre
  have hK : KS = 856 := rfl
  have hwf := e0_wf hpre bd (Host.addrOf (k + 169)).toBitVec
  have hm := e0_sb hpre bd (Host.addrOf (k + 169)).toBitVec
  ok_split w167_ok with hcs hk hdi hsp hw8 hww hr
  simp only [PSumWalks.keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h14, -⟩ := hk
  refine walk_then hp w167 hwf (by walk_ret) hA.pc hm ⟨fun st2 ⟨hm2, _, hpc2⟩ => ?_, trivial⟩
  have hf2 := walk_scr hpre bd hm2 hww (.inl ⟨by decide, by decide⟩)
  have hk2 : Kept st.data.dmem st2.data.dmem := hm2.kept hwf
  have hsp2 : rspOf st2.data = r0 m + BitVec.ofNat 64 8 := (hm2.regs .rsp _ hsp).trans (eval_ptr rfl 8)
  have hs2 : (rspOf st2.data).toNat = (rspOf m).toNat - 208 := by
    rw [hsp2, toNat_add_ofNat _ _ (by omega), hr0]; omega
  have hself : Sample.selfOf st2.data = psP m := (reg_of hm2 hdi).trans hA.rbx
  have hfr2 : SameOutside m.dmem st2.data.dmem (Wr m) :=
    (bd.fr.trans hf2).mono fun q h => h.elim id fun h => .inl ⟨Stack m, by simp [wrL], scr_stack hpre h⟩
  have hmem2 : Mem m st2.data.dmem (vs0 m) := hA.rd.mem.keep0 hpre (inStk_scr hpre) hf2 hk2 ((inStk_scr hpre).hdr hpre)
  -- `sample`'s precondition
  have hF : (Sample.F st2.data).toNat = (rspOf m).toNat - 512 := by
    unfold Sample.F; rw [toNat_below (by omega), hs2]; omega
  have hpN := ps_nw hpre
  unfold NoWrap at hpN
  have hpS : Apart (Stack m).1 (Stack m).2 (psP m) 256 :=
    PSumHead.sep_at hpre.sep (i := 0) (j := 2) (by decide) rfl rfl (by simp [Stack]) (by simp)
  unfold Apart at hpS
  rw [hs0, hsz0] at hpS
  have hpM : Mapped st.data.dmem (psP m) 256 :=
    mapped_wr hpre bd (r := (psP m, 256)) (by simp [wrL]) ((hpre.wMap (psP m, 280) (by simp)).1.mono (by simp))
  have hrcS : Apart (KeccakF.tbl KeccakF.rcL) 192 (Stack m).1 (Stack m).2 :=
    ADEqT.apart_img rcImg (by decide) (by decide) hpre.imgSep (r := Stack m) (by simp [wrL]) hpre.sN
      (by rw [hsz0]; omega)
  have hrcP : Apart (KeccakF.tbl KeccakF.rcL) 192 (psP m) 256 :=
    ADEqT.apart_img rcImg (by decide) (by decide) hpre.imgSep (r := (psP m, 256)) (by simp [wrL]) (ps_nw hpre)
      (by simp)
  unfold Apart at hrcS hrcP
  rw [hs0, hsz0] at hrcS
  have hrcN := hpre.rcN
  unfold NoWrap at hrcN
  have hrc : BytesAt st2.data.dmem (KeccakF.tbl KeccakF.rcL) KeccakF.rcBytes := by
    have hb := (ImageFacts.keccakF_tables hpre.img).1
    have hl : KeccakF.rcBytes.length = 192 := by decide +kernel
    intro i hi
    rw [← hb i hi]
    refine hfr2 _ fun hw => ?_
    have himg : ImgByte (KeccakF.tbl KeccakF.rcL + BitVec.ofNat 64 i) :=
      ADEqT.imgByte_of rcImg (by decide) (hl ▸ hi)
    obtain ⟨h1, h2⟩ := img_notWr hpre himg
    rcases hw with hw | hw | hw
    · exact h1 hw
    · exact h2 hw
    · rw [hb i hi] at hw; cases hw
  have hP : Sample.Pre st2.data := by
    refine ⟨?_, ?_, by omega, ?_, by unfold NoWrap; omega, ?_, hrc, hpre.rcN, ?_, ?_⟩
    · rw [hself]; exact (hpM.mono (by decide)).of_kept hk2
    · rw [hself]; unfold NoWrap; omega
    · exact stack_part hpre ((stack_ok hpre bd).1.of_kept hk2) (by rw [hF, hs0]; omega) (by rw [hF, hs0, hsz0]; omega)
    · rw [hself]; unfold Apart; rw [hF]; omega
    · rw [hself]; unfold Apart; omega
    · unfold Apart; rw [hF]; omega
  -- `sample`'s frame
  let X3 : BitVec 64 → Prop := fun q => InRange (psP m) 232 q ∨ InRange (Sample.F st2.data) 304 q
  have sfr : ∀ d', Sample.Post st2.data d' → SameOutside st2.data.dmem d'.dmem X3 := fun d' hq => by
    obtain ⟨-, hH, hN, -⟩ := hq
    rcases Nat.mod_two_eq_zero_or_one (Sample.tagOf st2.data) with h | h
    · refine (hN h).2.2.2.2.2.mono fun q hq => ?_
      rw [hself] at hq
      exact hq
    · refine (hH h).2.2.mono fun q hq => ?_
      rw [hself] at hq
      exact .inl (Nat.lt_of_lt_of_le hq (by decide))
  have hFS : ∀ q, InRange (Sample.F st2.data) 304 q → Scr m q := fun q h => by
    rw [inRange_iff (by rw [hF]; omega), hF] at h
    rw [scr_iff hpre]
    omega
  refine call_leaf hpc2 hs hP fun st3 hpc3 hsp3 hq => .done _ ?_
  have hf3 := sfr _ hq
  have hk3 : Kept st2.data.dmem st3.data.dmem := hq.2.2.2.2.1
  let Xc : BitVec 64 → Prop := fun q => Scr m q ∨ X3 q
  have hX : InStk m Xc 232 := by
    refine ⟨fun q h => ?_, Nat.le_refl _, fun o ho h => ?_⟩
    · rcases h with h | h | h
      · exact .inl (scr_stack hpre h)
      · exact .inr h
      · exact .inl (scr_stack hpre (hFS q h))
    · rcases h with h | h | h
      · exact scr_fr hpre ho h
      · exact stk_notPs hpre (fa_stack hpre (o := o) (by omega)) (by unfold InRange at h ⊢; omega)
      · exact scr_fr hpre ho (hFS _ h)
  have hX3 : InStk m X3 232 :=
    ⟨fun q h => h.elim .inr fun h => .inl (scr_stack hpre (hFS q h)), Nat.le_refl _, fun o ho h => hX.fr o ho (.inr h)⟩
  have hf : SameOutside st.data.dmem st3.data.dmem Xc := hf2.trans hf3
  have hk : Kept st.data.dmem st3.data.dmem := hk2.trans hk3
  have hcs3 := hq.2.2.2.1
  have hrsp3 : rspOf st3.data = B m := by rw [hsp3, hsp2, b_r0, BitVec.add_assoc]; rfl
  have bd3 : Body m st3 := bd.keep hpre hX hf hk hrsp3 (hq.2.2.2.2.2.trans (hm2.df.trans bd.df))
  -- the move
  have hS : (psOf st3.data.dmem (psP m)).stream = (psOf st2.data.dmem (psP m)).stream :=
    stream_keep hf3 hmem2.ps.stream (fun i hi => by rw [at_add]; exact hX3.ps hpre (by omega) (by omega))
      (hX3.blk hpre hmem2 (show sV m ∈ vs0 m by simp [vs0]))
  have hM : (psOf st3.data.dmem (psP m)).merkle = (psOf st2.data.dmem (psP m)).merkle :=
    (mk_fr hpre bd3.fr).trans (mk_fr hpre hfr2).symm
  have hrun := StackOpenHead.sample_runs2 hself ((hpM.mono (by decide)).of_kept hk2) (by unfold NoWrap; omega) hq
    hS hM
  have hps2 : psAt m st2.data.dmem = psAt m st.data.dmem :=
    psAt_keep' hpre (inStk_scr hpre) bd.fr hfr2 hA.rd.mem (by simp [vs0]) hf2
  have hn4 : (ProverTr.tOf st3.data.dmem (psP m)).n ≤ 4 := by
    rcases runs_sample_n hrun with h | h
    · show (psOf st3.data.dmem (psP m)).t.n ≤ 4
      rw [h]; exact hmem2.n4
    · show (psOf st3.data.dmem (psP m)).t.n ≤ 4
      rw [h]; omega
  have hg3 : word st3.data.dmem (psP m) = 0 := by rw [← hself]; exact hq.1
  have hh := hX.hdr hpre
  have vk : ∀ v ∈ vs0 m, vecP st3.data.dmem v = vecP st.data.dmem v := fun v hv =>
    vecP_keep hf (hA.rd.mem.vec v hv) (hh v hv) (hX.blk hpre hA.rd.mem hv)
  have hpv := hdr_keep hf (hh (pV m) (by simp [vs0]))
  have hsv := hdr_keep hf (hh (sV m) (by simp [vs0]))
  refine ⟨pair (reg st3.data .rdx) (reg st3.data .rax), hpc3,
    ⟨bd3, hA.rd.mem.keep hpre hX hf hk hh hg3 hn4, hA.rd.gk, (vk _ (by simp [vs0])).trans hA.rd.ea,
      (vk _ (by simp [vs0])).trans hA.rd.eb, (vk _ (by simp [vs0])).trans hA.rd.ep,
      (hf.word fun i hi => hX.fr _ (by omega)).trans hA.rd.lp, by unfold capAt; rw [hpv.1]; exact hA.rd.pcap,
      (hcs3 .r14 rfl).trans ((hm2.regs .r14 _ h14).trans hA.rd.r14)⟩, ⟨?_, fun r s' h => ?_⟩, ?_, ?_⟩
  · rw [hsv.2.2]; exact hA.tr.slen
  · refine hA.tr.cont r s' ?_
    rw [← hps2]
    exact StackOpenSpec.Runs.bind_of (f := fun c => restG m (nx m g c)) hrun h
  · exact (EqTableSerial.toV_lo (reg st3.data .rax, reg st3.data .rdx)).symm
  · exact (EqTableSerial.toV_hi (reg st3.data .rax, reg st3.data .rdx)).symm

end

end

end X86.Pilot.PSumSmp
