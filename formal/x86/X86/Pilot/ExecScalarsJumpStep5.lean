module

public import X86.Pilot.ExecScalarsJumpStep4
public import X86.Pilot.ExecScalarsFetchEnv
public import X86.Pilot.ExecScalarsGKeep2

/-!
# `cpu::execute::execute_scalars`: the `JUMP` arm's condition and first `log_below`

`wJ5` from `bump_access_counts`' return (the program's header a region, at frame word 24): the condition zero goes to
the row (869) with the next instruction; else `GPow::log_below(&mut g, d, B)` by `LogSpec`, `Body` after it by
`keep_g`.
-/

namespace X86.Pilot.ExecScalarsJumpStep5

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsXor X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsXorKit X86.Pilot.ExecScalarsXorStep1 X86.Pilot.ExecScalarsXorStep4
open X86.Pilot.ExecScalarsJumpDefs X86.Pilot.ExecScalarsJumpCuts X86.Pilot.ExecScalarsFetch
open X86.Pilot.ExecScalarsGSpec X86.Pilot.ExecScalarsGKeep X86.Pilot.ExecScalarsLiveKit
open X86.Code.F.Execute_execute_scalars

@[expose] public section

/-- Three `u32`s through a change keeping their bytes. -/
theorem u32s3_of {d d' : DataMem} {F : BitVec 64} {o : Nat} (h0 : Agree d d' (at' F o) 4)
    (h1 : Agree d d' (at' F (o + 4)) 4) (h2 : Agree d d' (at' F (o + 8)) 4) :
    u32s d' (at' F o) 3 = u32s d (at' F o) 3 := by
  rw [u32s_three, u32s_three]
  unfold u32
  rw [h0.wdN (Nat.le_refl 4), h1.wdN (Nat.le_refl 4), h2.wdN (Nat.le_refl 4)]

variable [AllocModel] [XHost]

theorem j5 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hlog : LogSpec GR) (hlaw : LogLaw S)
    {m : MachineData} {s : StW S.G} {st : MachineState} {ca cb cc : Nat} {mw : MemW} {va vb vf : W2} {r : ArmR S}
    (hX : JD GR k m s ca cb cc mw va vb vf st)
    (h0 : va.1 = 0 → r = (4, (MemW.bump [ca, cb, cc] mw).1, (MemW.bump [ca, cb, cc] mw).2, s.g, s.pc + 1, s.fp))
    (h1 : va.1 ≠ 0 → ∃ npc g1, S.logBelow s.g vb.1 (ctx m).nops = (some npc, g1) ∧
      ∀ st', JE GR k m s ca cb cc mw vf npc g1 st' → Eventually stepX (RowAt GR k m s r) st') :
    Eventually stepX (RowAt GR k m s r) st := by
  have bd := hX.bd
  have hs := bd.stk
  have kp := hX.kp
  have hP := bd.prog
  have hF8 := f8_map hs bd
  have aH := agree_m bd hP.hMap hP.hNw hP.hW hP.hG
  have p2 : Mapped st.data.dmem (progP m) 24 ∧ NoWrap (progP m) 24 := ⟨Agree.mapped aH hP.hMap, hP.hNw⟩
  have e3 := f8_nat hs
  have e2 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  have a02 : Apart (F8 m) 1752 (progP m) 24 :=
    apart_sub (apart_symm hP.hW) (by omega_only [e3, e2, hsp, hc])
      (by unfold nWn; omega_only [e3, e2, hsp, hc]) (Nat.le_refl _) (Nat.le_refl _)
  have hwf0 : (Env.ofMachine st.data [(F8 m, 1752), (progP m, 24)] (fun _ => 0)
      (Host.addrOf (k + 710)).toBitVec).WF := by
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨hF8, p2, trivial⟩
    · simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
      exact a02
  let E := Env.ofMachine st.data [(F8 m, 1752), (progP m, 24)] (fun _ => 0) (Host.addrOf (k + 710)).toBitVec
  have hwf : E.WF := hwf0
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E SJ st.data := by
    match_with using [SJ] [hrsp8] []
    rw [Env.base_eq (r := 1) rfl]
    simp only [Sym.eval]
    rw [load_eq (r := 0) rfl hF8.1 (by decide)]
    simp only [ofInt_natLit, add_ofNat_zero]
    exact (congrArg (word st.data.dmem) (f8_at hs 24)).trans bd.w24
  have hrbp : st.data.regs.get64 .rbp = va.1 := hX.rbp
  have hEr : E.regs .rbp = va.1 := hrbp
  walk_open hp wJ5 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- the condition zero: the next instruction
    have h := hc1.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, hEr,
      beq_iff_eq] at h
    obtain rfl := h0 h
    ok_split wJ5_f0 with g1 g2 g3 g4 g5 g6 g7 g8
    have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
    have hall : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q :=
      fun q => hf1 q fun ⟨_, hp', _⟩ => by simp at hp'
    have hrsp1 : rspOf st1.data = rspOf st.data :=
      ((reg_of hm1 g1).trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm
    obtain ⟨b1, d1⟩ := keep_scr bd hX.dec (fun q _ => hall q) (hm1.kept hwf) hm1.df hrsp1
    have hag : ∀ a n, Agree st.data.dmem st1.data.dmem a n := fun _ _ _ _ => hall _
    have hlen : (MemW.bump [ca, cb, cc] mw).1.length = 3 := rfl
    have hfp := kp.ok.fp
    have hr := hX.row
    rw [u32s_three] at hr
    refine .done _ ⟨hpc1, b1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, d1, kp.ok, ⟨kp.pc1, hfp⟩, kp.ok.fpc,
      show 4 < 6 by decide, by rw [hlen]; rfl⟩
    · exact reg_of hm1 g5
    · rw [hlen]
      exact (reg_of hm1 g4).trans ((eval_ptr rfl 532).trans (f8_at hs 524))
    · rw [hlen]
      exact (reg_of hm1 g7).trans ((eval_ptr rfl 544).trans (f8_at hs 536))
    · refine (reg_of hm1 g6).trans ?_
      show UnOp.apply .trunc .W32 (st.data.regs.get64 .r14) = _
      have h14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 s.fp := kp.r14
      rw [h14, trunc_ofNat hfp]
    · rw [reg, reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g8 .r14 (by simp)))]
      exact kp.r14
    · unfold u32
      rw [(hag _ 4).wdN (Nat.le_refl 4)]
      exact kp.w60
    · rw [(hag _ 8).wd (Nat.le_refl 8)]
      exact kp.w48
    · intro i hi
      rw [hlen] at hi
      rw [← hr]
      unfold u32
      rw [(hag _ 4).wdN (Nat.le_refl 4)]
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
    · exact ((hag _ 8).wd (Nat.le_refl 8)).trans kp.sv.1
    · exact ((hag _ 8).wd (Nat.le_refl 8)).trans kp.sv.2
  · -- the jump: `log_below(d, B)`
    have h := hc1.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, hEr,
      beq_eq_false_iff_ne, ne_eq] at h
    obtain ⟨npc, g1, hl1, hk⟩ := h1 h
    ok_split wJ5_f1 with g1 g2 g3 g4 g5 g6 g7 g8 g9
    have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
    obtain ⟨bF, dF⟩ := keep_scr (st' := frSt st st1.data) bd hX.dec hscr hk1 hm1.df rfl
    have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
    have hGC := gCallAt_of bF (d1 := st1.data) rfl rfl hrsp1
    have hrdi : st1.data.regs.get64 .rdi = at' (Fr m) 640 :=
      (reg_of hm1 g4).trans ((eval_ptr rfl 648).trans (f8_at hs 640))
    have hrsi : st1.data.regs.get64 .rsi = vb.1 := by
      rw [reg_of hm1 g6]
      show E.load 0 16 8 = _
      rw [load_eq (r := 0) rfl hF8.1 (by decide), f8_at hs 8]
      exact hX.w8
    have hrdx : (st1.data.regs.get64 .rdx).toNat = (ctx m).nops := by
      rw [reg_of hm1 g7]
      show (E.load 1 16 8).toNat = _
      rw [load_eq (r := 1) rfl p2.1 (by decide), aH.atR (o := 16) (by decide)]
      rfl
    have hPre : LogPre GR st1.data := by
      show GCallAt GR st1.data (reg st1.data .rdi)
      rw [reg, hrdi]
      exact hGC
    refine call_leaf hpc1 hlog hPre fun st2 hpc2 hsp2 hq => hk st2 ?_
    obtain ⟨hrax2, hrdx2, he, hcs, hdf2⟩ := hq
    simp only [reg] at hrax2 hrdx2 he
    have eg : GR.dec st1.data.dmem (at' (Fr m) 640) = s.g := dF.2.1
    simp only [hrdi, hrsi, hrdx, eg, hl1] at hrax2 hrdx2 he
    rw [win_eq hs hrsp1] at he
    have hrsp2 : rspOf st2.data = Fr m := hsp2.trans (by rw [hrsp1]; exact f8_add hs)
    obtain ⟨b2, d2⟩ := keep_g bF (gEff_mono he fun _ h => .inr h) dF hdf2 (hrsp2.trans bd.rsp.symm)
    have both : ∀ o n, o + n ≤ 1744 → (o + n ≤ 640 ∨ 728 ≤ o) → offL [(0, 0, 8)] o n = true →
        Agree st.data.dmem st2.data.dmem (at' (Fr m) o) n := fun o n h0 h1 h2 =>
      agree_trans (walk_agree hs hf1 h0 h2) (fr_callG bF he h0 h1)
    have hkp : ∀ q ∈ [Reg64.r14], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g9 q hq))
    have hnpc : npc < (ctx m).nops := hlaw _ _ _ _ _ hl1
    have hsm := hP.small
    refine ⟨hpc2, b2, d2, ⟨?_, ?_, ?_, ⟨?_, ?_⟩, kp.ok, kp.a28, kp.b28, kp.c28, kp.pc1⟩, ?_, hrdx2 npc rfl, ?_, ?_,
      ?_, ?_, by omega⟩
    · rw [reg, hcs .r14 rfl, hkp .r14 (by simp)]
      exact kp.r14
    · rw [(both 48 8 (by decide) (.inl (by decide)) (by decide)).wd (by decide)]
      exact kp.w48
    · unfold u32
      rw [(both 60 4 (by decide) (.inl (by decide)) (by decide)).wdN (by decide)]
      exact kp.w60
    · exact ((both 424 8 (by decide) (.inl (by decide)) (by decide)).wd (by decide)).trans kp.sv.1
    · exact ((both 504 8 (by decide) (.inl (by decide)) (by decide)).wd (by decide)).trans kp.sv.2
    · exact hrax2
    · rw [reg, hcs .rbx rfl]
      exact reg_of hm1 g8
    · rw [reg, hcs .r12 rfl]
      exact (reg_of hm1 g5).trans ((eval_ptr rfl 648).trans (f8_at hs 640))
    · exact ((both 16 8 (by decide) (.inl (by decide)) (by decide)).wd (by decide)).trans hX.w16
    · exact (u32s3_of (both 520 4 (by decide) (.inl (by decide)) (by decide))
        (both 524 4 (by decide) (.inl (by decide)) (by decide))
        (both 528 4 (by decide) (.inl (by decide)) (by decide))).trans hX.row

end

end X86.Pilot.ExecScalarsJumpStep5
