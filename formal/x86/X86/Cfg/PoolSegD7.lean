module

public import X86.Cfg.PoolSegD6
public import X86.Cfg.PoolSegDWalks2

/-!
# The dispatcher's segments: the prologue

`seg_dStart`: from `dispatch`'s entry (the pushes, `subq $88`, `cmpb $0, %fs:IN_TASK` and its `jne`, the arguments
saved, `movb $1, %fs:IN_TASK`) to the load of `NUM_THREADS` (14).
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool X86.Code.F.Stable_parallel_dispatch_b14088d6

@[expose] public section

theorem wD0_ok : (writesWithin wD0.S0 (limD [(96, 144)]) && wD0.S0.reg .rsp == some (.ptr 0 8) &&
    wD0.S0.regions == [152] && keepsR wD0.S0 [.rdi, .rsi, .rdx] &&
    loadSym wD0.S0.mem 0 96 8 == .reg .rbx && loadSym wD0.S0.mem 0 104 8 == .reg .r12 &&
    loadSym wD0.S0.mem 0 112 8 == .reg .r13 && loadSym wD0.S0.mem 0 120 8 == .reg .r14 &&
    loadSym wD0.S0.mem 0 128 8 == .reg .r15 && loadSym wD0.S0.mem 0 136 8 == .reg .rbp) = true := by
  decide +kernel

theorem wD9_ok : (writesWithin wD9.S1 (limD []) && wD9.S1.reg .rsp == some (.ptr 0 8) &&
    keepsR wD9.S1 [.rdi] && wD9.S1.reg .rbx == some (.reg .rsi) && wD9.S1.reg .r13 == some (.reg .rdx) &&
    wD9.S1.reg .r14 == some (.reg .rdi)) = true := by decide +kernel

theorem dcode8 : code.drop 8 = Sym.cmpbFsD inTaskLabel :: code.drop 9 := by rfl

theorem dcode13 : code.drop 13 = Sym.movbFsD inTaskLabel 1 :: code.drop 14 := by rfl

section
variable [XHost]

/-- The prologue's writes are the dispatcher's. -/
theorem dlo144 {c : Ctx} (h : DFr c) {a : BitVec 64} (ha : (dB c).toNat ≤ a.toNat ∧ a.toNat < (dB c).toNat + 144) :
    dW c a := by
  have := h.bN
  have := h.D
  have := h.lo
  refine .inl ((inRange_iff ?_).mpr ⟨?_, ?_⟩) <;>
    simp only [stackWin, toNat_below h.lo] <;> omega


theorem covP {c : Ctx} (h : DFr c) (s : MachineState) (ret : BitVec 64) : CovOk (dEnv c s ret) (dW c) okP := by
  intro i d S S' x a hok hw
  have hnw := h.nw
  unfold NoWrap at hnw
  have hr := written_range (lo := 0) (hi := 144) hok (dEnv_r0 c s ret) (by unfold NoWrap; omega) (by decide) hw
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hr
  exact dlo144 h ⟨by omega, by omega⟩

theorem dS0_match {c : Ctx} (h : DFr c) {s : MachineState} (ret : BitVec 64) (hrsp : rq s .rsp = rspOf c.m0) :
    Match (dEnv c s ret) dS0 s.data := by
  refine match_init (fun _ _ ↦ rfl) (fun r v hv ↦ ?_) rfl (fun r n hr ↦ ?_) (fun _ _ h ↦ by cases h)
    (fun _ _ h ↦ by cases h) (fun _ _ _ h ↦ by cases h) rfl (fun _ ↦ rfl) rfl
  · simp only [List.lookup] at hv
    split at hv
    · rename_i he
      cases hv
      rw [reg_beq _ _ he]
      refine hrsp.trans (Eq.trans ?_ (eval_ptr (dEnv_r0 c s ret) 144).symm)
      rw [← dB_rsp h (o := 0) (by omega), BitVec.sub_zero]
    · cases hv
  · rcases r with _ | r
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
      exact ⟨dB c, by rw [← hr]; rfl⟩
    · simp at hr

/-- `dframe` for the prologue's writes, below the return address. -/
theorem dframe144 {c : Ctx} {s st' : MachineState} {ret : BitVec 64} {S' : SState} (h : DFr c)
    (hm : Match (dEnv c s ret) S' st'.data) (hwf : (dEnv c s ret).WF) (hw : writesWithin S' (limD [(96, 144)]) = true) :
    DOut c [(96, 144)] s st' := by
  have hnw := h.nw
  unfold NoWrap at hnw
  refine (X86.Match.sameOutside_lim hm hwf hw (dEnv_r0 c s ret) h.nw (by decide)).mono fun a ⟨p, hp, ha⟩ ↦ ?_
  simp only [limD, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  dsimp only at ha
  refine ⟨(96, 144), by simp, ?_⟩
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at ha
  dsimp only
  omega

end

variable [Host]

section
variable {c : Ctx} (hc : CtxOk c) (hp : Placed code c.kd)
include hc hp

/-- **`movb $1, %fs:IN_TASK`** (13): `IN_TASK` set, the frame kept. -/
theorem dset13 {m : MachineData} (hB : DBase c 0 0 ⟨m, dA c.toEnv 13⟩) :
    letI : XHost := xhOf ‹_›
    lstepP c.toEnv (dW c) (fun _ ↦ True) ⟨m, dA c.toEnv 13⟩
      (fun st ↦ st.pc = dA c.toEnv 14 ∧ st.data.regs = m.regs ∧ DBase c 0 1 st) := by
  letI : XHost := xhOf ‹_›
  have hdp := infix_at hp dcode13
  have hfs : m.regs.fsBase = c.m0.regs.fsBase := hB.fs
  have hIT : Sym.fsAddr m inTaskLabel = inTaskOf c.m0.regs.fsBase.toBitVec := by
    unfold Sym.fsAddr inTaskOf; rw [hfs]
  have hb : (m.dmem.get? (Sym.fsAddr m inTaskLabel)).isSome := by
    have h1 : m.dmem.get? (Sym.fsAddr m inTaskLabel) = some 0 := hB.inTask
    rw [h1]; rfl
  have hchg : ∀ p, p ≠ inTaskOf c.m0.regs.fsBase.toBitVec →
      (Mem.storeInt m.dmem (Sym.fsAddr m inTaskLabel) 1 (((1 : Int64).toBitVec.truncate 8).toInt)).get? p =
        m.dmem.get? p := by
    intro p hp
    rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]
    refine Classical.byContradiction fun hne ↦ hp ?_
    have hin := storeInt_ne (by decide) hne
    unfold InRange at hin
    rw [← hIT]
    bv_omega
  have hwinne : ∀ p, InRange (stackWin c.D c.m0) (c.D + 8) p → p ≠ inTaskOf c.m0.regs.fsBase.toBitVec :=
    fun p hp e ↦ hc.winIT (e ▸ hp)
  refine lstepP_step1 hdp (.inl ⟨13, by decide, rfl⟩) rfl
    (step_movbFs hdp hb ⟨fun p hp ↦ hchg p fun e ↦ hp (.inr (.inl e)), trivial, rfl, rfl, ?_⟩)
  have hld : ∀ o, o ≤ c.D → Mem.loadInt (Mem.storeInt m.dmem (Sym.fsAddr m inTaskLabel) 1
      (((1 : Int64).toBitVec.truncate 8).toInt)) (rspOf c.m0 - BitVec.ofNat 64 o) 8 =
      Mem.loadInt m.dmem (rspOf c.m0 - BitVec.ofNat 64 o) 8 := fun o ho ↦
    loadInt_congr' fun j hj ↦ hchg _ (hwinne _ (inWin ho hj))
  refine ⟨hB.rsp, fun k hk ↦ ?_, ?_, hB.fs, hB.df, ?_⟩
  · unfold mq
    rw [show Mem.loadInt _ _ 8 = _ from hld _ (by have := hc.D; omega)]
    exact hB.saved k hk
  · unfold mq
    have := hld 0 (by omega)
    rw [BitVec.sub_zero] at this
    rw [show Mem.loadInt _ _ 8 = _ from this]
    exact hB.ret
  · unfold inTaskIs
    show (Mem.storeInt m.dmem (Sym.fsAddr m inTaskLabel) 1 (((1 : Int64).toBitVec.truncate 8).toInt)).get?
      (Sym.fsAddr m inTaskLabel) = some 1
    rw [X86.Sym.get?_storeInt m.dmem (Sym.fsAddr m inTaskLabel) (Sym.fsAddr m inTaskLabel) 1
      (((1 : Int64).toBitVec.truncate 8).toInt) (by decide), BitVec.sub_self,
      ite_t (by decide : (0#64).toNat < 1)]
    decide

theorem seg_dStart (s : MachineState) (hpc : s.pc = dA c.toEnv 0) (hregs : s.data.regs = c.m0.regs)
    (hdf : s.data.df = false) (hit : inTaskIs s 0) (hdi : rq s .rdi = BitVec.ofNat 64 c.F.n)
    (hsi : rq s .rsi = c.F.fn.toBitVec) (hdx : rq s .rdx = c.F.data)
    (hwin : ∀ p, InRange (stackWin c.D c.m0) (c.D + 8) p → s.data.dmem.get? p = c.m0.dmem.get? p) :
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c .entry 14, dW c, fun _ ↦ True⟩ := by
  letI : XHost := xhOf ‹_›
  have h := dFr_of hc
  have hrsp : rq s .rsp = rspOf c.m0 := by simp only [rq, rspOf, hregs]
  have hfs0 : s.data.regs.fsBase = c.m0.regs.fsBase := by rw [hregs]
  have hbN := h.bN
  have hD := h.D
  have hlo := h.lo
  have htop := h.top
  have hdb : ∀ i, i < 152 → InRange (stackWin c.D c.m0) (c.D + 8) (dB c + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [inRange_iff (by simp only [stackWin, toNat_below h.lo]; omega), toNat_add_ofNat _ _ (by omega)]
    simp only [stackWin, toNat_below h.lo]
    omega
  have hmap : Mapped s.data.dmem (dB c) 152 := fun i hi ↦ by
    rw [hwin _ (hdb i hi)]
    have hm0 := hc.dstk.2.2
    have e : dB c + BitVec.ofNat 64 i = rspOf c.m0 - BitVec.ofNat 64 c.D + BitVec.ofNat 64 (c.D - 144 + i) := by
      apply BitVec.eq_of_toNat_eq
      have h1 : (rspOf c.m0 - BitVec.ofNat 64 c.D).toNat = (rspOf c.m0).toNat - c.D := toNat_below h.lo
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), h1]
      omega
    rw [e]
    exact hm0 _ (by omega)
  have hwf := dEnv_wf h hmap 0
  ok_split wD0_ok with hw0 hrsp0 hrg0 hk0 h96 h104 h112 h120 h128 h136
  have hlen : code.length = 211 := by decide +kernel
  refine ev_lstep (walkC_then hp (fun j hj ↦ .inl ⟨j, by omega, rfl⟩) (covP h s 0)
    (fun _ _ _ _ _ _ _ _ _ _ _ ↦ trivial) wD0 hwf ⟨trivial, trivial⟩ (fun a hw ↦ (written_nil rfl hw).elim) hpc
    (dS0_match h 0 hrsp) rfl ⟨fun st1 ⟨hm1, _, hpc1⟩ hfs1 ↦ ?_, trivial⟩)
  have hr0 : (wD0.S0.regions)[0]? = some 152 := by rw [hrg0]; rfl
  have hf1 := dframe144 h hm1 hwf hw0
  have sv : ∀ o (q : Reg64), o + 8 ≤ 152 → loadSym wD0.S0.mem 0 o 8 = .reg q →
      mq st1 (dB c + BitVec.ofNat 64 o) = some ((c.m0.regs.get64 q).toNat : Int) := fun o q ho hq ↦ by
    unfold mq
    rw [show dB c = (dEnv c s 0).base 0 from (Env.base_eq (dEnv_r0 c s 0)).symm, hm1.read hwf hr0 ho (by omega), hq]
    show some ((s.data.regs.get64 q).toNat : Int) = _
    rw [hregs]
  have hB1 : DBase c 0 0 st1 := by
    refine ⟨(rq_ptr hm1 hrsp0).trans ((dB_add c).trans (BitVec.sub_zero _).symm), fun k hk ↦ ?_, ?_,
      hfs1.trans hfs0, hm1.df.trans hdf, ?_⟩
    · rw [dB_rsp h (by omega)]
      obtain _ | _ | _ | _ | _ | _ | k := k
      · exact sv 136 _ (by omega) h136
      · exact sv 128 _ (by omega) h128
      · exact sv 120 _ (by omega) h120
      · exact sv 112 _ (by omega) h112
      · exact sv 104 _ (by omega) h104
      · exact sv 96 _ (by omega) h96
      · omega
    · unfold mq
      rw [show rspOf c.m0 = dB c + BitVec.ofNat 64 144 by rw [← dB_rsp h (o := 0) (by omega), BitVec.sub_zero],
        DOut.loadInt h hf1 (by omega) (by decide)]
      refine loadInt_congr' fun j hj ↦ hwin _ ?_
      rw [show dB c + BitVec.ofNat 64 144 + BitVec.ofNat 64 j = dB c + BitVec.ofNat 64 (144 + j) by
        rw [BitVec.add_assoc, BitVec.ofNat_add]]
      exact hdb _ (by omega)
    · unfold inTaskIs
      rw [hfs1, ← hit]
      unfold inTaskIs at hit
      rw [hfs0] at hit ⊢
      refine hf1 _ fun ⟨p, hp, h1, h2⟩ ↦ hc.winIT ((inRange_iff ?_).mpr ⟨?_, ?_⟩)
      all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      all_goals subst hp
      all_goals simp only [stackWin, toNat_below h.lo]
      all_goals omega
  have hmap1 : Mapped st1.data.dmem (dFrame c - 8#64) 152 := fun i hi ↦ hm1.kept hwf _ (hmap i hi)
  have hk1 : ∀ q ∈ [Reg64.rdi, .rsi, .rdx], rq st1 q = rq s q := fun q hq ↦ rq_keep hm1 hk0 hq
  obtain ⟨m1, pc1⟩ := st1
  simp only [Stop.Ok] at hpc1
  subst hpc1
  have hdp := infix_at hp dcode8
  have hb : m1.dmem.get? (Sym.fsAddr m1 inTaskLabel) = some 0 := by
    have := hB1.inTask
    unfold inTaskIs inTaskOf at this
    unfold Sym.fsAddr
    exact this
  refine .step _ (fun st ↦ ∃ f : StatusFlags, f.zf = true ∧ st = ⟨{ m1 with status := f }, dA c.toEnv 9⟩)
    (lstepP_step1 hdp (.inl ⟨8, by decide, rfl⟩) rfl
      (step_cmpbFs0 hdp hb fun f hz ↦ ⟨fun _ _ ↦ rfl, trivial, f, hz, rfl⟩)) ?_
  rintro _ ⟨f, hz, rfl⟩
  have hB2 : DBase c 0 0 ⟨{ m1 with status := f }, dA c.toEnv 9⟩ :=
    ⟨hB1.rsp, hB1.saved, hB1.ret, hB1.fs, hB1.df, hB1.inTask⟩
  ok_split wD9_ok with hw9 hrsp9 hk9 hbx9 h139 h149
  have hwf2 := dEnv_wf (s := ⟨{ m1 with status := f }, dA c.toEnv 9⟩) h hmap1 0
  refine dsegP (s := ⟨{ m1 with status := f }, dA c.toEnv 9⟩) h hp rfl hmap1 hB2.rsp0 (L := []) (by simp) 0 wD9
    ⟨trivial, trivial, trivial⟩
    ⟨fun st3 ⟨_, hcs, _⟩ _ ↦ ?_, fun st3 ⟨hm3, _, hpc3⟩ hfs3 ↦ ?_, trivial⟩
  · simp only [CondsOk, AllOf, and_true, SBool.eval, dEnv, Env.ofMachine, hz] at hcs
    cases hcs
  have hf3 := dframe h hm3 hwf2 (by decide) hw9
  have hB3 := DBase.leaf h hc.winIT hB2 hm3 hf3 (by decide) hfs3 (.inl rfl) hrsp9
  have hmap3 : Mapped st3.data.dmem (dFrame c - 8#64) 152 := fun i hi ↦ hm3.kept hwf2 _ (hmap1 i hi)
  have r1 : rq st3 .rbx = c.F.fn.toBitVec := (rq_reg hm3 hbx9).trans ((hk1 .rsi (by simp)).trans hsi)
  have r2 : rq st3 .r13 = c.F.data := (rq_reg hm3 h139).trans ((hk1 .rdx (by simp)).trans hdx)
  have r3 : rq st3 .r14 = BitVec.ofNat 64 c.F.n := (rq_reg hm3 h149).trans ((hk1 .rdi (by simp)).trans hdi)
  have r4 : rq st3 .rdi = BitVec.ofNat 64 c.F.n :=
    (rq_keep hm3 hk9 (by simp)).trans ((hk1 .rdi (by simp)).trans hdi)
  obtain ⟨m3, pc3⟩ := st3
  simp only [Stop.Ok] at hpc3
  subst hpc3
  refine .step _ _ (dset13 hc hp hB3) ?_
  rintro ⟨m4, pc4⟩ ⟨hpc4, hr4, hB4⟩
  dsimp only at hpc4 hr4
  subst hpc4
  have hr : ∀ q, rq ⟨m4, dA c.toEnv 14⟩ q = rq ⟨m3, Host.addrOf (c.kd + 13)⟩ q := fun q ↦ by
    simp only [rq, hr4]
  exact .done _ ⟨rfl, hB4, (hr _).trans r1, (hr _).trans r2, (hr _).trans r3, (hr _).trans r4⟩

end

end

end X86.Conc.Rel
