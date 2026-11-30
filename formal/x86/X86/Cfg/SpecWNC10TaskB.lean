module

public import X86.Cfg.SpecWNC10TaskA

/-!
# `FillCtx::fill`'s pool task, every step's writes confined: a task's tail and the contract from a stage

The pilot's `fin469`, `tail` (`free`'s window: its stack and `staged`'s buffer), the task and stage loops and the
contract over `wstepX Alloc.Reg (Wt m)`, given one stage (`StageOkW`).
-/

@[expose] public section

namespace X86.Pilot.NC10TaskTail

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10Entry
  X86.Pilot.NC10TaskWalks X86.Pilot.NC10TaskKit X86.Pilot.NC10TaskCall

section
variable [AllocModel] [XHost]

/-- **After `free`** (directive 469): the next task's head or the return. -/
theorem fin469W {k : Nat} (hp : Placed code k) {cv : Cv} {m : MachineData} (hpre : Pre m) {t : Nat} {c p : BitVec 64}
    (st : MachineState) (hF : AtFin cv m t c p st.data) (hpc : st.pc = Host.addrOf (k + 469)) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => At39 k cv m (t + 1) st' ∨ AtRet cv m st') st := by
  obtain ⟨g0, g1, g2⟩ := geo hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre
  have hk : Kept m.dmem st.data.dmem := hF.cf.kept
  have hb := t1_lt hpre hF.hi
  let E := Env.ofMachine st.data [(G m, 392)] (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨fm.of_kept hk, fn⟩] [g0, g1, g2]
  have hm : Match E S464b st.data := by match_with using [S464b] [hF.rsp] [g0, g1, g2]
  have h144 : E.load 0 144 8 = m.regs.get64 .rdx :=
    (load_eq (r := 0) rfl (fm.of_kept hk) (by decide)).trans
      (hF.cf.words (144, m.regs.get64 .rdx) (by simp [wsL, wsT, wsE]))
  have h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 t := hF.r12
  ok_split w469b_ok with c0 c1
  walk_openWX hp w469b hwf (allWithin_box w469b w469b_w (r := 0) (lo := 0) (hi := 384) rfl (by decide) (covG hpre)) hpc
      hm [h144, h12] [hb] as st1 hm1 hc1 hpc1
  · have hne : t + 1 ≠ (m.regs.get64 .rdx).toNat := by leaf_only hc1 [h144, h12] [hb]
    exact .done _ (.inl (fin39 hpre hF hwf hm1 c0 hpc1 hne))
  · have heq : t + 1 = (m.regs.get64 .rdx).toNat := by leaf_only hc1 [h144, h12] [hb]
    exact .done _ (.inr (finRet hpre hF hwf hm1 c1 hpc1 heq))

end

end X86.Pilot.NC10TaskTail

namespace X86.Pilot.NC10TaskFree

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10Entry
  X86.Pilot.NC10TaskWalks X86.Pilot.NC10TaskKit X86.Pilot.NC10TaskCall X86.Pilot.NC10TaskTail

section
variable [AllocModel] [XHost]

/-- **The task's tail**: `staged` freed, the next task's head or the return. -/
theorem tailW {k : Nat} (hp : Placed code k) (hfree : SpecWX Alloc.Reg (Labels.label "free") Alloc.FreePre Alloc.OldWin
    Alloc.FreePost)
    {cv : Cv} {m : MachineData} (hpre : Pre m) {t : Nat} {c p : BitVec 64} (st : MachineState)
    (hT : AtTail k cv m t c p st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => At39 k cv m (t + 1) st' ∨ AtRet cv m st') st := by
  obtain ⟨g0, g1, g2⟩ := geo hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre
  have hk : Kept m.dmem st.data.dmem := hT.cf.kept
  have hb := t1_lt hpre hT.hi
  have hF : AtFin cv m t c p st.data := ⟨hT.lo, hT.hi, hT.rsp, hT.r12, hT.r13, hT.cf, hT.frame, hT.done⟩
  let E := Env.ofMachine st.data [(G m, 392)] (fun _ => 0) (Host.addrOf (k + 469)).toBitVec
  have hwf : E.WF := by
    env_with [⟨fm.of_kept hk, fn⟩] [g0, g1, g2]
  have hm : Match E S464b st.data := by match_with using [S464b] [hT.rsp] [g0, g1, g2]
  have hW : ∀ o v, (o, v) ∈ wsL m t c p → E.load 0 o 8 = v := fun o v h =>
    (load_eq (r := 0) rfl (fm.of_kept hk) (by have := wsL_off h; omega_only [this])).trans (hT.cf.words _ h)
  have h144 := hW 144 (m.regs.get64 .rdx) (by simp [wsL, wsT, wsE])
  have h312 := hW 312 c (by simp [wsL])
  have h320 := hW 320 p (by simp [wsL])
  have h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 t := hT.r12
  ok_split w464b_ok with a0 a1 a2cs a2di a2sp a2ww a2rg
  walk_openWX hp w464b hwf (allWithin_box w464b w464b_w (r := 0) (lo := 0) (hi := 384) rfl (by decide) (covG hpre))
      hT.pc hm [h144, h312, h12] [hb] as st1 hm1 hc1 hpc1
  · have hne : t + 1 ≠ (m.regs.get64 .rdx).toNat := by leaf_only hc1 [h144, h312, h12] [hb]
    exact .done _ (.inl (fin39 hpre hF hwf hm1 a0 hpc1 hne))
  · have heq : t + 1 = (m.regs.get64 .rdx).toNat := by leaf_only hc1 [h144, h312, h12] [hb]
    exact .done _ (.inr (finRet hpre hF hwf hm1 a1 hpc1 heq))
  have hc0 : c.toNat ≠ 0 := by leaf_only hc1 [h312] []
  have hc0' : c ≠ 0 := fun h => hc0 (by rw [h]; rfl)
  obtain ⟨hp0, pnw, pmap, pap, pnone, plive⟩ := hT.stg.blk hc0'
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hkm1 : Kept m.dmem st1.data.dmem := hk.trans hk1
  have hfw1 := frR hm1 hwf a2ww (r := 0) rfl rfl
  have hl1 := live_walk hpre (by decide) hfw1
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 0 := by reg_fast [] []
  have hsp1' : (rspOf st1.data).toNat = (G m).toNat := by rw [hsp1, BitVec.add_zero]
  have hrdi : reg st1.data .rdi = p := by
    show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 a2di]
    exact h320
  have hcf1 : CallFrame m (G m) (wsL m t c p) st1.data :=
    CallFrame.walk1 hT.cf hm1 hwf a2ww (r := 0) (sz := 392) rfl (by simp [wordsAvoid, wsL, wsT, wsE, wsX])
      (by decide)
  have gW := g1
  unfold WIN at gW
  have fR := hpre.fR
  unfold Apart at fR
  have eWin : (Alloc.win st1.data).toNat = (G m).toNat - stack := by
    unfold Alloc.win
    rw [toNat_below (by rw [hsp1']; omega_only [gW]), hsp1']
  obtain ⟨wM, wNw⟩ := part_ok hpre.fMap hpre.fNw hkm1 (b := Alloc.win st1.data) (n := stack + 8)
    (by rw [eWin]; omega_only [gW]) (by rw [eWin]; omega_only [gW, g1])
  have wM0 : Mapped m.dmem (Alloc.win st1.data) (stack + 8) :=
    mapped_sub hpre.fMap hpre.fNw (by rw [eWin]; omega_only [gW]) (by rw [eWin]; omega_only [gW, g1])
  have hfr : Fresh m.dmem st.data.dmem p (8 * c.toNat) := ⟨pnw, pnone, pmap, pap⟩
  have hn8 : 0 < 8 * c.toNat := by omega_only [hc0]
  have hP : FreePre st1.data := by
    refine ⟨⟨by rw [hsp1']; omega_only [gW], wM, wNw, by unfold Apart; rw [eWin]; omega_only [fR, gW, g1],
      hm1.df.trans (hT.cf.df.trans hpre.df)⟩, .inr ⟨8 * c.toNat, ?_⟩⟩
    rw [hrdi]
    exact ⟨(hl1 p).trans plive, pmap.of_kept hk1, pnw, pap,
      AllocZeroed.fresh_apart hfr hn8 wM0 (by omega_only []) wNw⟩
  have hapG : Apart p (8 * c.toNat) (G m) 392 := AllocZeroed.fresh_apart hfr hn8 fm (by decide) fn
  have hlv : live st1.data.dmem (reg st1.data .rdi) = some (8 * c.toNat) := by rw [hrdi, hl1]; exact plive
  have hnz : reg st1.data .rdi ≠ 0 := by rw [hrdi]; exact hp0
  refine CallFrame.freeWX hcf1 hpc1 hfree hP (freeWin hrdi hlv pnone fun q h => wtIn hpre (wNw.mono (by omega_only []))
      (by rw [eWin]; omega_only [gW])
      (by rw [eWin]; omega_only [gW, g1]) h) (X := fun q => InRange (reg st1.data .rdi) (8 * c.toNat) q ∨
    InRange base size q ∨ InRange (Alloc.win st1.data) stack q) (Rf := InRange (reg st1.data .rdi) (8 * c.toNat))
    (fun d' hq => ?_) (fun q hq j hj hx => ?_) fun st2 hpc2 hsp2 hq hcfo hcs2 => ?_
  · have h := hq.2 (8 * c.toNat) hlv hnz
    exact ⟨h.2.2.2.1, h.2.2.2.2⟩
  · have ho := wsL_off hq
    rcases hx with h | h | h
    · rw [hrdi] at h
      exact hapG.notIn pnw fn (o := q.1) (w := 8) (Nat.le_refl _) (by omega_only [ho]) hj h
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      exact g_reg hpre (by omega_only [ho, hj]) h
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      exact g_not hpre (by omega_only [ho, hj]) (wNw.mono (by omega_only []))
        (by rw [eWin]; omega_only [ho, hj, gW]) h
  obtain ⟨-, -, -, hfr2, -⟩ := hq.2 (8 * c.toNat) hlv hnz
  have hinP : ∀ q, InRange (reg st1.data .rdi) (8 * c.toNat) q → m.dmem.get? q = none := fun q h => by
    rw [hrdi] at h
    have e : p + BitVec.ofNat 64 (q - p).toNat = q := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [← e]
    exact pnone _ h
  have hkm2 : Kept m.dmem st2.data.dmem := fun q hq0 =>
    hcfo.kept q (fun hr => by rw [hinP q hr] at hq0; exact absurd hq0 (by decide)) hq0
  have hNc : ∀ q, ((∃ p ∈ [((0 : Nat), (0 : Nat), (8 : Nat))], (G m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (G m).toNat + p.2.2) ∨ (InRange (reg st1.data .rdi) (8 * c.toNat) q ∨ InRange base size q ∨
      InRange (Alloc.win st1.data) stack q)) → Nc m q := by
    rintro q (h | h | h | h)
    · exact nc_frR hpre (by decide) h
    · exact .inr (.inr (hinP q h))
    · exact .inr (.inl h)
    · exact nc_in hpre (wNw.mono (by omega_only [])) (by rw [eWin]; omega_only [gW]) (by rw [eWin]; omega_only [gW])
        h
  have hft := hfw1.trans hfr2
  exact fin469W hp hpre st2 ⟨hT.lo, hT.hi, rsp_back hsp1 hsp2,
    by show st2.data.regs.get64 .r12 = _; reg_fast [hT.r12] [],
    by show st2.data.regs.get64 .r13 = _; reg_fast [hT.r13] [], CallFrame.rebase hcfo rfl hkm2,
    (hT.frame.trans hft).mono fun q h => h.elim id fun h => nc_xt (hNc q h),
    fun t' h1 h2 => done_keep hpre ⟨h1, by have := hT.hi; omega_only [this, h2]⟩ (hT.done t' h1 h2) hft hNc⟩ hpc2

end

end X86.Pilot.NC10TaskFree

namespace X86.Pilot.NC10Spec

open X86.Sym X86.Alloc X86.AllocModel X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10Entry

section
variable [AllocModel] [XHost]

/-- **The task loop**: from task `t`'s head to the return. -/
theorem tasksW {k : Nat} {cv : Cv} {BP : MachineData → Prop} (htask : TaskOkW k cv BP) {m : MachineData}
    (hpre : Pre m) (hbp : BP m) {t : Nat} (st : MachineState) (hT : At39 k cv m t st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (AtRet cv m) st :=
  Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := AtRet cv m) (fun n st => ∃ t, At39 k cv m t st ∧ n = eOf m - t)
    (fun _ st ⟨t, hT, hn⟩ => Eventually.monoWX (htask m hpre hbp t st hT) fun _ h => h.elim
      (fun hT' => .inr ⟨eOf m - (t + 1), by have := hT.hi; have := hT'.hi; omega, t + 1, hT', rfl⟩) .inl)
    ⟨t, hT, rfl⟩

/-- **The contract**: placed anywhere, the task writes every row `r` of its tasks' columns `k` as `cv m r k` and keeps
everything outside its frame, the registry, fresh bytes and its columns, given one turn of the task loop. -/
theorem specW {k : Nat} (hp : Placed code k) {cv : Cv} {BP : MachineData → Prop} (htask : TaskOkW k cv BP) :
    SpecWX Alloc.Reg (Host.addrOf k) (fun m => Pre m ∧ BP m) Wt (Post cv) := fun _ ⟨hpre, hbp⟩ =>
  Eventually.bindWX (entryW hp cv hpre) fun st h => h.elim (fun h => .done _ h) (tasksW htask hpre hbp st)

end

end X86.Pilot.NC10Spec

namespace X86.Pilot.NC10Task

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10TaskKit
  X86.Pilot.NC10TaskCall X86.Pilot.NC10TaskMid X86.Pilot.NC10TaskFree

section
variable [AllocModel] [XHost]

/-- **The stage loop**: from stage `j`'s head, every stage, to the task's tail. -/
theorem stagesW {k : Nat} {cv : Cv} {BP : MachineData → Prop} (hst : StageOkW k cv BP) {m : MachineData}
    (hpre : Pre m) (hbp : BP m) {t j : Nat} {c p : BitVec 64} (st : MachineState) (h : At86 k cv m t j c p st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (At464 k cv m t c p) st :=
  Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := At464 k cv m t c p) (fun n st => ∃ j, At86 k cv m t j c p st ∧ n = nst
      m t - j)
    (fun _ st ⟨j, hJ, hn⟩ => Eventually.monoWX (hst m hpre hbp t j c p st hJ) fun _ h => h.elim
      (fun hJ' => .inr ⟨nst m t - (j + 1), by have := hJ.jlt; have := hJ'.jlt; omega, j + 1, hJ', rfl⟩) .inl)
    ⟨j, h, rfl⟩

/-- **One task from one stage**: given `from_elem`'s and `free`'s contracts and the stack's alignment from `BP`. -/
theorem taskOk_of_stageOkW {k : Nat} (hp : Placed code k)
    (hfe : SpecWX Alloc.Reg (Labels.label feL) FromElemF64.Pre FromElemF64.Wt FromElemF64.Post)
    (hfree : SpecWX Alloc.Reg (Labels.label "free") Alloc.FreePre Alloc.OldWin Alloc.FreePost) {cv : Cv} {BP :
        MachineData → Prop}
    (hal : ∀ m, BP m → (rspOf m).toNat % 16 = 8) (hst : StageOkW k cv BP) : TaskOkW k cv BP := by
  intro m hpre hbp t st hT
  refine Eventually.bindWX (s39W hp hfe hpre (hal m hbp) st hT) fun st1 ⟨c, p, h1⟩ => ?_
  refine Eventually.bindWX (s56W hp hpre st1 h1) fun st2 h2 => ?_
  refine Eventually.bindWX (s61W hp hpre st2 h2) fun st3 h3 => ?_
  refine Eventually.bindWX (h3.elim (fun h86 => Eventually.monoWX (stagesW hst hpre hbp st3 h86) fun _ h =>
    AtTail.of_464 h) fun h => .done _ h) fun st4 h4 => ?_
  exact tailW hp hfree hpre st4 h4

/-- **The contract** placed anywhere, given one stage (`StageOk`), `from_elem`, `free` and the alignment. -/
theorem specW {k : Nat} (hp : Placed code k) (hfe : SpecWX Alloc.Reg (Labels.label feL) FromElemF64.Pre FromElemF64.Wt
    FromElemF64.Post)
    (hfree : SpecWX Alloc.Reg (Labels.label "free") Alloc.FreePre Alloc.OldWin Alloc.FreePost) {cv : Cv} {BP :
        MachineData → Prop}
    (hal : ∀ m, BP m → (rspOf m).toNat % 16 = 8) (hst : StageOkW k cv BP) :
    SpecWX Alloc.Reg (Host.addrOf k) (fun m => Pre m ∧ BP m) Wt (Post cv) :=
  NC10Spec.specW hp (taskOk_of_stageOkW hp hfe hfree hal hst)

end

end X86.Pilot.NC10Task

end
