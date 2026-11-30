module

public import X86.Pilot.NC10Program
public import X86.Pilot.NC10RgSnap

/-!
# `New_call_10`: the registry through the steps that hold `staged`

From `vec!`'s return to the tail, every cut holds `staged`'s block live (`Stg`), and the steps (`NC10TaskMid.s56`,
`s61`, the stage `stageAll`) are proved for every `AllocModel` instance: run at `RegSnap.snap` of the state's memory,
they keep the registry's bytes (`s56Rg`, `s61Rg`, `stageRg`).
-/

namespace X86.Pilot.NC10Rg

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.RegSnap X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10TaskKit X86.Pilot.NC10RowModel X86.Pilot.NC10RowPre X86.Pilot.NC10RowTab X86.Pilot.NC10RowSteps
open X86.Pilot.NC10RowFin

@[expose] public section

/-- **The stage, at any instance**: `NC10Program`'s row steps. -/
theorem stageAll [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) :
    StageOk X86.Code.F.New_call_10.offset rcv BP :=
  have hp := X86.Code.F.New_call_10.placed h
  have hinv := Spec.at_entry (X86.Code.F.Inv.placed h) X86.Code.F.Inv.entry_at
    (F64Inv.spec (X86.Code.F.Inv.placed h))
  NC10Stage2.stageOk hp (fun _ hb => hb.1) (NC10Row.rowOk
    ⟨row116 hp, pad116 hp (memcpy h), op170 hp, cnt208 hp (fun _ hb => hb.1) (fun _ hb => hb.2.1), disp217 hp,
      kec217 hp (memcpy h), rd335 hp, jmp335 hp hinv, tail393 hp (fun _ hb => hb.1)⟩)

section
variable [AllocModel]

/-! ## Conversions to and from `snap` -/

theorem pre_snap {m : MachineData} (h : Pre m) (S : DataMem) : @Pre (snap S) m :=
  @Pre.mk (snap S) m h.sp h.fMap h.fNw h.df h.cMap h.cNw h.wMap h.wNw h.tMap h.tNw h.csz h.eLe h.big h.wBig h.chMap
    h.chNw h.nchPos h.colMap h.colNw h.colLen h.fC h.fW h.fT h.fCh h.fCol h.fR h.rC h.rW h.rT h.rCh h.rCol h.colC
    h.colW h.colT h.colCh h.colX

theorem ro_snap {m : MachineData} {a : BitVec 64} {n : Nat} (h : RO m a n) (S : DataMem) : @RO (snap S) m a n :=
  @RO.mk (snap S) m a n h.map h.nw h.win h.reg h.col

theorem bp_snap [XHost] {m : MachineData} (h : BP m) (S : DataMem) : @BP (snap S) _ m :=
  ⟨h.1, @BPr.mk (snap S) _ m (fun x hx => ro_snap (h.2.1.ro x hx) S) h.2.1.apart h.2.1.tab h.2.1.width
    h.2.1.rowsLen h.2.1.cnt h.2.1.chunk h.2.1.pcfp h.2.1.opnd h.2.1.skLt h.2.1.padPos h.2.1.skPad h.2.1.skEnd
    h.2.1.padLen h.2.1.pcLt h.2.1.tag h.2.1.odd h.2.1.outLen (fun q hq => ro_snap (h.2.1.cells q hq) S)
    h.2.1.cellOk h.2.1.lab, h.2.2⟩

theorem stg_snap {m : MachineData} {d : DataMem} {c p : BitVec 64} (h : Stg m d c p) : @Stg (snap d) m d c p :=
  @Stg.mk (snap d) m d c p h.ge h.lt fun hc => by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.blk hc
    exact ⟨a1, a2, a3, a4, a5, (congrFun (snap_live (RegEq.refl d)) p).trans a6⟩

theorem stg_back {S : DataMem} {m : MachineData} {d : DataMem} {c p : BitVec 64} (h : @Stg (snap S) m d c p)
    (hc : c ≠ 0) : Stg m d c p ∧ RegEq S d := by
  obtain ⟨g1, g2, g3⟩ := h
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := g3 hc
  have hr : RegEq S d := regEq_of_snap a6
  exact ⟨⟨g1, g2, fun _ => ⟨a1, a2, a3, a4, a5, (congrFun (snap_live hr) p).symm.trans a6⟩⟩, hr⟩

/-- `staged`'s capacity is nonzero. -/
theorem c_ne {m : MachineData} {d : DataMem} {c p : BitVec 64} (h : Stg m d c p) (hb : BPc m) : c ≠ 0 := fun e => by
  have h1 := h.ge
  have h2 := hb.wPos
  have h0 : (0 : BitVec 64).toNat = 0 := rfl
  rw [e] at h1
  omega

variable [XHost] {k : Nat} {cv : Cv} {m : MachineData} {t j : Nat} {c p : BitVec 64} {st : MachineState}

theorem at56_snap (h : At56 k cv m t c p st) : @At56 (snap st.data.dmem) _ k cv m t c p st :=
  @At56.mk (snap st.data.dmem) _ k cv m t c p st h.pc h.lo h.hi h.rsp h.rbx h.r12 h.r13 (stg_snap h.stg) h.cf h.frame
    h.done

theorem at61_snap (h : At61 k cv m t c p st) : @At61 (snap st.data.dmem) _ k cv m t c p st :=
  @At61.mk (snap st.data.dmem) _ k cv m t c p st h.pc h.lo h.hi h.rsp h.rax h.rbp h.r12 h.r13 (stg_snap h.stg) h.cf
    h.frame h.done

theorem at86_snap (h : At86 k cv m t j c p st) : @At86 (snap st.data.dmem) _ k cv m t j c p st :=
  @At86.mk (snap st.data.dmem) _ k cv m t j c p st h.pc h.lo h.hi h.jlt h.rsp h.rax h.r12 h.r13 h.rbp (stg_snap h.stg)
    h.cf h.frame h.done h.cur

variable {S : DataMem}

theorem at61_back (h : @At61 (snap S) _ k cv m t c p st) (hc : c ≠ 0) :
    At61 k cv m t c p st ∧ RegEq S st.data.dmem := by
  obtain ⟨a_pc, a_lo, a_hi, a_rsp, a_rax, a_rbp, a_r12, a_r13, a_stg, a_cf, a_frame, a_done⟩ := h
  have r := stg_back a_stg hc
  exact ⟨⟨a_pc, a_lo, a_hi, a_rsp, a_rax, a_rbp, a_r12, a_r13, r.1, a_cf, a_frame, a_done⟩, r.2⟩

theorem at86_back (h : @At86 (snap S) _ k cv m t j c p st) (hc : c ≠ 0) :
    At86 k cv m t j c p st ∧ RegEq S st.data.dmem := by
  obtain ⟨a_pc, a_lo, a_hi, a_jlt, a_rsp, a_rax, a_r12, a_r13, a_rbp, a_stg, a_cf, a_frame, a_done, a_cur⟩ := h
  have r := stg_back a_stg hc
  exact ⟨⟨a_pc, a_lo, a_hi, a_jlt, a_rsp, a_rax, a_r12, a_r13, a_rbp, r.1, a_cf, a_frame, a_done, a_cur⟩, r.2⟩

theorem atTail_back (h : @AtTail (snap S) _ k cv m t c p st) (hc : c ≠ 0) :
    AtTail k cv m t c p st ∧ RegEq S st.data.dmem := by
  obtain ⟨a_pc, a_lo, a_hi, a_rsp, a_r12, a_r13, a_stg, a_cf, a_frame, a_done⟩ := h
  have r := stg_back a_stg hc
  exact ⟨⟨a_pc, a_lo, a_hi, a_rsp, a_r12, a_r13, r.1, a_cf, a_frame, a_done⟩, r.2⟩

theorem at464_back (h : @At464 (snap S) _ k cv m t c p st) (hc : c ≠ 0) :
    At464 k cv m t c p st ∧ RegEq S st.data.dmem := by
  obtain ⟨a_pc, a_lo, a_hi, a_rsp, a_r12, a_r13, a_stg, a_cf, a_frame, a_done⟩ := h
  have r := stg_back a_stg hc
  exact ⟨⟨a_pc, a_lo, a_hi, a_rsp, a_r12, a_r13, r.1, a_cf, a_frame, a_done⟩, r.2⟩

end

/-! ## The steps keeping the registry's bytes -/

section
variable [AllocModel] [XHost] {k : Nat} {cv : Cv} {m : MachineData} {t : Nat} {c p : BitVec 64}

theorem s56Rg (hp : Placed X86.Code.F.New_call_10.code k) (hpre : Pre m) (hc : c ≠ 0) (st : MachineState)
    (hT : At56 k cv m t c p st) :
    Eventually (stepX) (fun st' => At61 k cv m t c p st' ∧ RegEq st.data.dmem st'.data.dmem) st :=
  Eventually.mono (@NC10TaskMid.s56 (snap st.data.dmem) _ _ hp _ _ (pre_snap hpre _) _ _ _ st (at56_snap hT))
    fun _ h => at61_back h hc

theorem s61Rg (hp : Placed X86.Code.F.New_call_10.code k) (hpre : Pre m) (hc : c ≠ 0) (st : MachineState)
    (hT : At61 k cv m t c p st) :
    Eventually (stepX) (fun st' => (At86 k cv m t 0 c p st' ∨ AtTail k cv m t c p st') ∧
      RegEq st.data.dmem st'.data.dmem) st :=
  Eventually.mono (@NC10TaskMid.s61 (snap st.data.dmem) _ _ hp _ _ (pre_snap hpre _) _ _ _ st (at61_snap hT))
    fun _ h => h.elim (fun h => have r := at86_back h hc; ⟨.inl r.1, r.2⟩)
      fun h => have r := atTail_back h hc; ⟨.inr r.1, r.2⟩

/-- **One stage**, the registry's bytes kept. -/
theorem stageRg (h : Host.prog = X86.Code.prog) (hpre : Pre m) (hbp : BP m) {j : Nat} (st : MachineState)
    (hA : At86 X86.Code.F.New_call_10.offset rcv m t j c p st) :
    Eventually (stepX) (fun st' => (At86 X86.Code.F.New_call_10.offset rcv m t (j + 1) c p st' ∨
      At464 X86.Code.F.New_call_10.offset rcv m t c p st') ∧ RegEq st.data.dmem st'.data.dmem) st :=
  have hc := c_ne hA.stg hbp.1
  Eventually.mono (@stageAll _ (snap st.data.dmem) h m (pre_snap hpre _) (bp_snap hbp _) t j c p st
      (at86_snap hA))
    fun _ h => h.elim (fun h => have r := at86_back h hc; ⟨.inl r.1, r.2⟩)
      fun h => have r := at464_back h hc; ⟨.inr r.1, r.2⟩

/-- **The stage loop**, the registry's bytes kept. -/
theorem stagesRg (h : Host.prog = X86.Code.prog) (hpre : Pre m) (hbp : BP m) {j : Nat} (st : MachineState)
    (hA : At86 X86.Code.F.New_call_10.offset rcv m t j c p st) :
    Eventually (stepX) (fun st' => At464 X86.Code.F.New_call_10.offset rcv m t c p st' ∧
      RegEq st.data.dmem st'.data.dmem) st :=
  Sym.loop (Q := fun st' => At464 X86.Code.F.New_call_10.offset rcv m t c p st' ∧
      RegEq st.data.dmem st'.data.dmem)
    (fun n s => ∃ j, (At86 X86.Code.F.New_call_10.offset rcv m t j c p s ∧ RegEq st.data.dmem s.data.dmem) ∧
      n = nst m t - j)
    (fun _ s ⟨j, ⟨hJ, r⟩, hn⟩ => Eventually.mono (stageRg h hpre hbp s hJ) fun _ ⟨h', r'⟩ => h'.elim
      (fun hJ' => .inr ⟨nst m t - (j + 1), by have := hJ.jlt; have := hJ'.jlt; omega, j + 1, ⟨hJ', r.trans r'⟩,
        rfl⟩)
      fun h' => .inl ⟨h', r.trans r'⟩)
    ⟨j, ⟨hA, RegEq.refl _⟩, rfl⟩

end

end

end X86.Pilot.NC10Rg
