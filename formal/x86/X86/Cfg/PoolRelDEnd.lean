module

public import X86.Cfg.PoolRelWkEnd2

/-!
# The dispatcher's task end: the relation after it

`dwin_in`, `dwin_slot`: the dispatcher's task window (its RSP 144 below the entry's) lies in its own window, below
the saved registers and the return address. `dEnd_base`: after the dispatcher's task, its return address the one
its stack held, its frame (`DBase`) at offset 0, the callee-saved registers kept. `RelP.dEnd`: the relation with the
range done, the dispatcher at `d'` (the drain's `observe`, or `done` after the inline task) and no longer busy.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW

@[expose] public section

theorem dwin_in {r : BitVec 64} {S D : Nat} (hD : 152 + S ≤ D) (hr : D ≤ r.toNat) {p : BitVec 64}
    (h : InRange (r - 136#64 - BitVec.ofNat 64 8 - BitVec.ofNat 64 S) (S + 8) p) :
    InRange (r - BitVec.ofNat 64 D) D p := by
  unfold InRange at *
  have hlt : D < 2 ^ 64 := Nat.lt_of_le_of_lt hr r.isLt
  have e : p - (r - BitVec.ofNat 64 D) =
      (p - (r - 136#64 - BitVec.ofNat 64 8 - BitVec.ofNat 64 S)) + BitVec.ofNat 64 (D - 144 - S) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem dwin_slot {r : BitVec 64} {S D o j : Nat} (hD : 152 + S ≤ D) (hr : D ≤ r.toNat) (ho : o ≤ 128)
    (hj : j < 8) :
    ¬ InRange (r - 136#64 - BitVec.ofNat 64 8 - BitVec.ofNat 64 S) (S + 8)
      (r - BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  unfold InRange
  have hlt : D < 2 ^ 64 := Nat.lt_of_le_of_lt hr r.isLt
  have e : r - BitVec.ofNat 64 o + BitVec.ofNat 64 j - (r - 136#64 - BitVec.ofNat 64 8 - BitVec.ofNat 64 S) =
      BitVec.ofNat 64 (144 + S - o + j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e, BitVec.toNat_ofNat]
  omega

variable [Host]

/-- **The dispatcher after its task**: the return address its stack held, its frame at offset 0, the callee-saved
registers the entry's. -/
theorem dEnd_base {c : Ctx} {x : DState} {ps : PS} {a : Aux} {s e : Nat} {t : Thread} {m1 m1' c' : MachineData}
    {σ' : CState} {g' : Ghost}
    (T : TEnd c x ps a c.i0 s e t.cpu (InRange (stackWin c.F.stack t.cpu) (c.F.stack + 8)) m1 m1' σ' g')
    (hB : DBase c 8 1 (locOf x.1.1 x.1.2 c.i0 t)) (hm1 : { t.cpu with dmem := m1.dmem } = m1)
    (hvm : ∀ p, privOf c.F c.m0 t.cpu p → (m1.dmem.get? p).isSome → m1.dmem.get? p = x.1.1.mem.get? p)
    (hrsp' : rspOf m1' = rspOf m1 + 8#64) (hc' : { c' with dmem := m1'.dmem } = m1')
    (hfs : c'.regs.fsBase = t.cpu.regs.fsBase) {t' : Thread} (ht' : t'.cpu = c') :
    retOf m1 = retOf (locOf x.1.1 x.1.2 c.i0 t).data ∧ DBase c 0 1 (locOf σ' g' c.i0 t') ∧
      ∀ r, calleeSaved r = true → c'.regs.get64 r = t.cpu.regs.get64 r := by
  obtain ⟨f, h⟩ := T.rel
  have hc := T.ctx
  have hD := hc.D
  obtain ⟨hD0, -, -⟩ := hc.dstk
  have hrsp : rspOf t.cpu = rspOf c.m0 - 136#64 - BitVec.ofNat 64 8 := hB.rsp
  have hm1r : m1.regs = t.cpu.regs := by have := congrArg MachineData.regs hm1; exact this.symm
  have hm1d : m1.df = t.cpu.df := by have := congrArg MachineData.df hm1; exact this.symm
  have hc'r : c'.regs = m1'.regs := by have e := congrArg MachineData.regs hc'; exact e
  have hc'd : c'.df = m1'.df := by have e := congrArg MachineData.df hc'; exact e
  obtain ⟨hsave, hdf⟩ := hc.fam s e m1 m1' T.post
  have hcs : ∀ r, calleeSaved r = true → c'.regs.get64 r = t.cpu.regs.get64 r := fun r hr ↦ by
    rw [hc'r, hsave r hr, hm1r]
  have hwin : ∀ p, InRange (stackWin c.F.stack t.cpu) (c.F.stack + 8) p → InRange (stackWin c.D c.m0) c.D p :=
    fun p hp ↦ dwin_in (S := c.F.stack) (by omega) hD0 (by unfold stackWin at hp; rw [← hrsp]; exact hp)
  have hwinO : ∀ p, InRange (stackWin c.F.stack t.cpu) (c.F.stack + 8) p → x.1.2.own p = .thread c.i0 :=
    fun p hp ↦ h.ghost.disp p (.inl ((hwin p hp).mono (Nat.le_add_right _ _)))
  -- a byte of the frame above the task's window keeps its owner and value
  have hkeep : ∀ p, InRange (stackWin c.D c.m0) (c.D + 8) p →
      ¬ InRange (stackWin c.F.stack t.cpu) (c.F.stack + 8) p →
      (locOf σ' g' c.i0 t').data.dmem.get? p = (locOf x.1.1 x.1.2 c.i0 t).data.dmem.get? p := by
    intro p hp hnw
    have ho := h.ghost.disp p (.inl hp)
    have hm := T.ownM ho
    refine locOf_get_eq ho (by rw [T.gm hm]; exact ho) (T.keepx hm (fun hpp ↦ ?_) fun hE ↦ hc.winErr p
      (by have h0 : t.cpu.regs.fsBase = c.m0.regs.fsBase := hB.fs; rw [h0] at hE; exact hE) hp)
    rcases (T.pr p).mp hpp with h1 | h1
    · exact hc.winApart p hp (.inr (hc.sub _ _ p T.se T.en h1))
    · exact hnw h1
  have hslot : ∀ o j, o ≤ 128 → j < 8 →
      (locOf σ' g' c.i0 t').data.dmem.get? (rspOf c.m0 - BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
        (locOf x.1.1 x.1.2 c.i0 t).data.dmem.get? (rspOf c.m0 - BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
    fun o j ho hj ↦ hkeep _ (inWin (by omega) hj) (by
      unfold stackWin; rw [hrsp]; exact dwin_slot (S := c.F.stack) (by omega) hD0 ho hj)
  -- the return address
  have hretEq : retOf m1 = retOf (locOf x.1.1 x.1.2 c.i0 t).data := by
    unfold retOf
    have hr1 : rspOf m1 = rspOf t.cpu := by unfold rspOf; rw [hm1r]
    have : Mem.loadInt m1.dmem (rspOf m1) 8 = Mem.loadInt (locOf x.1.1 x.1.2 c.i0 t).data.dmem (rspOf t.cpu) 8 := by
      rw [hr1]
      refine loadInt_congr' fun j hj ↦ ?_
      have hin : InRange (stackWin c.F.stack t.cpu) (c.F.stack + 8) (rspOf t.cpu + BitVec.ofNat 64 j) := slot_in hj
      have hm : (m1.dmem.get? (rspOf t.cpu + BitVec.ofNat 64 j)).isSome := by
        have := T.view.stack.2.2 (c.F.stack + j) (by omega)
        rw [hr1, slot_eq] at this
        exact this
      rw [hvm _ ((T.pr _).mpr (.inr hin)) hm]
      show _ = (restrictTo x.1.1.mem (ownOf x.1.2 c.i0)).get? _
      rw [rget_of (hwinO _ hin)]
    rw [this]
    rfl
  refine ⟨hretEq, ⟨?_, fun k hk ↦ ?_, ?_, ?_, ?_, ?_⟩, hcs⟩
  · show t'.cpu.regs.get64 .rsp = _
    have e1 : t'.cpu.regs.get64 .rsp = rspOf m1' := by rw [ht', hc'r]; rfl
    have e2 : rspOf m1 = rspOf t.cpu := by unfold rspOf; rw [hm1r]
    rw [e1, hrsp', e2, hrsp]
    unfold dFrame
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · unfold mq
    rw [loadInt_congr' fun j hj ↦ hslot (8 * (k + 1)) j (by omega) hj]
    exact hB.saved k hk
  · unfold mq
    have := loadInt_congr' (n := 8) fun j hj ↦ hslot 0 j (by omega) hj
    rw [BitVec.sub_zero] at this
    rw [this]
    exact hB.ret
  · show t'.cpu.regs.fsBase = _
    rw [ht', hfs]; exact hB.fs
  · show t'.cpu.df = false
    rw [ht', hc'd, hdf, hm1d]; exact hB.df
  · have hfs0 : t.cpu.regs.fsBase = c.m0.regs.fsBase := hB.fs
    have hIT : dW c (inTaskOf c.m0.regs.fsBase.toBitVec) := .inr (.inl rfl)
    have hITo : x.1.2.own (inTaskOf c.m0.regs.fsBase.toBitVec) = .thread c.i0 := h.ghost.disp _ (.inr (.inl rfl))
    have hITm := T.ownM hITo
    have hITp : ¬ privOf c.F c.m0 t.cpu (inTaskOf c.m0.regs.fsBase.toBitVec) := fun hp ↦ by
      rcases (T.pr _).mp hp with ho | hwn
      · exact (h.wOut _ (.inl hIT)).2 (hc.sub _ _ _ T.se T.en ho)
      · exact hc.winIT ((hwin _ hwn).mono (Nat.le_add_right _ _))
    refine inTaskIs_keep hB.inTask (by rw [ht', hfs]) (fun _ ↦ ?_) (fun _ ↦ ?_)
    · rw [hfs0, T.gm hITm]; exact hITo
    · rw [hfs0]; exact T.keepx hITm hITp fun hE ↦ T.errIT _ hE (by rw [hfs0])

/-- The protocol state after the dispatcher's task over `s..e`, its control point `d'`. -/
abbrev dEndPS (ps : PS) (s e : Nat) (d' : DPh) : PS := { ps with done := ps.done ++ [(s, e)], d := d' }

/-- The extra state after the dispatcher's task over `s..e`, its run `m1` to `m1'`, its position `q`. -/
abbrev dEndAux (a : Aux) (q s e : Nat) (m1 m1' : MachineData) : Aux :=
  { a with qd := q, runs := fun r ↦ if r = (s, e) then (m1, m1') else a.runs r }

/-- **The relation after the dispatcher's task end**: the drain's task (`d'` the drain's `observe`) or the inline
task (`d'` `done`). -/
theorem RelP.dEnd {c : Ctx} {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (h : RelP c x ps a f)
    {s e : Nat} {d' : DPh} {q' : Nat}
    (hcase : (ps.d = .task s e ∧ d' = .observe) ∨ (ps.d = .inlineTask ∧ d' = .done))
    {cpu m1 m1' : MachineData} {win : BitVec 64 → Prop} {σ' : CState} {g' : Ghost}
    (T : TEnd c x ps a c.i0 s e cpu win m1 m1' σ' g') {t t' : Thread} (ht : x.1.1.threads c.i0 = some t)
    (hthr : σ'.threads = setThread x.1.1.threads c.i0 t') (hspur : t'.spur = t.spur) (hst' : t'.status = .run)
    (hev : Eventually (lstep c.toEnv) Run.at ⟨locOf σ' g' c.i0 t', dGoal c d' q', dW c, fun _ ↦ True⟩) :
    RelP c ((σ', g'), setB x.2 c.i0 false) (dEndPS ps s e d') (dEndAux a q' s e m1 m1')
      (upd f c.i0 (some ⟨locOf σ' g' c.i0 t', dGoal c d' q', dW c, fun _ ↦ True⟩)) := by
  have hnp : ps.d ≠ .publish := by
    rcases hcase with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> exact fun e ↦ by cases e
  have hnp' : d' ≠ .publish := by
    rcases hcase with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> exact fun e ↦ by cases e
  have hpo : d'.post = ps.d.post := by
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2]; try rfl)
  have hlock : d'.locked = ps.d.locked := by
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2]; try rfl)
  have hdc : dClaim ps.d = false := by rcases hcase with ⟨h1, -⟩ | ⟨h1, -⟩ <;> (rw [h1]; try rfl)
  have hdc' : dClaim d' = false := by rcases hcase with ⟨-, h1⟩ | ⟨-, h1⟩ <;> (rw [h1]; try rfl)
  have hdt' : ∀ s0 e0, d' ≠ .task s0 e0 := fun s0 e0 ↦ by
    rcases hcase with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> exact fun e ↦ by cases e
  have hdcl' : ∀ b, d' ≠ .claim b := fun b ↦ by
    rcases hcase with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> exact fun e ↦ by cases e
  have hrun : dStatus d' = .run := by rcases hcase with ⟨-, h1⟩ | ⟨-, h1⟩ <;> (rw [h1]; try rfl)
  have htk : ∀ r, r ∈ ps.d.task?.toList → r = (s, e) := by
    intro r hr
    rcases hcase with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1] at hr; simpa [DPh.task?] using hr
    · rw [h1] at hr; simp [DPh.task?] at hr
  have hthrj : σ'.threads c.i0 = some t' := by rw [hthr]; simp [setThread]
  have hthr' : ∀ k, k ≠ c.i0 → σ'.threads k = x.1.1.threads k := fun k hk ↦ by rw [hthr]; simp [setThread, hk]
  have hw := h.words
  have hnq : ∀ q, ¬ (ps.d = .publish ∧ q < a.qd) := fun q e ↦ hnp e.1
  have hnq' : ∀ q, ¬ (d' = .publish ∧ q < q') := fun q e ↦ hnp' e.1
  have hj : ∀ q, ps.jobCur = true ∨ (d' = .publish ∧ q < q') →
      ps.jobCur = true ∨ (ps.d = .publish ∧ q < a.qd) :=
    fun q e ↦ by rcases e with e | e; exact .inl e; exact absurd e.1 hnp'
  have hc0 := hw.counter
  have hr0 := hw.running
  simp only [hnq, ite_false] at hc0 hr0
  have hh := h.hold
  have hcl : claimers (dEndPS ps s e d') = claimers ps := by
    unfold claimers
    show (if dClaim d' then 1 else 0) + _ = (if dClaim ps.d then 1 else 0) + _
    rw [hdc', hdc]
  refine
    { words := ?_, len := h.len, nodup := h.nodup, disp := ?_, wk := ?_, none := ?_
      budget := ?_, busyD := fun hb ↦ by simp [setB] at hb, busyW := ?_
      ghost := T.ghost hpo hlock (.inr rfl) rfl rfl fun i hi ↦ absurd (h.ghost.dirty i hi).2.1 hnp, hold := ?_
      join := T.join rfl rfl, claimB := ?_, ctrLt := h.ctrLt, ctr := ?_, mapped := T.mapped, frame := T.frame
      apartW := T.apartW rfl rfl, newW := h.newW, wOut := h.wOut, outKeep := T.outKeep rfl, wStk := h.wStk
      wOwn := fun k d w hd hw hwk p ho ↦ h.wOwn k d w hd hw hwk p (T.ownK (h.wk_ne (List.mem_of_getElem? hd)) ho)
      ownT := fun p k ho ↦ by
        by_cases hk : k = c.i0
        · exact .inl hk
        · exact h.ownT p k (T.ownK hk ho) }
  · exact T.words
      { hw with
        counter := by simp only [hnq', ite_false]; exact hc0
        running := by simp only [hnq', ite_false]; exact hr0
        fn := fun e ↦ hw.fn (hj _ e), data := fun e ↦ hw.data (hj _ e), n := fun e ↦ hw.n (hj _ e)
        thr := fun e ↦ hw.thr (hj _ e) }
  · exact ⟨t', hthrj, by rw [hst']; exact hrun.symm, runOk_self (by simp [setB]) rfl rfl rfl rfl trivial hev⟩
  · intro k d w hd hw'
    have hdj : d.tid ≠ c.i0 := h.wk_ne (List.mem_of_getElem? hd)
    obtain ⟨t0, ht0, hs0, hr0⟩ := h.wk k d w hd hw'
    exact ⟨t0, (hthr' _ hdj).trans ht0, hs0, runOk_busy (by simp [setB, hdj]) rfl
      (runOk_other hdj (T.getk hdj) (fun p ↦ T.geq p hdj) hr0)⟩
  · intro j h0 hdn
    obtain ⟨h1, h2, h3⟩ := h.none j h0 hdn
    exact ⟨(hthr' j h0).trans h1, by simp [upd, h0, h2], by simp [setB, h0, h3]⟩
  · rw [h.budget]
    unfold spurSum
    congr 1
    refine List.map_congr_left fun k _ ↦ ?_
    by_cases hk : k = c.i0
    · subst hk; rw [hthrj, ht]; simp [hspur]
    · rw [hthr' k hk]
  · intro k d w hd hw' hb
    have hdj : d.tid ≠ c.i0 := h.wk_ne (List.mem_of_getElem? hd)
    exact h.busyW k d w hd hw' (by simpa [setB, hdj] using hb)
  · refine
      { sub := fun j r hr ↦ ?_
        pre := fun hp ↦ hh.pre (hpo.symm.trans hp)
        wk := hh.wk
        task := hh.task
        dtask := fun s0 e0 hs ↦ absurd hs (hdt' s0 e0)
        other := hh.other }
    rcases List.mem_append.mp (hh.sub j r hr) with h1 | h1
    · exact List.mem_append_left _ (List.mem_append_left _ h1)
    · unfold Pool.pend at h1 ⊢
      rcases List.mem_append.mp h1 with h2 | h2
      · rw [htk r h2]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
      · exact List.mem_append_right _ (List.mem_append_right _ h2)
  · intro b hb
    rcases hb with hb | hb
    · exact absurd hb (hdcl' b)
    · exact h.claimB b (.inr hb)
  · intro hp
    rw [hcl]
    exact h.ctr (hpo.symm.trans hp)

end

end X86.Conc.Rel
