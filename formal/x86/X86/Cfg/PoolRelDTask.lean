module

public import X86.Cfg.PoolRelWLocal

/-!
# The dispatcher's task start

`site_dTaskStart`: the dispatcher at its task's entry (`F.fn`, RSP 144 below the entry's, the range `s..e`) starts
it (`TileStartD`): the view (the inputs, the range's outputs as at the dispatch entry, its task window inside its own
window) a `TaskView`, its private bytes its own, the dispatcher busy after, one stuttering site fewer. Instances:
`site_dTaskStartD` (the drain's task, from 120) and `site_dTaskStartI` (the inline task over `0..n`, from 26).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW

@[expose] public section

variable [Host]

/-- The stuttering sites left when the dispatcher becomes busy: its own are dropped. -/
theorem RelP.stut_busyD {c : Ctx} {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (h : RelP c x ps a f)
    (hb : x.2 c.i0 = false) : stut c ps a (setB x.2 c.i0 true) + stutD ps.d a.qd = stut c ps a x.2 := by
  unfold stut
  have hb' : setB x.2 c.i0 true c.i0 = true := by simp [setB]
  rw [hb', hb]
  show 0 + _ + stutD ps.d a.qd = stutD ps.d a.qd + _
  rw [Nat.zero_add, Nat.add_comm]
  congr 2
  refine List.map_congr_left fun k _ ↦ ?_
  cases ha : a.ws[k]? with
  | none => rfl
  | some d =>
    cases hw : ps.ws[k]? with
    | none => rfl
    | some w =>
      have hne : d.tid ≠ c.i0 := h.wk_ne (List.mem_of_getElem? ha)
      simp [setB, hne]

/-- **The dispatcher starts its task**, generic in the site. -/
theorem site_dTaskStart {O : Oracle} {c : Ctx} (hc : CtxOk c) {U : BitVec 64 → Prop} {x : DState} {ps : PS}
    {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {s e : Nat}
    (hcase : (∃ s e, ps.d = .task s e) ∨ (ps.d = .inlineTask ∧ 0 < c.F.n)) (hse : s < e) (hen : e ≤ c.F.n)
    (hdone : ∀ p, c.F.out s e c.m0 p → ∀ r ∈ ps.done, ¬ c.F.out r.1 r.2 c.m0 p)
    (hout : ∀ p, c.F.out s e c.m0 p → (x.1.1.mem.get? p).isSome → x.1.2.own p = .thread c.i0)
    (hpos : 0 < stutD ps.d a.qd)
    (hsite : ∀ st, dGoal c ps.d a.qd st → st.pc = c.F.fn ∧ DBase c 8 1 st ∧ rq st .rdi = c.F.data ∧
      rq st .rsi = BitVec.ofNat 64 s ∧ rq st .rdx = BitVec.ofNat 64 e)
    {r : Run} (hr : f c.i0 = some r) (hat : r.at) :
    athreadStepR O c.errno c.F c.m0 U x c.i0
      fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, stut c ps a x.2) := by
  obtain ⟨t, ht, -, hbj, hg⟩ := h.dSite hr hat
  obtain ⟨hpc, hB, hrdi, hrsi, hrdx⟩ := hsite _ hg
  have hnT := hc.nT
  have hD := hc.D
  obtain ⟨hD0, hr8, -⟩ := hc.dstk
  have hal := hc.dal
  intro t1 ht1 _
  rw [ht] at ht1
  cases ht1
  refine ⟨fun hb ↦ absurd (hbj.symm.trans hb) (by decide), fun _ _ ↦ ?_, fun _ hne ↦ absurd hpc hne⟩
  have hs : sOf t.cpu = s := by
    show (t.cpu.regs.get64 .rsi).toNat = s
    have : t.cpu.regs.get64 .rsi = BitVec.ofNat 64 s := hrsi
    have h64 : s < 2 ^ 64 := by omega
    rw [this, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt h64
  have he : eOf t.cpu = e := by
    show (t.cpu.regs.get64 .rdx).toNat = e
    have : t.cpu.regs.get64 .rdx = BitVec.ofNat 64 e := hrdx
    have h64 : e < 2 ^ 64 := by omega
    rw [this, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt h64
  have hrsp : rspOf t.cpu = rspOf c.m0 - 136#64 - BitVec.ofNat 64 8 := hB.rsp
  have hrt : (rspOf t.cpu).toNat + 144 = (rspOf c.m0).toNat := by
    rw [hrsp, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hwinD : ∀ p, InRange (stackWin c.F.stack t.cpu) (c.F.stack + 8) p → InRange (stackWin c.D c.m0) c.D p :=
    fun p hp ↦ dwin_in (S := c.F.stack) (by omega) hD0 (by unfold stackWin at hp; rw [← hrsp]; exact hp)
  have hwinOwn : ∀ p, InRange (stackWin c.F.stack t.cpu) (c.F.stack + 8) p → x.1.2.own p = .thread c.i0 :=
    fun p hp ↦ h.ghost.disp p (.inl ((hwinD p hp).mono (Nat.le_add_right _ _)))
  have hwinM : ∀ p, InRange (stackWin c.F.stack t.cpu) (c.F.stack + 8) p → (x.1.1.mem.get? p).isSome := by
    intro p hp
    cases hm : x.1.1.mem.get? p with
    | some _ => rfl
    | none => have := h.ghost.free p hm; rw [hwinOwn p hp] at this; cases this
  have hview : ∀ p, viewOf c.F c.m0 t.cpu p →
      (restrictTo x.1.1.mem (viewOf c.F c.m0 t.cpu)).get? p = x.1.1.mem.get? p := fun p hp ↦ rget_of hp
  refine ⟨fun p hp ↦ ?_, h.ghost.roAcc (.inr rfl), ?_⟩
  · have hfs : t.cpu.regs.fsBase = c.m0.regs.fsBase := hB.fs
    have hp' : c.errno c.m0.regs.fsBase.toBitVec p := by unfold Thread.fs at hp; rw [hfs] at hp; exact hp
    have hown := h.ghost.disp p (.inr (.inr hp'))
    refine ⟨hown, ?_, fun hv ↦ ?_⟩
    · cases hm : x.1.1.mem.get? p with
      | some _ => rfl
      | none => have := h.ghost.free p hm; rw [hown] at this; cases this
    · have hwo := h.wOut p (.inl (.inr (.inr hp')))
      rcases hv with hv | hv | hv
      · exact hwo.1 hv
      · exact hwo.2 (hc.sub _ _ p hse hen (by rw [← hs, ← he]; exact hv))
      · exact hc.winErr p hp' ((hwinD p hv).mono (Nat.le_add_right _ _))
  unfold TileStartD
  rw [hs, he]
  refine ⟨hse, hen, ?_, ?_, ?_, ?_⟩
  · refine
      { data := hrdi, start := hrsi, stop := hrdx, stack := ?_, align := ?_, df := hB.df, shared := ?_
        only := fun p hp ↦ rget_not fun hv ↦ ?_, apart := fun p hp ho ↦ ?_ }
    · refine ⟨?_, ?_, fun i hi ↦ ?_⟩
      · show c.F.stack ≤ (rspOf t.cpu).toNat
        omega
      · show (rspOf t.cpu).toNat + 8 ≤ 2 ^ 64
        omega
      · have hp : InRange (stackWin c.F.stack t.cpu) (c.F.stack + 8)
            (rspOf t.cpu - BitVec.ofNat 64 c.F.stack + BitVec.ofNat 64 i) := inRange_lt hi (by omega)
        show ((restrictTo x.1.1.mem (viewOf c.F c.m0 t.cpu)).get?
          (rspOf t.cpu - BitVec.ofNat 64 c.F.stack + BitVec.ofNat 64 i)).isSome
        rw [hview _ (.inr (.inr hp))]
        exact hwinM _ hp
    · show (rspOf t.cpu).toNat % 16 = 8
      omega
    · intro p hp
      show (restrictTo x.1.1.mem (viewOf c.F c.m0 t.cpu)).get? p = c.m0.dmem.get? p
      rcases hp with hp | hp
      · rw [hview p (.inl hp)]
        exact h.join.ro p hp
      · rw [hview p (.inr (.inl (by rw [hs, he]; exact hp)))]
        exact h.outKeep p (hc.sub _ _ p hse hen hp) (hdone p hp)
    · exact hp (by rw [← hs, ← he]; exact hv)
    · have := h.wOut p (.inl (.inl (hwinD p hp)))
      rcases ho with ho | ho
      · exact this.1 ho
      · exact this.2 (hc.sub _ _ p hse hen ho)
  · intro p hp hm
    rcases hp with hp | hp
    · rw [hs, he] at hp
      exact hout p hp hm
    · exact hwinOwn p hp
  · cases hdt : x.1.2.dirty c.i0
    · rfl
    · have := (h.ghost.dirty _ hdt).2.1
      rcases hcase with ⟨s', e', hd⟩ | ⟨hd, -⟩ <;> rw [hd] at this <;> cases this
  · refine I_stut hinv (h.busyOn hbj hr hat (fun _ ↦ hcase) fun k d w hd _ hdj ↦
      absurd hdj (h.wk_ne (List.mem_of_getElem? hd))) ?_
    have := h.stut_busyD hbj
    show stut c ps a (setB x.2 c.i0 true) < _
    omega

/-- **The drain's task start** (the dispatcher at `F.fn` from the call at 120, the range `s..e`). -/
theorem site_dTaskStartD {O : Oracle} {c : Ctx} (hc : CtxOk c) {U : BitVec 64 → Prop} {x : DState} {ps : PS}
    {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {s e : Nat}
    (hd : ps.d = .task s e) {r : Run} (hr : f c.i0 = some r) (hat : r.at) :
    athreadStepR O c.errno c.F c.m0 U x c.i0
      fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, stut c ps a x.2) := by
  have hpo : ps.d.post = true := by rw [hd]; rfl
  have hpend : (s, e) ∈ Pool.pend ps := by
    unfold Pool.pend
    exact List.mem_append_left _ (by rw [hd]; exact List.mem_singleton_self _)
  have hse := (hinv.cover hpo).1 (s, e) (List.mem_append_right _ hpend)
  refine site_dTaskStart hc hinv h (.inl ⟨s, e, hd⟩) hse.1 (Nat.le_trans hse.2 (Nat.min_le_right _ _))
    (fun p hp ↦ out_pend_apart hc hinv hpo hpend hp)
    (fun p ho hm ↦ h.ghost.held c.i0 (s, e) p (h.hold.dtask s e hd) ho hm) (by rw [hd]; exact Nat.one_pos)
    (fun st hg ↦ ?_) hr hat
  rw [hd] at hg
  obtain ⟨hpc, -, hB, -, -, hrdi, hrsi, hrdx⟩ := hg
  exact ⟨hpc, hB, hrdi, hrsi, hrdx⟩

/-- **The inline task's start** (`n > 0`, the dispatcher at `F.fn` from the call at 26, the range `0..n`). -/
theorem site_dTaskStartI {O : Oracle} {c : Ctx} (hc : CtxOk c) {U : BitVec 64 → Prop} {x : DState} {ps : PS}
    {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) (hd : ps.d = .inlineTask)
    (hn : 0 < c.F.n) {r : Run} (hr : f c.i0 = some r) (hat : r.at) :
    athreadStepR O c.errno c.F c.m0 U x c.i0
      fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, stut c ps a x.2) := by
  have hpo : ps.d.post = false := by rw [hd]; rfl
  have hnil : ps.done = [] := hinv.pre hpo (by rw [hd]; exact fun e ↦ by cases e)
  have h0 : c.F.n ≠ 0 := by omega
  refine site_dTaskStart (s := 0) (e := c.F.n) hc hinv h (.inr ⟨hd, hn⟩) hn (Nat.le_refl _)
    (fun p _ r hr ↦ by rw [hnil] at hr; cases hr) (fun p ho hm ↦ (h.ghost.out p ho hm).2 hpo)
    (by rw [hd]; exact Nat.one_pos) (fun st hg ↦ ?_) hr hat
  rw [hd] at hg
  obtain ⟨hB, hg⟩ := hg
  simp only [h0, ite_false] at hB
  rcases hg with ⟨hn0, -⟩ | ⟨-, hpc, -, hrdi, hrsi, hrdx⟩
  · exact absurd hn0 h0
  · exact ⟨hpc, hB, hrdi, hrsi, hrdx⟩

end

end X86.Conc.Rel
