module

public import X86.Cfg.PoolRelDPublish
public import X86.Cfg.PoolRelStep

/-!
# A local action at the dispatcher's site

`site_dLocal`: at its site, the dispatcher takes a protocol action by a local step (its own bytes only, `dW`), the
first step of its run to the next site (`hl`, a walk's first step), outside `publish`..`release` (no range held, the
ghost kept). `words_quiet`: the words for a next state outside `publish` with the same counts. Instance:
`site_dInline0` (directive 197, `movb $0, %fs:IN_TASK`, `n = 0`: `inlineTask` to `done`).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW X86.Conc.SitesD X86.Code.F.Stable_parallel_dispatch_b14088d6

@[expose] public section

theorem dcode197 : code.drop 197 = Sym.movbFsD inTaskLabel 0 :: code.drop 198 := by rfl

variable [Host]

/-- **The words for a next state outside `publish`** with the same lock, `started`, job, workers and `counter`. -/
theorem words_quiet {c : Ctx} {ps ps' : PS} {a : Aux} {m : DataMem} (h : Words c ps a m) (hnp : ps.d ≠ .publish)
    (hnp' : ps'.d ≠ .publish) (hlock : ps'.lock = ps.lock) (hst : ps'.started = ps.started)
    (hjob : ps'.jobCur = ps.jobCur) (hws : ps'.ws = ps.ws) (hctr : ps'.counter = ps.counter) (q' : Nat) :
    Words c ps' { a with qd := q' } m := by
  have hj : ∀ q, ps'.jobCur = true ∨ (ps'.d = .publish ∧ q < q') →
      ps.jobCur = true ∨ (ps.d = .publish ∧ q < a.qd) :=
    fun q e ↦ .inl (hjob.symm.trans (e.resolve_right fun e ↦ hnp' e.1))
  have hc0 := h.counter
  have hr0 := h.running
  rw [ite_f (P := ps.d = .publish ∧ 94 < a.qd) fun e ↦ hnp e.1] at hc0
  rw [ite_f (P := ps.d = .publish ∧ 96 < a.qd) fun e ↦ hnp e.1] at hr0
  exact
    { lock := by rw [hlock]; exact h.lock
      pub := h.pub
      sleeping := by show wordIs m 56 4 (ps'.ws.countP _); rw [hws]; exact h.sleeping
      started := by rw [hst]; exact h.started
      panic := h.panic
      counter := by
        show wordIs m 32 8 (if ps'.d = .publish ∧ 94 < q' then 0 else ps'.counter)
        rw [ite_f (P := ps'.d = .publish ∧ 94 < q') fun e ↦ hnp' e.1, hctr]
        exact hc0
      running := by
        show wordIs m 60 4 (if ps'.d = .publish ∧ 96 < q' then c.T - 1 else ps'.ws.countP Wk.owes)
        rw [ite_f (P := ps'.d = .publish ∧ 96 < q') fun e ↦ hnp' e.1, hws]
        exact hr0
      fn := fun e ↦ h.fn (hj _ e)
      data := fun e ↦ h.data (hj _ e)
      n := fun e ↦ h.n (hj _ e)
      thr := fun e ↦ h.thr (hj _ e)
      num := h.num
      unpub := fun e ↦ h.unpub (hst.symm.trans e) }

/-- **A local action at the dispatcher's site**, outside `publish`..`release`. -/
theorem site_dLocal {O : Oracle} (hX : ExtTraps O) (hok : ProgStoresOk) {c : Ctx} (hc : CtxOk c)
    {U : BitVec 64 → Prop} (hU : ∀ p, dW c p → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p) {x : DState} {ps : PS} {a : Aux}
    {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {r : Run} (hr : f c.i0 = some r)
    (hat : r.at) {ps' : PS} {q' : Nat} (hact : Act c.F.n c.T ps .disp ps') (hpre : ps.d.post = false)
    (hpre' : ps'.d.post = false) (hlock : ps'.d.locked = ps.d.locked) (hnp : ps.d ≠ .publish) (hws : ps'.ws = ps.ws)
        (hdone : ps'.done = ps.done)
    (hbud : ps'.budget = ps.budget) (hctr : ps'.counter = ps.counter) (hst : dStatus ps'.d = dStatus ps.d)
    (hwords : ∀ m, Words c ps a m → Words c ps' { a with qd := q' } m)
    (hl : ∀ s, dMap c s → dGoal c ps.d a.qd s →
      lstep c.toEnv ⟨s, dGoal c ps'.d q', dW c, fun _ ↦ True⟩ (Eventually (lstep c.toEnv) Run.at)) {m2 : Nat} :
    athreadStepR O c.errno c.F c.m0 U x c.i0 fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  obtain ⟨t, ht, hst0, hbj, hg⟩ := h.dSite hr hat
  obtain ⟨hpc, hlk, hstep⟩ := hl _ (h.dMapL hc _) hg
  intro t1 ht1 _
  rw [ht] at ht1
  cases ht1
  have hx : ¬ O.isExt t.pc := fun hx' ↦ hX _ _ hx' hstep
  refine ⟨fun hb ↦ absurd (hbj.symm.trans hb) (by decide), fun _ hf ↦ absurd hf (hc.fn _ hpc),
    fun _ _ ↦ ⟨fun hx' ↦ absurd hx' hx, ?_⟩⟩
  refine dexec_local krakenFrame krakenSameDom (krakenStores hok) ht hx hlk hstep ?_
  rintro s0 ⟨hso, -, hm⟩ hdom
  have hs0n : ∀ p, ¬ ownOf x.1.2 c.i0 p → s0.data.dmem.get? p = Option.none := fun p ho ↦ by
    have := hdom p
    rw [rget_not ho] at this
    cases h0 : s0.data.dmem.get? p with
    | none => rfl
    | some v => rw [h0] at this; exact absurd (this.mp rfl) (by decide)
  have hval : ∀ p, (liftView x.1.1.mem (ownOf x.1.2 c.i0) s0.data.dmem).get? p ≠ x.1.1.mem.get? p →
      x.1.2.own p = .thread c.i0 ∧ dW c p := by
    intro p hne
    by_cases ho : ownOf x.1.2 c.i0 p
    · refine ⟨ho, Classical.byContradiction fun hw ↦ hne ?_⟩
      rw [liftView_of ho, hso p hw]
      exact rget_of ho
    · exact absurd (liftView_not ho (hs0n p ho)) hne
  have hmem : ∀ p, (liftView x.1.1.mem (ownOf x.1.2 c.i0) s0.data.dmem)[p]? ≠ x.1.1.mem[p]? →
      x.1.2.own p = .thread c.i0 ∧ dW c p := fun p hne ↦ hval p (by
        rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]; exact hne)
  have hdom' : ∀ p, ((liftView x.1.1.mem (ownOf x.1.2 c.i0) s0.data.dmem).get? p).isSome =
      (x.1.1.mem.get? p).isSome := by
    intro p
    by_cases ho : ownOf x.1.2 c.i0 p
    · rw [liftView_of ho, ← rget_of (m := x.1.1.mem) ho]
      exact Bool.eq_iff_iff.mpr (hdom p)
    · rw [liftView_not ho (hs0n p ho)]
  have hkeep : ∀ p, x.1.2.own p ≠ .thread c.i0 →
      (liftView x.1.1.mem (ownOf x.1.2 c.i0) s0.data.dmem)[p]? = x.1.1.mem[p]? := fun p ho ↦
    Classical.byContradiction fun hne ↦ ho (hmem p hne).1
  have hpoolE : ∀ p, poolB p → (liftView x.1.1.mem (ownOf x.1.2 c.i0) s0.data.dmem)[p]? = x.1.1.mem[p]? :=
    fun p hb ↦ hkeep p (by rw [h.ghost.pool p hb]; exact fun e ↦ by cases e)
  have hnumE : ∀ p, InRange numThreadsAddr 8 p →
      (liftView x.1.1.mem (ownOf x.1.2 c.i0) s0.data.dmem)[p]? = x.1.1.mem[p]? :=
    fun p hb ↦ hkeep p (by rw [h.ghost.num p hb]; exact fun e ↦ by cases e)
  have hnil := h.hold.pre hpre
  have hrel := h.dstep hc hinv ht hbj
    (t' := { t with
      cpu := { s0.data with dmem := liftView x.1.1.mem (ownOf x.1.2 c.i0) s0.data.dmem }
      pc := s0.pc })
    (σ' := x.1.1.after c.i0 t ⟨{ s0.data with dmem := liftView x.1.1.mem (ownOf x.1.2 c.i0) s0.data.dmem },
      s0.pc⟩)
    (g' := x.1.2) (ps' := ps') (a' := { a with qd := q' }) rfl rfl rfl (fun p hp ↦ .inr (hmem p hp)) hdom'
    (fun _ _ _ ↦ Iff.rfl) rfl hws hdone rfl hbud rfl rfl (words_congr (hwords _ h.words) hpoolE hnumE)
    (ghost_same h.ghost rfl hdom' (hpre'.trans hpre.symm) hlock rfl rfl fun j hj ↦
      absurd (h.ghost.dirty j hj).2.1 hnp)
    { sub := fun j r hr ↦ by rw [hnil j] at hr; cases hr
      pre := fun _ j ↦ hnil j
      wk := fun _ d _ _ _ hne ↦ absurd (hnil d.tid) hne
      task := fun k d w s e hd hw hph ↦ by
        have := h.hold.task k d w s e hd (by rw [← hws]; exact hw) hph
        rw [hnil] at this
        cases this
      dtask := fun s e hs ↦ by rw [hs] at hpre'; cases hpre'
      other := fun j _ _ ↦ hnil j }
    (fun b hb ↦ by
      rcases hb with hb | hb
      · rw [hb] at hpre'; cases hpre'
      · rw [hws] at hb; exact h.claimB b (.inr hb))
    (by rw [hctr]; exact h.ctrLt) (fun hp ↦ by rw [hpre'] at hp; cases hp) (by rw [hst]; exact hst0)
    (by rw [locOf_after hdom]; exact hm)
  refine ⟨⟨fun p hp ↦ ?_, (h.roB hinv h.ghost id), rfl, fun p k hp hk ↦ ⟨?_, hk⟩⟩, I_act hinv hact hrel⟩
  · refine Classical.byContradiction fun hne ↦ hp ?_
    exact hU p (hval p hne).2
  · have := hdom' p
    have hp' : (liftView x.1.1.mem (ownOf x.1.2 c.i0) s0.data.dmem).get? p = Option.none := hp
    rw [hp'] at this
    cases h' : x.1.1.mem.get? p with
    | none => rfl
    | some v => rw [h'] at this; cases this

/-- **`IN_TASK` cleared** (directive 197) when `n = 0`: `inlineTask` to `done`, on the run (`hseg`) from 198 to the
return. -/
theorem site_dInline0 {O : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hX : ExtTraps O) (hok : ProgStoresOk)
    (hc : CtxOk c) {U : BitVec 64 → Prop} (hU : ∀ p, dW c p → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p) {x : DState}
    {ps : PS} {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f)
    (hd : ps.d = .inlineTask) (hn0 : c.F.n = 0) {r : Run} (hr : f c.i0 = some r) (hat : r.at) {q' : Nat}
    (hseg : ∀ s, dMap c s → s.pc = dA c.toEnv 198 → DBase c 0 0 s →
      Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c .done q', dW c, fun _ ↦ True⟩) {m2 : Nat} :
    athreadStepR O c.errno c.F c.m0 U x c.i0 fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2) := by
  have hnp : ps.d ≠ .publish := by rw [hd]; exact fun e ↦ by cases e
  have hnp' : DPh.done ≠ .publish := fun e ↦ by cases e
  have hD := hc.D
  refine site_dLocal hX hok hc hU hinv h hr hat (ps' := { ps with d := .done }) (q' := q')
    (by show dNext _ _ _ _; unfold dNext; rw [hd]; simp only [hn0, ite_true])
    (by rw [hd]; rfl) rfl (by rw [hd]; rfl) hnp rfl rfl rfl rfl (by rw [hd]; rfl)
    (fun m hw ↦ words_quiet (ps' := { ps with d := .done }) hw hnp hnp' rfl rfl rfl rfl rfl q') fun s hm hg ↦ ?_
  rw [hd] at hg
  obtain ⟨hB, hg⟩ := hg
  simp only [hn0, ite_true] at hB
  have hpc : s.pc = Host.addrOf (c.kd + 197) := by
    rcases hg with ⟨-, e⟩ | ⟨e, -⟩
    · exact e
    · omega
  obtain ⟨m, pc⟩ := s
  dsimp only at hpc
  subst hpc
  have hdp := at_ he.pd dcode197
  have hfs : m.regs.fsBase = c.m0.regs.fsBase := hB.fs
  have hIT : Sym.fsAddr m inTaskLabel = inTaskOf c.m0.regs.fsBase.toBitVec := by
    unfold Sym.fsAddr inTaskOf; rw [hfs]
  have hb : (m.dmem.get? (Sym.fsAddr m inTaskLabel)).isSome := by
    have h1 : m.dmem.get? (Sym.fsAddr m inTaskLabel) = some 1 := hB.inTask
    rw [h1]; rfl
  refine ⟨.inl ⟨197, by decide, rfl⟩, by rw [lockedAt_at hdp]; rfl, step_movbFs hdp hb ?_⟩
  -- only the `IN_TASK` byte changed
  have hchg : ∀ p, p ≠ inTaskOf c.m0.regs.fsBase.toBitVec →
      (Mem.storeInt m.dmem (Sym.fsAddr m inTaskLabel) 1 (((0 : Int64).toBitVec.truncate 8).toInt)).get? p =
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
  refine ⟨fun p hp ↦ hchg p fun e ↦ hp (.inr (.inl e)), trivial, hseg _ (fun i hi ↦ ?_) rfl ?_⟩
  · show (Mem.storeInt m.dmem _ _ _).get? _ |>.isSome
    rw [hchg _ (hwinne _ (dFrame_win hc hi))]
    exact hm i hi
  have hld : ∀ o, o ≤ c.D → Mem.loadInt (Mem.storeInt m.dmem (Sym.fsAddr m inTaskLabel) 1
      (((0 : Int64).toBitVec.truncate 8).toInt)) (rspOf c.m0 - BitVec.ofNat 64 o) 8 =
      Mem.loadInt m.dmem (rspOf c.m0 - BitVec.ofNat 64 o) 8 := fun o ho ↦
    loadInt_congr' fun j hj ↦ hchg _ (hwinne _ (inWin ho hj))
  refine ⟨hB.rsp, fun k hk ↦ ?_, ?_, hB.fs, hB.df, ?_⟩
  · unfold mq
    rw [show Mem.loadInt _ _ 8 = _ from hld _ (by omega)]
    exact hB.saved k hk
  · unfold mq
    have := hld 0 (by omega)
    rw [BitVec.sub_zero] at this
    rw [show Mem.loadInt _ _ 8 = _ from this]
    exact hB.ret
  · unfold inTaskIs
    show (Mem.storeInt m.dmem (Sym.fsAddr m inTaskLabel) 1 (((0 : Int64).toBitVec.truncate 8).toInt)).get?
      (Sym.fsAddr m inTaskLabel) = some 0
    rw [X86.Sym.get?_storeInt m.dmem (Sym.fsAddr m inTaskLabel) (Sym.fsAddr m inTaskLabel) 1
      (((0 : Int64).toBitVec.truncate 8).toInt) (by decide), BitVec.sub_self,
      ite_t (by decide : (0#64).toNat < 1)]
    decide

end

end X86.Conc.Rel
