module

public import X86.Cfg.PoolRelSpawn

/-!
# The dispatcher's `pthread_create` (directive 64)

`site_dCreate`: no thread is in a task before publication, so the call is local at every state the dispatcher does
not see (`localCall3_create`). Its outcomes: Abort (`abortAt`), or a new worker (`RelP.spawn`), the dispatcher's run
continued from 65 to the attr's destroy (67). The goal is the relation's or Abort, as `PoolCode2R`'s.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW

@[expose] public section

variable [Host]

/-- **The id slot's bytes** (8 at `dFrame + 24`): the dispatcher's window, not `IN_TASK`, none of its kept slots. -/
theorem id_bytes {c : Ctx} (hc : CtxOk c) {p : BitVec 64} (hp : InRange (dFrame c + 24#64) 8 p) :
    dW c p ∧ p ≠ inTaskOf c.m0.regs.fsBase.toBitVec ∧
      ∀ o j, dSlot o → j < 8 → p ≠ rspOf c.m0 - BitVec.ofNat 64 o + BitVec.ofNat 64 j := by
  obtain ⟨i, hi, rfl⟩ := inRange_ex hp
  obtain ⟨hD0, -, -⟩ := hc.dstk
  have hD := hc.D
  rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, dFrame_add c 24 (by decide)]
  have hw := inWin2 (A := 136 - 24) hD0 (by omega) (by omega : i < 136 - 24)
  refine ⟨.inl hw, fun e ↦ hc.winIT (e ▸ hw.mono (Nat.le_add_right _ _)), fun o j ho hj ↦ ?_⟩
  unfold dSlot at ho
  exact sub_add_ne (by decide) (by omega) (by omega) (by omega) (by omega)

omit [Host] in
theorem locOf_iff {σ : CState} {g g' : Ghost} {j : Nat} {t : Thread}
    (h : ∀ p, g'.own p = .thread j ↔ g.own p = .thread j) : locOf σ g' j t = locOf σ g j t := by
  have e : ownOf g' j = ownOf g j := funext fun p ↦ propext (h p)
  unfold locOf
  rw [e]

/-- **`pthread_create`** (directive 64, `spawn (k + 1)`): Abort, or a new worker and `spawn k` at 67. -/
theorem site_dCreate {O O2 : Oracle} {c : Ctx} (he : EnvOk c.toEnv O) (hc : CtxOk c) {U : BitVec 64 → Prop}
    (hU : ∀ p, (dW c p ∨ c.m0.dmem.get? p = Option.none) → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p) {x : DState} {ps : PS}
    {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f) {k : Nat}
    (hph : ps.d = .spawn (k + 1)) (hq : a.qd = 64) {r : Run} (hr : f c.i0 = some r) (hat : r.at)
    (hseg : ∀ s, dMap c s → s.pc = dA c.toEnv 65 → DBase c 0 1 s → dSpawn c (k + 1) s → rq s .rax = 0#64 →
      Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c (.spawn k) 67, dW c, fun _ ↦ True⟩) {m2 : Nat} :
    athreadStepR ((poolOracleR c.stk c.img c.errno c.ostack binPoolExt).join O2) c.errno c.F c.m0 U x c.i0
      fun y ↦ (∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, m2)) ∨ Aborted y.1.1 := by
  obtain ⟨t, ht, -, hbj, hg⟩ := h.dSite hr hat
  rw [hph, hq] at hg
  obtain ⟨hpc, hret, hB, hS, hrdi, -, hrdx, -⟩ : t.pc = lab "pthread_create" ∧
      retOf (locOf x.1.1 x.1.2 c.i0 t).data = dA c.toEnv 65 ∧ DBase c 8 1 (locOf x.1.1 x.1.2 c.i0 t) ∧
      dSpawn c (k + 1) (locOf x.1.1 x.1.2 c.i0 t) ∧ reg t.cpu .rdi = dFrame c + 24#64 ∧
      reg t.cpu .rsi = dFrame c + 32#64 ∧ reg t.cpu .rdx = (lab startL).toBitVec ∧ reg t.cpu .rcx = 0#64 := by
    rcases hg with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, -, ⟨h1, h2⟩, h3, h4, h5, h6, h7, h8⟩
    all_goals first
      | exact absurd e (by decide)
      | exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨hrsp0, hfs0, hf0, hown⟩ := h.dcallSite he hc hB hpc
  have hf : binPoolExt t.pc = some .create := hf0.trans he.exts.2.2.2
  have hx : (poolOracleR c.stk c.img c.errno c.ostack binPoolExt).isExt t.pc := by simp [poolOracleR, hf]
  have hidB : ∀ p, InRange (reg t.cpu .rdi) 8 p → dW c p ∧ p ≠ inTaskOf c.m0.regs.fsBase.toBitVec ∧
      ∀ o j, dSlot o → j < 8 → p ≠ rspOf c.m0 - BitVec.ofNat 64 o + BitVec.ofNat 64 j := fun p hp ↦
    id_bytes hc (hrdi ▸ hp)
  have hownC : ∀ p, createFp c.errno c.ostack t p → x.1.2.own p = .thread c.i0 := fun p hp ↦ by
    rcases hp with hp | hp | hp
    · exact h.ghost.disp p (dW_dRegion (hidB p hp).1)
    · exact hown p (.inl hp)
    · exact hown p (.inr hp)
  have hmapC : ∀ p, createFp c.errno c.ostack t p → (x.1.1.mem.get? p).isSome := fun p hp ↦
    mapped_own h.ghost (hownC p hp)
  have hnb : ∀ j, x.2 j = false := fun j ↦ by
    cases hb : x.2 j
    · rfl
    · exfalso
      by_cases hj : j = c.i0
      · subst hj; rw [hbj] at hb; cases hb
      · by_cases hw : ∃ d ∈ a.ws, d.tid = j
        · obtain ⟨d, hd, rfl⟩ := hw
          obtain ⟨k', hk', hdk⟩ := List.getElem_of_mem hd
          have hk'' : k' < ps.ws.length := h.len ▸ hk'
          obtain ⟨s, e, hse⟩ := h.busyW k' d ps.ws[k'] (by rw [List.getElem?_eq_getElem hk', hdk])
            (List.getElem?_eq_getElem hk'') hb
          have := (hinv.wok _ (List.getElem_mem hk'')).cls
          rw [hph, hse] at this
          simp [DPh.post, WPh.idle] at this
        · rw [(h.none j hj fun d hd e ↦ hw ⟨d, hd, e⟩).2.2] at hb; cases hb
  have hab : (poolOracleR c.stk c.img c.errno c.ostack binPoolExt).call t.pc c.i0 x.1.1 (abortAt x.1.1 c.i0 t) :=
    ⟨⟨.create, t, hf, ht, fun k hk ↦ hmapC _ (.inl (inRange_of_lt hk)), .inr rfl⟩, t, ht,
      fun k hk ↦ hmapC _ (.inr (.inl (inRange_of_lt hk))), fun p hp ↦ hmapC p (.inr (.inr hp))⟩
  intro t1 ht1 _
  rw [ht] at ht1
  cases ht1
  refine ⟨fun hb ↦ absurd (hbj.symm.trans hb) (by decide), fun _ hf' ↦ absurd hf' (hc.extFn _ (by rw [hf]; simp)),
    fun _ _ ↦ ⟨fun _ ↦ .inr ⟨hnb, fun σ2 hu ↦ ?_⟩, ?_⟩⟩
  · obtain ⟨t2, ht2, hn⟩ := normThreads_some_of (t := t) (hu.2.1.trans (by simp [normThreads, ht]))
    have e2 := Thread.eq_of_norm hn
    rw [e2] at ht2
    refine localCall3_join hx (localCall3_create hf ht2 (fun p hp ↦ hownC p hp) fun p hp ↦ ?_)
    rcases hu.2.2.2 p with e | ⟨⟨j, hj, hjo⟩, -⟩
    · rw [ExtHashMap.get?_eq_getElem?, e, ← ExtHashMap.get?_eq_getElem?]; exact hmapC p hp
    · rw [hownC p hp] at hjo; exact absurd (Owner.thread.inj hjo).symm hj
  refine dexec_ext ht (.inl hx) ⟨_, fun _ ↦ hab, fun hn ↦ absurd hx hn⟩ fun σ' hcall ↦ ?_
  have hc1 := hcall.1 hx
  have hce := create_ext hf ht hownC (fun p hp ↦ h.ghost.free p (by rw [ExtHashMap.get?_eq_getElem?]; exact hp)) hc1
  refine ⟨hce.1, ?_⟩
  obtain ⟨⟨fn, t0, hfn, ht0, heff⟩, -⟩ := hc1
  rw [hf] at hfn
  obtain rfl := Option.some.inj hfn
  obtain rfl := (Option.some.inj (ht0.symm.trans ht)).symm
  obtain ⟨-, ⟨hl, kn, t', u, hki, hk, hT, hr', hax, hnew, hfp, hout⟩ | rfl⟩ := heff
  rotate_left
  · -- Abort
    refine ⟨_, ownFrame_clean x.1.1 x.1.2 c.i0 .shared, ?_, .inr ⟨c.i0, { t with status := .aborted },
      by simp [abortAt, setThread], rfl⟩⟩
    exact poolStepA_site (fun p hp ↦ absurd rfl hp) (fun j hj p hp hm ↦ by
      rw [moveG_none_own]; exact h.roB hinv h.ghost id j hj p hp hm)
      rfl fun p hp ↦ by rw [moveG_none_own]; exact h.ghost.free p hp
  -- a new worker: the ghost `create_ext` gives is `newG` for this thread
  have hof : ownFrame x.1.1 x.1.2 (newG c.stk c.img x.1.2 c.i0 kn u) c.i0 := by
    rcases hce.2 with habt | ⟨kn', t'', u', -, hk', hT', -, -, -, -, hof⟩
    · exfalso
      have e1 := congrArg (fun σ ↦ σ.threads c.i0) habt
      simp only [hT, abortAt, setThread, Ne.symm hki, ite_false, ite_true] at e1
      have := congrArg Thread.status (Option.some.inj e1)
      rw [hr'.2.2.1] at this
      cases this
    · have hkk : kn' = kn := Classical.byContradiction fun hne ↦ by
        have hne' : ¬ kn = kn' := fun e ↦ hne e.symm
        have e1 := congrFun hT' kn
        rw [hT] at e1
        simp only [setThread, ite_true, hne', hki, ite_false, hk] at e1
        cases e1
      subst hkk
      have e1 := congrFun hT' kn'
      rw [hT] at e1
      simp only [setThread, ite_true] at e1
      rw [Option.some.inj e1]
      exact hof
  have hNU : ∀ p, newBytes c.stk c.img u p → x.1.1.mem.get? p = Option.none := fun p hp ↦ by
    rw [ExtHashMap.get?_eq_getElem?]
    rcases hp with hp | hp
    · exact (hnew.stack p hp).1
    · exact hnew.tlsFresh p hp
  have hcl : ∀ p, σ'.mem[p]? ≠ x.1.1.mem[p]? → ¬ newBytes c.stk c.img u p → dW c p ∧
      p ≠ inTaskOf c.m0.regs.fsBase.toBitVec ∧
      ∀ o j, dSlot o → j < 8 → p ≠ rspOf c.m0 - BitVec.ofNat 64 o + BitVec.ofNat 64 j := fun p hne hn ↦ by
    by_cases hp : poolFp (fun t p ↦ InRange (rspOf t.cpu - BitVec.ofNat 64 c.ostack) c.ostack p ∨ c.errno t.fs p)
      .create t p
    · rcases hp with hp | hp
      · exact d_scrK he hc hrsp0 hfs0 hp
      · exact hidB p hp
    · exact absurd (hout p hp hn) hne
  have hcl' : ∀ p, σ'.mem.get? p ≠ x.1.1.mem.get? p → ¬ newBytes c.stk c.img u p → dW c p := fun p hp hn ↦
    (hcl p (by rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]; exact hp) hn).1
  have hdom : ∀ p, ¬ newBytes c.stk c.img u p → (σ'.mem.get? p).isSome = (x.1.1.mem.get? p).isSome :=
    fun p hn ↦ by
      rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]
      by_cases hp : poolFp (fun t p ↦ InRange (rspOf t.cpu - BitVec.ofNat 64 c.ostack) c.ostack p ∨ c.errno t.fs p)
        .create t p
      · exact Bool.eq_iff_iff.2 (hfp p hp)
      · rw [hout p hp hn]
  -- the dispatcher after the return
  have hm : ∀ p, σ'.mem[p]? ≠ x.1.1.mem[p]? → p ≠ inTaskOf c.m0.regs.fsBase.toBitVec ∧
      ∀ o j, dSlot o → j < 8 → p ≠ rspOf c.m0 - BitVec.ofNat 64 o + BitVec.ofNat 64 j := fun p hne ↦ by
    by_cases hn : newBytes c.stk c.img u p
    · have h0 := hNU p hn
      refine ⟨fun e ↦ ?_, fun o j ho hj e ↦ ?_⟩
      · have := mapped_own h.ghost (h.ghost.disp p (.inr (.inl e)))
        rw [h0] at this; cases this
      · have hD := hc.D
        unfold dSlot at ho
        have := mapped_own h.ghost (e ▸ h.dslot (o := o) (by omega) hj)
        rw [h0] at this; cases this
    · exact (hcl p hne hn).2
  obtain ⟨hpc', hB', hk'⟩ := d_ret he hc h hB rfl hr' rfl hm
  have hiff : ∀ p, (newG c.stk c.img x.1.2 c.i0 kn u).own p = .thread c.i0 ↔ x.1.2.own p = .thread c.i0 := by
    intro p
    by_cases hn : newBytes c.stk c.img u p
    · have hfr := h.ghost.free p (hNU p hn)
      simp only [newG, hn, ite_true, hfr]
      exact ⟨fun e ↦ absurd (Owner.thread.inj e) hki, fun e ↦ by cases e⟩
    · simp [newG, hn]
  have hloc := locOf_iff (σ := σ') (t := t') hiff
  have hupc : u.pc = lab startL := by
    rw [hnew.pc, hrdx]
    exact Int64.ofBitVec_toBitVec _
  obtain ⟨f', h'⟩ := h.spawn hc hinv hph ht hbj hk hT hl hr'.2.2.2.2.2.2 hnew hcl' hdom hr'.2.2.1 hupc
    (by
      rw [hloc]
      refine hseg _ (h.dMapD hc (fun p hp ↦ hdom p fun hn ↦ ?_) (fun _ _ ho ↦ ho) _) (hpc'.trans hret) hB'
        (dSpawn_keep hk' hS) hax
      have := (h.dreg p hp).2
      rw [hNU p hn] at this
      cases this)
  refine ⟨_, hof, poolStepA_site (fun p hp ↦ ?_) (h.roB hinv h'.ghost fun _ ↦ rfl) hl h'.ghost.free,
    .inl (I_act (i := .disp) hinv
    (by show dNext _ _ _ _; simp only [dNext, hph]; exact ⟨u.spur, by simp⟩) h')⟩
  by_cases hn : newBytes c.stk c.img u p
  · refine hU p (.inr ?_)
    cases e : c.m0.dmem.get? p
    · rfl
    · have := h.mapped p (by rw [e]; rfl)
      rw [hNU p hn] at this; cases this
  · exact hU p (.inl (hcl' p hp hn))

end

end X86.Conc.Rel
