module

public import X86.Cfg.PoolRunKit
public import X86.Cfg.PoolRelDAttr
public import X86.Cfg.PoolRelDClaim2
public import X86.Cfg.PoolRelDCreate
public import X86.Cfg.PoolRelDEnd2
public import X86.Cfg.PoolRelDEntry
public import X86.Cfg.PoolRelDFutex
public import X86.Cfg.PoolRelDLoad
public import X86.Cfg.PoolRelDLoad2
public import X86.Cfg.PoolRelDLocal
public import X86.Cfg.PoolRelDLock
public import X86.Cfg.PoolRelDPub2
public import X86.Cfg.PoolRelDPublish
public import X86.Cfg.PoolRelDRelease
public import X86.Cfg.PoolRelDTask
public import X86.Cfg.PoolRelWLocal

/-!
# The pool's composition: the dispatcher's step

`disp_at`: the dispatcher at its site, not busy, before its return, takes its site lemma's step, the segment after
it from `PoolSegs`; `disp_busy`: inside a task, its end. Both land in `I` below the measure, or in Abort
(`pthread_create`, in the spawn loop, where the protocol's measure is positive).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool

@[expose] public section

variable [Host]

/-- **The dispatcher at its site.** -/
theorem disp_at {O2 : Oracle} {c : Ctx} (hs : PoolSegs c)
    (he : EnvOk c.toEnv ((poolOracleR c.stk c.img c.errno c.ostack binPoolExt).join O2)) (hc : CtxOk c)
    (hX : ExtTraps ((poolOracleR c.stk c.img c.errno c.ostack binPoolExt).join O2)) (hok : ProgStoresOk)
    {U : BitVec 64 → Prop} (hUp : ∀ p, (poolB p ∨ c.m0.dmem.get? p = Option.none) → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p)
    {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f)
    (hUw : ∀ p, (dW c p ∨ ∃ d ∈ a.ws, wW c.toEnv d p) → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p)
    (hb : x.2 c.i0 = false) {r : Run} (hr : f c.i0 = some r) (hat : r.at) (hnd : ps.d ≠ .done) :
    athreadStepR ((poolOracleR c.stk c.img c.errno c.ostack binPoolExt).join O2) c.errno c.F c.m0 U x c.i0
      fun y ↦ (∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, stut c ps a x.2)) ∨
        (Aborted y.1.1 ∧ 0 < dM c.T ps.d) := by
  generalize hD0 : dM c.T ps.d = D0
  have L : ∀ {P : DState → Prop}, athreadStepR ((poolOracleR c.stk c.img c.errno c.ostack binPoolExt).join O2)
      c.errno c.F c.m0 U x c.i0 P → athreadStepR ((poolOracleR c.stk c.img c.errno c.ostack binPoolExt).join O2)
      c.errno c.F c.m0 U x c.i0 fun y ↦ P y ∨ (Aborted y.1.1 ∧ 0 < D0) :=
    fun h ↦ athreadStepR_imp (fun _ hy ↦ .inl hy) h
  have hUP : ∀ p, poolB p → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p := fun p hp ↦ hUp p (.inl hp)
  have hUD : ∀ p, dW c p → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p := fun p hp ↦ hUw p (.inl hp)
  have hUC : ∀ p, (dW c p ∨ c.m0.dmem.get? p = Option.none) → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p :=
    fun p hp ↦ hp.elim (hUD p) fun hn ↦ hUp p (.inr hn)
  have hg : dGoal c ps.d a.qd r.s := by
    obtain ⟨t, -, -, h1, -⟩ := h.disp
    obtain ⟨r', hr', -, hgl, -⟩ := h1 hb
    rw [hr] at hr'; cases hr'
    have : r.goal r.s := hat
    rwa [hgl] at this
  have hcnt : ps.d.post = true → ps.sleeping < 2 ^ 32 ∧ ps.running < 2 ^ 32 := counts_lt hc hinv
  have hT0 : (ps.d = .publish ∨ ps.d.post = true) → 0 < c.T := fun h' ↦ by
    have := hinv.started (hinv.stPost h'); omega
  cases hd : ps.d with
  | done => exact absurd hd hnd
  | entry =>
    exact L (site_dEntry he hc hinv h hd hr hat fun s hm h1 h2 h3 h4 h5 h6 h7 ↦ hs.dEntry s h1 h2 h3 h4 h5 h6 h7 hm)
  | inlineTask =>
    by_cases hn0 : c.F.n = 0
    · exact L (site_dInline0 he hX hok hc hUD hinv h hd hn0 hr hat fun s hm h1 h2 ↦ hs.dInline0 0 s h1 h2 hm)
    · exact L (site_dTaskStartI hc hinv h hd (Nat.pos_of_ne_zero hn0) hr hat)
  | lockAcq =>
    exact L (site_dLockAcq he hc hUP hinv h hd hr hat fun s hm h1 h2 h3 h4 ↦
      hs.dLockAcq (by have := hinv.lockT hd; omega) ps.started s h1 h2 h3 h4 hm)
  | spawn k =>
    have hkT : k < c.T := by have := (hinv.spawn k hd).2; omega
    rw [hd] at hg
    rcases hg with ⟨hq, -⟩ | ⟨hq, -⟩ | ⟨rfl, hq, -⟩ | ⟨hk, hq, -⟩ | ⟨hk, hq, -⟩ | ⟨hk, hq, -⟩
    · exact L (site_dStarted he hc hinv h (.inl ⟨k, hd⟩) hq hr hat fun s hm h1 h2 h3 h4 h5 ↦
        hs.dStarted ps.d ps.started (.inl ⟨⟨k, hd⟩, (hinv.spawn k hd).1⟩) s h1 h2 h3 h4 h5 hm)
    · exact L (site_dAttr he hc hUD hinv h hd hq (.inr (.inr rfl)) hr hat
        (by by_cases hk : k = 0 <;> simp [stutD, hk])
        fun s hm h1 h2 h3 h4 h5 ↦ hs.dAttr k 67 hkT (.inr (.inr rfl)) s h1 h2 h3 h4 h5 hm)
    · exact L (site_dSpawn0 hX hok hc hUD hinv h hd hr hat fun s hm hg' ↦ hs.dSpawn0 s (hq ▸ hg') hm)
    · exact L (site_dAttr he hc hUD hinv h hd hq (.inl rfl) hr hat (by simp [stutD])
        fun s hm h1 h2 h3 h4 h5 ↦ hs.dAttr k 52 hkT (.inl ⟨rfl, hk⟩) s h1 h2 h3 h4 h5 hm)
    · exact L (site_dAttr he hc hUD hinv h hd hq (.inr (.inl rfl)) hr hat (by simp [stutD])
        fun s hm h1 h2 h3 h4 h5 ↦ hs.dAttr k 57 hkT (.inr (.inl ⟨rfl, hk⟩)) s h1 h2 h3 h4 h5 hm)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact athreadStepR_imp (fun _ hy ↦ hy.imp_right fun hab ↦ ⟨hab, by rw [← hD0, hd]; simp [dM]⟩)
        (site_dCreate he hc hUC hinv h hd hq hr hat fun s hm h1 h2 h3 h4 ↦ hs.dCreate k' s h1 h2 h3 h4 hm)
  | setStarted => exact L (site_dSetStarted he hc hUP hinv h hd hr hat fun s hm h1 h2 h3 ↦ hs.dSetStarted s h1 h2 h3 hm)
  | publish =>
    have P := fun {q q' : Nat} (hp : (q = 90 ∧ q' = 91) ∨ (q = 91 ∧ q' = 92) ∨ (q = 92 ∧ q' = 93) ∨
        (q = 93 ∧ q' = 94) ∨ (q = 94 ∧ q' = 96) ∨ (q = 96 ∧ q' = 97)) (hqa : a.qd = q) ↦
      L (site_dPubStore he hc hUP hinv h hd hp hqa hr hat fun s hm h1 h2 h3 ↦
        hs.dPubStore (hT0 (.inl hd)) q q' hp s h1 h2 h3 hm)
    rw [hd] at hg
    obtain ⟨-, -, ⟨hq, -⟩ | ⟨hq, -⟩ | ⟨hq, -⟩⟩ := hg
    · exact L (site_dStarted he hc hinv h (.inr hd) hq hr hat fun s hm h1 h2 h3 h4 h5 ↦
        hs.dStarted ps.d ps.started (.inr ⟨hd, hinv.stPost (.inl hd)⟩) s h1 h2 h3 h4 h5 hm)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with hq | hq | hq | hq | hq | hq
      · exact P (q' := 91) (by decide) hq
      · exact P (q' := 92) (by decide) hq
      · exact P (q' := 93) (by decide) hq
      · exact P (q' := 94) (by decide) hq
      · exact P (q' := 96) (by decide) hq
      · exact L (site_dPublish he hc hUP hinv h hd hq hr hat)
    · exact P (q' := 97) (by decide) hq
  | wakeCheck =>
    exact L (site_dWakeCheck he hc hinv h hd hr hat
      fun s hm h1 h2 h3 h4 ↦ hs.dWakeCheck ps.sleeping (hcnt (by rw [hd]; rfl)).1 s h1 h2 h3 h4 hm)
  | wakeP => exact L (site_dWake he hc hUD hinv h hd hr hat fun s hm h1 h2 h3 ↦ hs.dWake s h1 h2 h3 hm)
  | observe =>
    rw [hd] at hg
    obtain ⟨-, ⟨hq, -⟩ | ⟨hq, -⟩⟩ := hg
    · exact L (site_dCtr he hc hinv h hd hq hr hat fun s hm h1 h2 h3 h4 h5 ↦
      hs.dCtr (hT0 (.inr (by rw [hd]; rfl))) 108 ps.counter (.inl rfl) h.ctrLt s h1 h2 h3 h4 h5 hm)
    · exact L (site_dCtr he hc hinv h hd hq hr hat fun s hm h1 h2 h3 h4 h5 ↦
      hs.dCtr (hT0 (.inr (by rw [hd]; rfl))) 121 ps.counter (.inr rfl) h.ctrLt s h1 h2 h3 h4 h5 hm)
  | claim b => exact L (site_dClaim he hc hUP hinv h hd hr hat fun s hm h1 h2 h3 h4 h5 h6 h7 h8 ↦
      hs.dClaim ps.counter b s h1 h2 h3 h4 h5 h6 h7 h8 hm)
  | task s e => exact L (site_dTaskStartD hc hinv h hd hr hat)
  | spinR b =>
    exact L (site_dSpin he hc hinv h hd hr hat
      fun s hm h1 h2 h3 h4 h5 ↦
        hs.dSpin b ps.running (hinv.spinR b hd) (hcnt (by rw [hd]; rfl)).2 s h1 h2 h3 h4 h5 hm)
  | checkR => exact L (site_dCheck he hc hinv h hd hr hat fun s hm h1 h2 h3 ↦
      hs.dCheck ps.running (hcnt (by rw [hd]; rfl)).2 s h1 h2 h3 hm)
  | waitR rr => exact L (site_dWait he hc hUD hinv h hd hr hat fun s hm h1 h2 ↦ hs.dWait s h1 h2 hm)
  | blockedR =>
    intro t ht hrun
    obtain ⟨t', ht', hst, -⟩ := h.disp
    rw [ht] at ht'; cases ht'
    rw [hst, hd] at hrun
    simp [dStatus] at hrun
  | release =>
    rw [hd] at hg
    obtain ⟨-, ⟨hq, -⟩ | ⟨hq, -⟩⟩ := hg
    · exact L (site_dPanic he hc hUP hinv h hd hq hr hat fun s hm h1 h2 h3 ↦ hs.dPanic s h1 h2 h3 hm)
    · exact L (site_dUnlock he hc hUP hinv h hd hq hr hat fun s hm h1 h2 h3 h4 ↦ hs.dUnlock s h1 h2 h3 h4 hm)

/-- **The dispatcher inside a task**: its end. -/
theorem disp_busy {O : Oracle} {c : Ctx} (hs : PoolSegs c) (hc : CtxOk c) (hIT : ∀ fs p, c.errno fs p → p ≠ inTaskOf fs)
    {U : BitVec 64 → Prop} {x : DState}
    {ps : PS} {a : Aux} {f : Nat → Option Run} (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f)
    (hb : x.2 c.i0 = true) :
    athreadStepR O c.errno c.F c.m0 U x c.i0
      fun y ↦ ∃ m' f', I c y m' f' ∧ ltM m' (μ c.F.n c.T ps, stut c ps a x.2) := by
  rcases h.busyD hb with ⟨s, e, hd⟩ | ⟨hd, hn⟩
  · exact site_dTaskEnd hc hIT hinv h hb hd
  · exact site_dInlineEnd hc hIT hinv h hb hd hn fun s hm h1 h2 ↦ hs.dInlineEnd 0 s h1 h2 hm

end

end X86.Conc.Rel
