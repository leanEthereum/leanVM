module

public import X86.Cfg.PoolRelLocal
public import X86.Cfg.TsoKrakenRed2

/-!
# A thread on its pending run: the composition's local obligation

`step_local`: from a related state, a thread whose run has not reached its site, for any chosen next step `M` of the
run whose states reach the site, takes a step of the two-phase machine (`athreadStepR`): it is neither busy nor at the
task's entry (the pool's code is not the task's, `hfn`), not at an external entry (a trap), and its step is the run's
(`dexec_local`), writing only its bytes in the run's write set, which the pool's steps may write (`hU`). The state
after is related again with the same protocol state, the measure unchanged and the run moved along `M`: the second
disjunct of `eventually_runsE`'s step obligation.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool

@[expose] public section

variable [Host]

/-- **A local step of a pool thread**, on the relation. -/
theorem step_local {O : Oracle} (hX : ExtTraps O) (hok : ProgStoresOk) {c : Ctx} {U : BitVec 64 → Prop}
    (hfn : ∀ pc, poolPc c.toEnv pc → pc ≠ c.F.fn) {x : DState} {ps : PS} {a : Aux} {f : Nat → Option Run}
    (hinv : Inv c.F.n c.T ps) (h : RelP c x ps a f)
    (hU : ∀ p, (dW c p ∨ ∃ d ∈ a.ws, wW c.toEnv d p) → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p)
    {M : Nat → Run → Prop} {j : Nat} {r : Run} (hr : f j = some r) (hn : ¬ r.at)
    (hM : lstep c.toEnv r (M j) ∧ ∀ b, M j b → Eventually (lstep c.toEnv) Run.at b) :
    athreadStepR O c.errno c.F c.m0 U x j fun y ↦ ∃ m' f', I c y m' f' ∧ (ltM m' (μ c.F.n c.T ps, stut c ps a x.2) ∨
      m' = (μ c.F.n c.T ps, stut c ps a x.2) ∧ ∃ k a b, f k = some a ∧ ¬ a.at ∧ M k b ∧ f' = upd f k (some b)) := by
  have hj : ∃ t Wj, x.1.1.threads j = some t ∧ x.2 j = false ∧ r.s = locOf x.1.1 x.1.2 j t ∧ r.W = Wj ∧
      ((j = c.i0 ∧ Wj = dW c) ∨ ∃ d ∈ a.ws, d.tid = j ∧ Wj = wW c.toEnv d) := by
    by_cases hj0 : j = c.i0
    · subst hj0
      obtain ⟨t, ht, -, h1, h2⟩ := h.disp
      cases hb : x.2 c.i0
      · obtain ⟨r0, hr0, hs, -, hw, -, -, -⟩ := h1 hb
        rw [hr] at hr0
        cases hr0
        exact ⟨t, dW c, ht, rfl, hs, hw, .inl ⟨rfl, rfl⟩⟩
      · rw [(h2 hb).1] at hr
        cases hr
    · by_cases hw : ∃ d ∈ a.ws, d.tid = j
      · obtain ⟨d, hd, rfl⟩ := hw
        obtain ⟨k, w, hdk, hwk⟩ := h.wkAt hd
        obtain ⟨t, ht, -, h1, h2⟩ := h.wk k d w hdk hwk
        cases hb : x.2 d.tid
        · obtain ⟨r0, hr0, hs, -, hW, -, -, -⟩ := h1 hb
          rw [hr] at hr0
          cases hr0
          exact ⟨t, wW c.toEnv d, ht, rfl, hs, hW, .inr ⟨d, hd, rfl, rfl⟩⟩
        · rw [(h2 hb).1] at hr
          cases hr
      · rw [(h.none j hj0 fun d hd e ↦ hw ⟨d, hd, e⟩).2.1] at hr
        cases hr
  obtain ⟨t, Wj, ht, hbj, hrs, hrW, hWj⟩ := hj
  obtain ⟨⟨hpc, hlk, hstep⟩, hMev⟩ := hM
  have hpc' : t.pc = r.s.pc := by rw [hrs]; rfl
  intro t1 ht1 _
  rw [ht] at ht1
  cases ht1
  have hx : ¬ O.isExt t.pc := fun hx' ↦ hX r.s _ (hpc' ▸ hx') hstep
  refine ⟨fun hb ↦ absurd (hbj.symm.trans hb) (by decide), fun _ hf ↦ absurd hf (hpc' ▸ hfn _ hpc),
    fun _ _ ↦ ⟨fun hx' ↦ absurd hx' hx, ?_⟩⟩
  rw [hrs] at hstep
  refine dexec_local krakenFrame krakenSameDom (krakenStores hok) ht hx (hpc' ▸ hlk) hstep ?_
  rintro s0 ⟨hso, hfr0, hm⟩ hdom
  have hs0n : ∀ p, ¬ ownOf x.1.2 j p → s0.data.dmem.get? p = Option.none := fun p ho ↦ by
    have := hdom p
    rw [rget_not ho] at this
    cases h0 : s0.data.dmem.get? p with
    | none => rfl
    | some v => rw [h0] at this; exact absurd (this.mp rfl) (by decide)
  have hval : ∀ p, (liftView x.1.1.mem (ownOf x.1.2 j) s0.data.dmem).get? p ≠ x.1.1.mem.get? p →
      x.1.2.own p = .thread j ∧ Wj p := by
    intro p hne
    by_cases ho : ownOf x.1.2 j p
    · refine ⟨ho, Classical.byContradiction fun hw ↦ hne ?_⟩
      rw [liftView_of ho, hso p (hrW ▸ hw)]
      exact rget_of ho
    · exact absurd (liftView_not ho (hs0n p ho)) hne
  have hmem : ∀ p, (liftView x.1.1.mem (ownOf x.1.2 j) s0.data.dmem)[p]? ≠ x.1.1.mem[p]? →
      x.1.2.own p = .thread j ∧ Wj p := fun p hne ↦ hval p (by
        rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]; exact hne)
  have hdom' : ∀ p, ((liftView x.1.1.mem (ownOf x.1.2 j) s0.data.dmem).get? p).isSome =
      (x.1.1.mem.get? p).isSome := by
    intro p
    by_cases ho : ownOf x.1.2 j p
    · rw [liftView_of ho, ← rget_of (m := x.1.1.mem) ho]
      exact Bool.eq_iff_iff.mpr (hdom p)
    · rw [liftView_not ho (hs0n p ho)]
  have hrel := h.local ht hbj hWj (t' := { t with
      cpu := { s0.data with dmem := liftView x.1.1.mem (ownOf x.1.2 j) s0.data.dmem }, pc := s0.pc })
    (σ' := x.1.1.after j t ⟨{ s0.data with dmem := liftView x.1.1.mem (ownOf x.1.2 j) s0.data.dmem }, s0.pc⟩)
    rfl rfl rfl rfl hmem hdom' hr (r' := ⟨s0, r.goal, r.W, r.fr⟩) (locOf_after hdom).symm rfl rfl rfl hfr0 (hMev _ hm)
  refine ⟨⟨fun p hp ↦ ?_, (h.roB hinv h.ghost id), rfl, fun p k hp hk ↦ ⟨?_, hk⟩⟩,
    _, _, ⟨ps, a, hinv, hrel, rfl⟩, .inr ⟨rfl, j, r, _, hr, hn, hm, rfl⟩⟩
  · refine Classical.byContradiction fun hne ↦ hp ?_
    have := hval p hne
    exact hU p (by
      rcases hWj with ⟨-, rfl⟩ | ⟨d, hd, -, rfl⟩
      · exact .inl this.2
      · exact .inr ⟨d, hd, this.2⟩)
  · have := hdom' p
    have hp' : (liftView x.1.1.mem (ownOf x.1.2 j) s0.data.dmem).get? p = Option.none := hp
    rw [hp'] at this
    cases h' : x.1.1.mem.get? p with
    | none => rfl
    | some v => rw [h'] at this; cases this

end

end X86.Conc.Rel
