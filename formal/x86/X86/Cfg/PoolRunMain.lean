module

public import X86.Cfg.PoolRunD
public import X86.Cfg.PoolRunW
public import X86.Cfg.UntilKit

/-!
# The pool's composition: the two-phase machine reaches the goal

`pool_runs`: from every state of `IA` (the relation, or Abort), the two-phase machine running the pool's code with
its local runs from `PoolSegs` inevitably reaches any goal `Q` that holds at Abort and when the dispatcher's run is at
its return (`hdone`). The step obligation of `eventually_runsE`: some thread runs (`enabled_of_inv`; the dispatcher
before its return), and every running thread takes its pending run's chosen step (`step_local`), or its site's step
(`disp_at`, `wk_at`), or ends its task (`disp_busy`, `wk_busy`); `pool_step` states it. `pool_runsU`: the same in Until
form (`eventually_runsU`), every step from a state of `IA` outside the goal.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool

@[expose] public section

variable [Host]

/-- **The pool's step obligation** (`eventually_runsE`'s, for `IA`). -/
theorem pool_step {O2 : Oracle} {c : Ctx} (hs : PoolSegs c)
    (he : EnvOk c.toEnv ((poolOracleR c.stk c.img c.errno c.ostack binPoolExt).join O2)) (hc : CtxOk c)
    (hX : ExtTraps ((poolOracleR c.stk c.img c.errno c.ostack binPoolExt).join O2)) (hok : ProgStoresOk)
    {U : BitVec 64 → Prop} (hUp : ∀ p, (poolB p ∨ c.m0.dmem.get? p = Option.none) → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p)
    (hUw : ∀ x ps a f, RelP c x ps a f → ∀ p, (dW c p ∨ ∃ d ∈ a.ws, wW c.toEnv d p) →
      U p ∧ ¬ c.F.out 0 c.F.n c.m0 p)
    {Q : DState → Prop} (hQa : ∀ x, Aborted x.1.1 → Q x)
    (hdone : ∀ x ps a f r, Inv c.F.n c.T ps → RelP c x ps a f → ps.d = .done → f c.i0 = some r → r.at → Q x) :
    ∀ x m f, IA c x m f → ¬ Q x → ∀ M : Nat → Run → Prop,
      (∀ k a, f k = some a → ¬ a.at → lstep c.toEnv a (M k) ∧ ∀ b, M k b → Eventually (lstep c.toEnv) Run.at b) →
      astepR ((poolOracleR c.stk c.img c.errno c.ostack binPoolExt).join O2) c.errno c.F c.m0 U x fun y ↦
        ∃ m' f', IA c y m' f' ∧
          (ltM m' m ∨ m' = m ∧ ∃ k a b, f k = some a ∧ ¬ a.at ∧ M k b ∧ f' = upd f k (some b)) := by
  intro x m f hI hnQ M hM
  obtain ⟨ps, a, hinv, h, rfl⟩ : I c x m f := hI.resolve_right fun ⟨hab, _⟩ ↦ hnQ (hQa x hab)
  refine ⟨?_, fun j hen ↦ ?_⟩
  · by_cases hdn : ps.d = .done
    · obtain ⟨t, ht, hst, -⟩ := h.disp
      exact ⟨c.i0, t, ht, by rw [hst]; simp [dStatus, hdn]⟩
    · obtain ⟨i, hi⟩ := enabled_of_inv hinv hdn
      cases i with
      | disp =>
        obtain ⟨t, ht, hst, -⟩ := h.disp
        exact ⟨c.i0, t, ht, by rw [hst]; simp [dStatus, hi.1]⟩
      | wk k =>
        obtain ⟨w, hw, hne⟩ := hi
        obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp hw
        have hk' : k < a.ws.length := by rw [h.len]; exact hk
        obtain ⟨t, ht, hst, -⟩ := h.wk k a.ws[k] w (List.getElem?_eq_getElem hk') hw
        exact ⟨a.ws[k].tid, t, ht, by rw [hst]; simp [wStatus, hne]⟩
  have hU := hUw x ps a f h
  by_cases hj0 : j = c.i0
  · subst hj0
    cases hb : x.2 c.i0
    · obtain ⟨t, -, -, hr1, -⟩ := h.disp
      obtain ⟨r, hr, -⟩ := hr1 hb
      by_cases hat : r.at
      · by_cases hdn : ps.d = .done
        · exact absurd (hdone x ps a f r hinv h hdn hr hat) hnQ
        · exact athreadStepR_imp (fun y hy ↦ hy.elim postA_lt fun ⟨hab, hpos⟩ ↦ postA_abort hpos hab)
            (disp_at hs he hc hX hok hUp hinv h hU hb hr hat hdn)
      · exact athreadStepR_imp (fun y hy ↦ postA_local hy)
          (step_local hX hok hc.fn hinv h hU hr hat (hM c.i0 r hr hat))
    · exact athreadStepR_imp (fun y hy ↦ postA_lt hy) (disp_busy hs hc he.errIT hinv h hb)
  · by_cases hw : ∃ d ∈ a.ws, d.tid = j
    · obtain ⟨d, hdm, rfl⟩ := hw
      obtain ⟨k, w, hd, hwk⟩ := h.wkAt hdm
      cases hb : x.2 d.tid
      · obtain ⟨t, -, -, hr1, -⟩ := h.wk k d w hd hwk
        obtain ⟨r, hr, -⟩ := hr1 hb
        by_cases hat : r.at
        · exact athreadStepR_imp (fun y hy ↦ postA_lt hy)
            (wk_at hs he hc hX hok (fun p hp ↦ hUp p (.inl hp)) hinv h hU hd hwk hb hr hat)
        · exact athreadStepR_imp (fun y hy ↦ postA_local hy)
            (step_local hX hok hc.fn hinv h hU hr hat (hM d.tid r hr hat))
      · exact athreadStepR_imp (fun y hy ↦ postA_lt hy) (wk_busy he hc hinv h hd hwk hb)
    · obtain ⟨t, ht, -⟩ := hen
      rw [(h.none j hj0 fun d hd e ↦ hw ⟨d, hd, e⟩).1] at ht
      cases ht

/-- **The pool's code reaches the goal.** -/
theorem pool_runs {O2 : Oracle} {c : Ctx} (hs : PoolSegs c)
    (he : EnvOk c.toEnv ((poolOracleR c.stk c.img c.errno c.ostack binPoolExt).join O2)) (hc : CtxOk c)
    (hX : ExtTraps ((poolOracleR c.stk c.img c.errno c.ostack binPoolExt).join O2)) (hok : ProgStoresOk)
    {U : BitVec 64 → Prop} (hUp : ∀ p, (poolB p ∨ c.m0.dmem.get? p = Option.none) → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p)
    (hUw : ∀ x ps a f, RelP c x ps a f → ∀ p, (dW c p ∨ ∃ d ∈ a.ws, wW c.toEnv d p) →
      U p ∧ ¬ c.F.out 0 c.F.n c.m0 p)
    {Q : DState → Prop} (hQa : ∀ x, Aborted x.1.1 → Q x)
    (hdone : ∀ x ps a f r, Inv c.F.n c.T ps → RelP c x ps a f → ps.d = .done → f c.i0 = some r → r.at → Q x) :
    ∀ x m f, IA c x m f →
      Eventually (astepR ((poolOracleR c.stk c.img c.errno c.ostack binPoolExt).join O2) c.errno c.F c.m0 U) Q x :=
  eventually_runsE ltM_wf (IA c) IA_runs (pool_step hs he hc hX hok hUp hUw hQa hdone)

/-- **The pool's code reaches the goal, in Until form**: every step from a state of `IA` outside the goal. -/
theorem pool_runsU {O2 : Oracle} {c : Ctx} (hs : PoolSegs c)
    (he : EnvOk c.toEnv ((poolOracleR c.stk c.img c.errno c.ostack binPoolExt).join O2)) (hc : CtxOk c)
    (hX : ExtTraps ((poolOracleR c.stk c.img c.errno c.ostack binPoolExt).join O2)) (hok : ProgStoresOk)
    {U : BitVec 64 → Prop} (hUp : ∀ p, (poolB p ∨ c.m0.dmem.get? p = Option.none) → U p ∧ ¬ c.F.out 0 c.F.n c.m0 p)
    (hUw : ∀ x ps a f, RelP c x ps a f → ∀ p, (dW c p ∨ ∃ d ∈ a.ws, wW c.toEnv d p) →
      U p ∧ ¬ c.F.out 0 c.F.n c.m0 p)
    {Q : DState → Prop} (hQa : ∀ x, Aborted x.1.1 → Q x)
    (hdone : ∀ x ps a f r, Inv c.F.n c.T ps → RelP c x ps a f → ps.d = .done → f c.i0 = some r → r.at → Q x) :
    ∀ x m f, IA c x m f →
      EventuallyU (astepR ((poolOracleR c.stk c.img c.errno c.ostack binPoolExt).join O2) c.errno c.F c.m0 U)
        (fun x ↦ (∃ m f, IA c x m f) ∧ ¬ Q x) Q x :=
  eventually_runsU ltM_wf (IA c) IA_runs (pool_step hs he hc hX hok hUp hUw hQa hdone)

end

end X86.Conc.Rel
