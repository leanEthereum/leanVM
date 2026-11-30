/-
  Rv64mc.Proof.Bus.GkrL.Model

  What `Head.GkrL`'s proof takes of the mirror: a layer appends its samples (at least one) to the point
  (`step_ret`), so the layer loop from a positive layer, or from a nonempty point, returns a nonempty point
  (`loop_ne`), and an empty point from `verifyGkrRust depth` means `depth = 0` (`depth_zero`). And `LivePt` from the
  spec's `Post` when the point is nonempty (`livePt_of_post`: its capacity is positive, so its buffer is `Fresh`).

  ## Main results

  * `step_ret`, `loop_ne`, `depth_zero`, `livePt_of_post`
-/

import Rv64mc.Proof.Bus.GkrW.Run
import Rv64mc.Proof.Bus.BusBalW.Head.GkrL

namespace Rv64mc.Proof.Bus.GkrL

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Model LeanVM.Parameters Rv64mc.Proof.Bus.GkrW

theorem stepOf_pos (layer : ℕ) : 0 < stepOf layer := by unfold stepOf; split <;> omega

theorem afterChildren_ret (layer : ℕ) (cb cl : E) (x : List E) (cs : List (List E)) :
    Returns (afterChildren layer cb cl x cs) fun r => r.2 ≠ [] := by
  unfold afterChildren
  refine Returns.bindAll fun _ => Returns.bindAll fun _ => Returns.bind (Returns.samples _) fun y hy =>
    Returns.bindAll fun _ => Returns.pure ?_
  have := stepOf_pos layer
  intro h
  have := congrArg List.length h
  simp only [List.length_append, List.length_nil] at this
  omega

theorem afterSumcheck_ret (layer : ℕ) (cb cl : E) (x : List E) :
    Returns (afterSumcheck layer cb cl x) fun r => r.2 ≠ [] := by
  unfold afterSumcheck
  exact Returns.bindAll fun _ => Returns.bindAll fun _ => Returns.bindAll fun _ => afterChildren_ret _ _ _ _ _

theorem afterSample_ret (layer : ℕ) (values point : List E) (cb : E) :
    Returns (afterSample layer values point cb) fun r => r.2 ≠ [] := by
  unfold afterSample
  refine Returns.bindAll fun r => ?_
  obtain ⟨x, claim⟩ := r
  exact afterSumcheck_ret _ _ _ _

/-- **A layer returns a nonempty point.** -/
theorem step_ret (layer : ℕ) (values point : List E) :
    Returns (gkrStepRust layer values point) fun r => r.2 ≠ [] := by
  rw [gkrStep_eq]
  exact Returns.bindAll fun _ => Returns.bindAll fun cb => afterSample_ret _ _ _ cb

/-- **The layer loop from a positive layer or a nonempty point returns a nonempty point.** -/
theorem loop_ne (layer : ℕ) : ∀ (vs pt : List E) (t : TState) (r : List E × List E) (t' : TState),
    (gkrLoopRust layer vs pt).run t = some (r, t') → (0 < layer ∨ pt ≠ []) → r.2 ≠ [] := by
  induction layer using Nat.strong_induction_on with
  | _ layer ih =>
  intro vs pt t r t' h hc
  rcases Nat.eq_zero_or_pos layer with rfl | hl
  · rw [gkrLoop_zero] at h
    cases h
    exact hc.resolve_left (Nat.lt_irrefl 0)
  · rw [gkrLoop_pos hl] at h
    cases hs : (gkrStepRust layer vs pt).run t with
    | none => rw [hs] at h; cases h
    | some q =>
      obtain ⟨a, t1⟩ := q
      rw [hs, Option.bind_some] at h
      have := stepOf_pos layer
      exact ih _ (by omega) _ _ _ _ _ h (.inr (step_ret layer vs pt t a t1 hs))

/-- **An empty point returned means depth `0`.** -/
theorem depth_zero {t : TState} {regs : Reg → Word} {c : E} {vs : List E} {t' : TState}
    (hG : G t regs = some ((c, [], vs), t')) : (regs .x11).toNat = 0 := by
  unfold G at hG
  rw [verifyGkr_run] at hG
  cases h1 : TM.nextScalar.run t with
  | none => rw [h1] at hG; cases hG
  | some r1 =>
    cases h2 : TM.nextScalar.run r1.2 with
    | none => rw [h1, Option.bind_some, h2] at hG; cases hG
    | some r2 =>
      rw [h1, Option.bind_some, h2, Option.bind_some] at hG
      cases h3 : (gkrLoopRust (regs .x11).toNat [r1.1, r1.1, r2.1] []).run r2.2 with
      | none => rw [h3] at hG; cases hG
      | some q =>
        obtain ⟨a, t3⟩ := q
        rw [h3] at hG
        simp only [finR, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hG
        by_contra hd
        exact loop_ne _ _ _ _ a t3 h3 (.inl (Nat.pos_of_ne_zero hd)) hG.1.2.1

/-- **`LivePt` from the spec's `Post`** when the returned point is nonempty: its capacity is positive, so its
    buffer is `Fresh`, hence `Live`. -/
theorem livePt_of_post {env : Env} {t : TState} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word}
    {m' : MachineState} (hP : Spec.Bus.VerifyGkr.Post env t regs m r' m')
    (hne : ∀ c pt vs t', G t regs = some ((c, pt, vs), t') → pt ≠ []) :
    BusBalW.Head.LivePt env t regs m r' m' := by
  unfold BusBalW.Head.LivePt
  unfold Spec.Bus.VerifyGkr.Post at hP
  cases hG : (verifyGkrRust (regs .x11).toNat).run t with
  | none => trivial
  | some q =>
    obtain ⟨⟨c, pt, vs⟩, t'⟩ := q
    rw [hG] at hP
    obtain ⟨⟨ptr, cap, hv, hc⟩, -⟩ := hP
    have hn : pt.length ≠ 0 := fun h => hne c pt vs t' hG (List.eq_nil_of_length_eq_zero h)
    have hl := hv.len_le
    simp only [List.length_map] at hl
    rw [hv.ptr_eq]
    unfold Env.Live
    rcases hc with h0 | hf
    · omega
    · have := hf.2
      simp only [Layouts.E.byteSize] at this ⊢
      omega

end Rv64mc.Proof.Bus.GkrL
