module

public import ProverAsm.Model.Segments.SegSim

/-!
# A segment's walk is a piece of the serial run

Under the lockstep relation (`SegSim`, or a stronger one the serial memory simulates by), a
segment's walk to its stop is matched by the serial walk to the same stop (`segWalk_sim`): each
pass of the segment's loop is a pass of the serial loop (`walkStepM_sim`), from the serial run shifted by `t`'s steps and bytecode counts and
with `t`'s Keccak steps first. The head test and the stop test read only the pc, the frame and the
streams' cursors, which the shift keeps. The escape cannot hold on the way: it is kept to the
walk's end (`segWalk_esc`), where the segment did not give up and its events are the final ones.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem GPowTable LawfulGPowTable ExecError walkStepM
  walkStep interpHead interpStep walkStep_eq_M walkStepM_steps walkStepM_sim walkStepM_pres
  maxSteps maxIndex Simulates Preserves)

@[expose] public section

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- A pass of the segment's loop, as `walkStepM` on its machine. -/
theorem segStep_eq {plan : Plan} {x z : WalkState T × SegOut}
    (h : (segInterp (T := T) plan).step x = .ok z) :
    ∃ y', walkStepM plan x.2.2.2 (toSegMem x) x.2.1 = .ok (y', z.2.1, z.2.2.2) ∧
      toSegMem z = y' ∧ z.1.2 = x.1.2 := by
  simp only [segInterp, Except.map] at h
  split at h
  · cases h
  · rename_i w hw
    cases h
    exact ⟨w.1, hw, rfl, rfl⟩

/-- The steps a segment's walk ends with are at least those it started with. -/
theorem segWalk_steps {plan : Plan} {stop : Stop} {x y : WalkState T × SegOut} {b : Bool}
    (h : Walk (segInterp (T := T) plan) stop x (.ok (b, y))) : x.2.1.steps ≤ y.2.1.steps := by
  generalize hr : (Except.ok (b, y) : Except ExecError (Bool × (WalkState T × SegOut))) = r at h
  induction h with
  | halt => cases hr; exact le_rfl
  | fault => cases hr
  | stopped => cases hr; exact le_rfl
  | fail => cases hr
  | next _ _ hst _ ih =>
    obtain ⟨_, hw, -, -⟩ := segStep_eq hst
    exact le_trans (by have := (walkStepM_steps hw).1; omega) (ih hr)

/-- **The escape is kept to a walk's end.** -/
theorem segWalk_esc {ctx : SegCtx T} (hE : Preserves (M := SegMem T) (SegEsc ctx))
    {plan : Plan} {stop : Stop} {x y : WalkState T × SegOut} {b : Bool}
    (h : Walk (segInterp (T := T) plan) stop x (.ok (b, y))) (hx : SegEsc ctx (toSegMem x)) :
    SegEsc ctx (toSegMem y) := by
  generalize hr : (Except.ok (b, y) : Except ExecError (Bool × (WalkState T × SegOut))) = r at h
  induction h with
  | halt => cases hr; exact hx
  | fault => cases hr
  | stopped => cases hr; exact hx
  | fail => cases hr
  | next _ _ hst _ ih =>
    obtain ⟨y', hw, hz, -⟩ := segStep_eq hst
    exact ih (hz ▸ walkStepM_pres hE hx hw) hr

/-- The head test reads only the pc and the frame. -/
theorem walkHead_shift (plan : Plan) (r : Run) (d : Nat) (bc : Nat → Nat) :
    Execute.walkHead plan (r.shift d bc) = Execute.walkHead plan r := rfl

/-- The stop test reads only the pc and the streams' cursors. -/
theorem reached_shift (plan : Plan) (stop : Stop) (x : WalkState T × SegOut) (u : WalkState T)
    {d : Nat} {bc : Nat → Nat} (h : u.2.1 = x.2.1.shift d bc) :
    reached (execInterp plan) stop u = reached (segInterp (T := T) plan) stop x := by
  cases stop <;> simp [reached, execInterp, segInterp, Execute.interpPc, Execute.interpCursors, h]

/-- **A segment's walk to its stop is the serial walk to it**, under a relation `R` the serial
memory simulates the segment's machine by (`SegSim`, or more), from the serial run shifted by `d`
steps and the bytecode counts `bc` with the Keccak steps `pre` first, where the segment ends
without the escape and within the step limit. -/
theorem segWalk_sim [LawfulGPowTable T] {ctx : SegCtx T} {R : Mem T → SegMem T → Prop}
    (hS : Simulates (SegEsc ctx) R) {plan : Plan}
    (hsz : plan.prog.size ≤ maxIndex) {stop : Stop}
    {x y : WalkState T × SegOut} {d : Nat} {bc : Nat → Nat} {pre : Array KeccakState}
    (hw : Walk (segInterp (T := T) plan) stop x (.ok (true, y)))
    (hy : ¬ SegEsc ctx (toSegMem y)) (hlim : d + y.2.1.steps ≤ maxSteps) :
    ∀ {u : WalkState T}, R u.1 (toSegMem x) → u.2.1 = x.2.1.shift d bc →
      u.2.2 = pre ++ x.2.2.2 →
      ∃ u', Walk (execInterp plan) stop u (.ok (true, u')) ∧ R u'.1 (toSegMem y) ∧
        u'.2.1 = y.2.1.shift d bc ∧ u'.2.2 = pre ++ y.2.2.2 := by
  generalize hr : (Except.ok (true, y) : Except ExecError (Bool × (WalkState T × SegOut))) = r
    at hw
  induction hw with
  | halt => cases hr
  | fault => cases hr
  | @stopped x hh hrc =>
    cases hr
    intro u hu hrun hks
    refine ⟨u, .stopped ?_ ?_, hu, hrun, hks⟩
    · show Execute.walkHead plan u.2.1 = _
      rw [hrun, walkHead_shift]; exact hh
    · rw [reached_shift plan stop _ u hrun]; exact hrc
  | fail => cases hr
  | @next x z res hh hrc hst hwz ih =>
    subst hr
    intro u hu hrun hks
    obtain ⟨y', hw', hz, hz1⟩ := segStep_eq hst
    have hsteps := segWalk_steps hwz
    have hlt : d + x.2.1.steps < maxSteps := by
      have := (walkStepM_steps hw').1; omega
    rcases walkStepM_sim hS (pre := pre) hsz hu hw' hlt with he | ⟨u1, hu1, hr1⟩
    · exact absurd (segWalk_esc hS.esc hwz (hz ▸ he)) hy
    · obtain ⟨u', hwu, hrel, hr', hk'⟩ := ih rfl (u := (u1, z.2.1.shift d bc, pre ++ z.2.2.2))
        (hz ▸ hr1) rfl rfl
      refine ⟨u', .next ?_ ?_ ?_ hwu, hrel, hr', hk'⟩
      · show Execute.walkHead plan u.2.1 = _
        rw [hrun, walkHead_shift]; exact hh
      · rw [reached_shift plan stop _ u hrun]; exact hrc
      · show walkStep plan u.2.2 u.1 u.2.1 = _
        rw [← walkStep_eq_M, hrun, hks, hu1]

end

end ProverAsm.Model.Segments
