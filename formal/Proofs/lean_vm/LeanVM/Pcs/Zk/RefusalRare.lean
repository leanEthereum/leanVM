module

public import LeanVM.Pcs.Zk.RefusalDecide
public import LeanVM.Pcs.Zk.RefusalSrc
public import LeanVM.Pcs.Zk.Step.M2Rows

/-!
# The causes of a refusal, one at a time

`causeRun E`: whether an event `E` of the masks and of the last state of the strategy's run
holds, after the distinguisher's choice. `prEvent_refusal_le` reads a refusal as the union of its
causes (`RefusalCause`); this file splits that union into the causes the proof bounds one by one.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-- The type of an event of the strategy's run, after a choice. -/
abbrev CauseEvent : Type :=
  (c : ZeroKnowledgeChoice × (RomSim × RomCache)) → List (Vector K (2 ^ (c.1.n + 2))) →
    (Unit × GameState c.1.n × (RomSim × RomCache)) → Prop

/-- **Whether an event of the strategy's run holds**, after the distinguisher's choice and the state
it leaves: on an admitted layout the masks are drawn and the strategy runs in the environment.
Never on another layout. -/
noncomputable def causeRun (E : CauseEvent) (c : ZeroKnowledgeChoice × (RomSim × RomCache)) :
    ProbComp Prop :=
  if ZkValid c.1.n c.1.logInvRate then
    masksLaw (c.1.n + 2) >>= fun masks ↦ E c masks <$> strategyEndRun c masks
  else pure False

theorem refusalCauses_eq (c : ZeroKnowledgeChoice × (RomSim × RomCache)) :
    refusalCauses c = causeRun (fun c masks z ↦ RefusalCause c masks z) c := rfl

theorem prEvent_map_prop {α : Type} (mx : ProbComp α) (P : α → Prop) :
    Pr{let x ← P <$> mx}[x] = Pr{let a ← mx}[P a] := by
  simp

/-- A bound on the continuations of events of `Prop` by the sum of two others survives a draw. -/
theorem pr_bind_le_add {α : Type} (mx : ProbComp α) (f g k : α → ProbComp Prop)
    (h : ∀ a ∈ support mx, Pr{let b ← f a}[b] ≤ Pr{let b ← g a}[b] + Pr{let b ← k a}[b]) :
    Pr{let b ← mx >>= f}[b] ≤ Pr{let b ← mx >>= g}[b] + Pr{let b ← mx >>= k}[b] := by
  have := prEvent_bind_le_add_of_forall_le_of_support (m := ProbComp) mx f g k (fun b ↦ b)
    (fun b ↦ b) (fun b ↦ b) (by simpa only [id_map'] using h)
  simpa only [id_map'] using this

/-- A bound on the continuations of events of `Prop` survives a draw. -/
theorem pr_bind_le {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop) {ε : ℝ≥0∞}
    (h : ∀ a ∈ support mx, Pr{let b ← f a}[b] ≤ ε) : Pr{let b ← mx >>= f}[b] ≤ ε := by
  have := prEvent_bind_le_of_forall_le_of_support (m := ProbComp) mx f (fun b ↦ b)
    (by simpa only [id_map'] using h)
  simpa only [id_map'] using this

/-- A continuation that never has the event, outside an event of the draw. -/
theorem pr_bind_le_prEvent {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop) (p : α → Prop)
    (h : ∀ a ∈ support mx, ¬p a → Pr{let b ← f a}[b] = 0) :
    Pr{let b ← mx >>= f}[b] ≤ Pr{let a ← mx}[p a] := by
  have := prEvent_bind_le_prEvent_of_support (m := ProbComp) mx f p (fun b ↦ b)
    (by simpa only [id_map'] using h)
  simpa only [id_map'] using this

/-- A stronger event is less likely. -/
theorem causeRun_mono {E F : CauseEvent} (h : ∀ c m z, E c m z → F c m z)
    (c : ZeroKnowledgeChoice × (RomSim × RomCache)) :
    Pr{let x ← causeRun E c}[x] ≤ Pr{let x ← causeRun F c}[x] := by
  unfold causeRun
  split_ifs
  · refine prEvent_bind_mono _ _ _ fun m ↦ ?_
    rw [prEvent_map_prop, prEvent_map_prop]
    exact prEvent_mono _ _ _ fun z hz ↦ h _ _ _ hz
  · exact le_rfl

/-- **A union of two events** is at most the sum of their probabilities. -/
theorem causeRun_or_le (E F : CauseEvent) (c : ZeroKnowledgeChoice × (RomSim × RomCache)) :
    Pr{let x ← causeRun (fun c m z ↦ E c m z ∨ F c m z) c}[x] ≤
      Pr{let x ← causeRun E c}[x] + Pr{let x ← causeRun F c}[x] := by
  unfold causeRun
  split_ifs
  · refine pr_bind_le_add _ _ _ _ fun m _ ↦ ?_
    rw [prEvent_map_prop, prEvent_map_prop, prEvent_map_prop]
    exact prEvent_or_le _ _ _
  · simp

/-- The same, after the distinguisher's choice. -/
theorem choice_or_le (mx : ProbComp (ZeroKnowledgeChoice × (RomSim × RomCache)))
    (E F : CauseEvent) :
    Pr{let x ← mx >>= causeRun (fun c m z ↦ E c m z ∨ F c m z)}[x] ≤
      Pr{let x ← mx >>= causeRun E}[x] + Pr{let x ← mx >>= causeRun F}[x] :=
  pr_bind_le_add _ _ _ _ fun c _ ↦ causeRun_or_le E F c

/-- The same, from a stronger event. -/
theorem choice_mono (mx : ProbComp (ZeroKnowledgeChoice × (RomSim × RomCache)))
    {E F : CauseEvent} (h : ∀ c m z, E c m z → F c m z) :
    Pr{let x ← mx >>= causeRun E}[x] ≤ Pr{let x ← mx >>= causeRun F}[x] :=
  prEvent_bind_mono _ _ _ fun c ↦ causeRun_mono h c

/-! ## Two equal leaves -/

/-- **Two leaves of the committed tables have the same bytes** with probability at most
`m2Error`. -/
theorem collide_le (mx : ProbComp (ZeroKnowledgeChoice × (RomSim × RomCache))) :
    Pr{let x ← mx >>= causeRun fun c m _ ↦ PlantedCollide c.1.n c.1.logInvRate c.1.data m}[x] ≤
      ENNReal.ofReal m2Error := by
  refine pr_bind_le _ _ fun c _ ↦ ?_
  unfold causeRun
  split_ifs with hv
  · refine (pr_bind_le_prEvent _ _
      (fun m ↦ PlantedCollide c.1.n c.1.logInvRate c.1.data m) fun m _ hm ↦ ?_).trans
      (plantedCollide_le hv c.1.data)
    rw [prEvent_map_prop]
    exact prEvent_eq_zero_of_forall_not _ _ fun _ h ↦ hm h
  · simp

end LeanPcs.Zk

end
