module

public import LeanVM.Pcs.Zk.Refusal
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

/-! ## A failed grind or a fold challenge in `K` -/

/-- **A grind found no nonce, or one of the six fold challenges of level `0` is in `K`**, read
from the driver's last state. -/
def foldOrGrind : CauseEvent := fun _ _ z ↦
  z.2.1.driver.failed = true ∨
    ∃ x ∈ ((challengesOf z.2.1.driver.heard).drop 1).take Whir.initialFold, inK x = true

/-- The challenges of the driver's history that are in `K` are those of the game's history. -/
theorem foldInK_of_mem {history : History} {x : E}
    (hx : x ∈ ((challengesOf history).drop 1).take Whir.initialFold) (hK : inK x = true) :
    FoldInK history := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
  rw [List.getElem?_take] at hj
  split_ifs at hj with hjl
  · rw [List.getElem?_drop] at hj
    exact ⟨j, x, hjl, by rwa [Nat.add_comm] at hj, hK⟩

/-- A bound on the continuations of events of `Prop`, on the possible draws, survives a draw. -/
theorem pr_bind_mono {α : Type} (mx : ProbComp α) (f g : α → ProbComp Prop)
    (h : ∀ a ∈ support mx, Pr{let b ← f a}[b] ≤ Pr{let b ← g a}[b]) :
    Pr{let b ← mx >>= f}[b] ≤ Pr{let b ← mx >>= g}[b] := by
  have := prEvent_bind_mono_of_forall_le_of_support (m := ProbComp) mx f g (fun b ↦ b)
    (fun b ↦ b) (by simpa only [id_map'] using h)
  simpa only [id_map'] using this

/-- **The driver's reading of a failed grind or a fold challenge in `K`** is the history's. -/
theorem foldOrGrind_le_runHas (c : ZeroKnowledgeChoice × (RomSim × RomCache)) :
    Pr{let x ← causeRun foldOrGrind c}[x] ≤
      Pr{let x ← runHas realPick (fun _ τ g ↦ FoldInK (iopPart τ) ∨ g.driver.failed = true) c}[x] := by
  unfold causeRun runHas
  split_ifs with hv
  · refine pr_bind_mono _ _ _ fun masks _ ↦ ?_
    rw [prEvent_map_prop, strategyEndRun, Rpm.Free.interp_run_eq_map_runTrace, prEvent_map,
      prEvent_map_prop]
    refine prEvent_mono_of_support _ _ _ fun y hy hfold ↦ ?_
    have hh := heard_gameStrategy (realPick c.1.n c.1.data) c.1.logInvRate masks
      (GameState.start c.1.n, c.2) rfl y hy
    rcases hfold with hf | ⟨x, hx, hK⟩
    · exact .inr hf
    · refine .inl (foldInK_of_mem ?_ hK)
      rw [← hh]
      exact hx
  · exact le_rfl

/-- **A grind found no nonce, or a fold challenge of level `0` is in `K`**, with probability at
most `foldError`, the freshness term and the term of the proofs of work. -/
theorem foldOrGrind_le {distinguisher : ZeroKnowledgeDistinguisher} {Q : Nat}
    (hD : distinguisher.CallsAtMost Q) :
    Pr{let x ← choiceRun plainBase distinguisher (Common.SimState.init Common.KState320.zero, ∅) >>=
        causeRun foldOrGrind}[x] ≤
      ENNReal.ofReal foldError + ENNReal.ofReal (freshError Q) + ENNReal.ofReal grindError :=
  (prEvent_bind_mono _ _ _ foldOrGrind_le_runHas).trans (foldInK_or_grindFails_le hD)

/-! ## The sources of the simulator's edges -/

/-- **Two edges of the simulator have one source**, read from the simulator's last state. -/
def srcDup : CauseEvent := fun _ _ z ↦ ¬SrcNodup z.2.2.1

/-- The end of the game only adds edges to the simulator's. -/
theorem not_srcNodup_gamePost {choice : ZeroKnowledgeChoice}
    (z : Unit × GameState choice.n × (RomSim × RomCache)) (h : ¬SrcNodup z.2.2.1) :
    ∀ b ∈ support (gamePost plainBase choice z), ¬SrcNodup b.2.1 := by
  intro b hb hn
  have hb' : ((b.1, b.2.1), b.2.2) ∈ support (runR (gameEnd choice z.2.1) z.2.2.1 z.2.2.2) :=
    mem_support_inRom_run hb
  exact h (hn.of_suffix (runR_edges_suffix _ _ _ _ hb'))

/-- **The edges of the simulator keep distinct sources through the tail of the game.** -/
theorem srcDup_le_tail (c : ZeroKnowledgeChoice × (RomSim × RomCache)) :
    Pr{let x ← causeRun srcDup c}[x] ≤
      Pr{let b ← strategyTail plainBase realPick c}[¬SrcNodup b.2.1] := by
  unfold causeRun strategyTail
  split_ifs with hv
  · have := prEvent_bind_mono_of_forall_le_of_support (m := ProbComp) (masksLaw (c.1.n + 2))
      (fun masks ↦ srcDup c masks <$> strategyEndRun c masks)
      (fun masks ↦ strategyEndRun c masks >>= gamePost plainBase c.1) (fun b ↦ b)
      (fun b ↦ ¬SrcNodup b.2.1) (fun masks _ ↦ ?_)
    · simpa only [id_map'] using this
    · have h := prEvent_le_prEvent_bind_of_support (strategyEndRun c masks)
        (gamePost plainBase c.1) (fun z ↦ ¬SrcNodup z.2.2.1) (fun b ↦ ¬SrcNodup b.2.1)
        fun z _ hz ↦ prEvent_eq_one_of_forall_mem_support _ _ (not_srcNodup_gamePost z hz)
      simp only [id_map']
      exact h
  · simp

/-- **Two edges of the simulator have one source** with probability at most
`n² / 2^1600`, for a distinguisher of at most `n - 2^82` calls. -/
theorem srcDup_le {distinguisher : ZeroKnowledgeDistinguisher} {Q : Nat}
    (hD : distinguisher.CallsAtMost Q) :
    Pr{let x ← choiceRun plainBase distinguisher (Common.SimState.init Common.KState320.zero, ∅) >>=
        causeRun srcDup}[x] ≤
      (((Q + 2 ^ 82) * (Q + 2 ^ 82) : ℕ) : ℝ≥0∞) / 2 ^ 1600 := by
  set s0 : RomSim × RomCache := (Common.SimState.init Common.KState320.zero, ∅) with hs0
  have h1 := prEvent_bind_mono_of_forall_le_of_support (m := ProbComp)
    (choiceRun plainBase distinguisher s0)
    (causeRun srcDup) (strategyTail plainBase realPick) (fun b ↦ b) (fun b ↦ ¬SrcNodup b.2.1)
    (fun c _ ↦ by simpa only [id_map'] using srcDup_le_tail c)
  simp only [id_map'] at h1
  refine h1.trans ?_
  change Pr{let b ← strategyRun plainBase realPick distinguisher s0}[¬SrcNodup b.2.1] ≤ _
  have h2 : Pr{let b ← strategyRun plainBase realPick distinguisher s0}[¬SrcNodup b.2.1] =
      Pr{let w ← runS (lazyGame false realPick distinguisher) s0.1 s0.2}[¬SrcNodup w.1.2] := by
    have e := inRom_lazyGame plainBase (fun _ ↦ rfl) inRom_plainBase_coin realPick distinguisher s0
    rw [e.symm, inRom_run, prEvent_map]
  refine (le_of_eq h2).trans ?_
  have := srcNodup_run_le (lazyGame false realPick distinguisher) (Q + 2 ^ 82) 0
    (Common.SimState.init Common.KState320.zero) ∅ (lazyGame_cost realPick distinguisher Q hD)
    (by simp [Common.SimState.init]) (by simp [SrcNodup, Common.SimState.init])
  simpa using this

/-! ## No commitment is made -/

/-- **The first attempt's refusal**, in closed form with the largest layout: a coordinate of the
out-of-domain point in `K` (`32 / 2^128`) and the freshness of the planted root and of the inputs
of the point. -/
noncomputable def refuseHeadError (Q : Nat) : ℝ := 32 / 2 ^ 128 + ((Q : ℝ) + 2 ^ 40) / 2 ^ 200

/-- No way to decide at the end. -/
def decideNone : CauseEvent := fun _ _ z ↦ z.2.1.decide = none

/-- **The states after the distinguisher's choice have size at most `Q`.** -/
theorem choiceRun_sized {distinguisher : ZeroKnowledgeDistinguisher} {Q : Nat}
    (hD : distinguisher.CallsAtMost Q)
    {c : ZeroKnowledgeChoice × (RomSim × RomCache)}
    (hc : c ∈ support (choiceRun plainBase distinguisher
      (Common.SimState.init Common.KState320.zero, ∅))) : Sized Q c.2.1 c.2.2 := by
  have hX : Common.QueryCostAtMost (lazyOps.lift distinguisher >>= fun a ↦ pure a) callCost
      (Q + 0) :=
    lift_bind_cost distinguisher Q 0 _ hD (fun a ↦ pure a) fun a r _ ↦
      Common.isWeightBound_pure _ _ _
  rw [bind_pure] at hX
  have hmem := mem_support_inRom_run (X := lazyOps.lift distinguisher) hc
  simpa using sized_of_mem_support_runS _ hX sized_init _ hmem

/-- **No commitment is made** with probability at most `refuseHeadError Q`: the first attempt is
refused. -/
theorem decideNone_le {distinguisher : ZeroKnowledgeDistinguisher} {Q : Nat}
    (hD : distinguisher.CallsAtMost Q) :
    Pr{let x ← choiceRun plainBase distinguisher (Common.SimState.init Common.KState320.zero, ∅) >>=
        causeRun decideNone}[x] ≤ ENNReal.ofReal (refuseHeadError Q) := by
  refine pr_bind_le _ _ fun c hc ↦ ?_
  have hsz := choiceRun_sized hD hc
  unfold causeRun
  split_ifs with hv
  · refine pr_bind_le _ _ fun masks hm ↦ ?_
    have hlen := length_of_mem_support_masksLaw hm
    obtain ⟨m, rest, rfl⟩ : ∃ m rest, masks = m :: rest := by
      rcases masks with _ | ⟨m, rest⟩
      · simp [zkAttempts] at hlen
      · exact ⟨m, rest, rfl⟩
    have h1 := decide_none_le (choice := c.1) (realPick c.1.n c.1.data) c.1.logInvRate m rest c.2
    set R := runS (lazyCommit lazyOps (realPick c.1.n c.1.data) c.1.logInvRate [m]) c.2.1 c.2.2
      with hR
    have h2 : Pr{let y ← (gameEnv plainBase c.1 .plant).run (GameState.start c.1.n, c.2)}[
        ¬ ((y.1.2.all fun x ↦ !inK x) = true)] ≤ Pr{let w ← R}[w.1.1 = none] := by
      rw [gameEnv_plant_lazyCommit, prEvent_map]
      exact plant_refused_le hv _ m c.2.1 c.2.2
    have h3 := attempt_refused_le_tight hsz hv (realPick c.1.n c.1.data) m
    have hn : c.1.n ≤ 30 := by
      have h2 := hv.1.2.1
      dsimp only at h2
      unfold LeanPcs.maxVariables at h2
      omega
    have h4 : attemptErrorTight c.1.n Q ≤ refuseHeadError Q := by
      unfold attemptErrorTight refuseHeadError
      have : (c.1.n : ℝ) + 2 ≤ 32 := by exact_mod_cast (by omega : c.1.n + 2 ≤ 32)
      have := div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ 128)
      linarith
    rw [prEvent_map_prop]
    exact (h1.trans (h2.trans h3)).trans (ENNReal.ofReal_le_ofReal h4)
  · simp

/-! ## The refusals of the Merkle-lazy world -/

/-- **Two edges of the simulator have one source**, the error: at most `(Q + 2^82)` calls of `H`,
`π` and `π⁻¹`, each an inverse call that draws a source among at most as many. -/
noncomputable def srcNodupError (Q : Nat) : ℚ := ((Q : ℚ) + 2 ^ 82) ^ 2 / 2 ^ 1600

/-- **The error of the refusals of the Merkle-lazy world**, the sum of the causes' errors:
`32 / 2^128 + (Q + 2^40) / 2^200` the first commitment refused (a coordinate of the out-of-domain
point in `K`, and the freshness of its inputs), `6 / 2^128` a fold challenge of level `0` in `K`,
`(Q + 2^34) / 2^191 + (Q + 2^36) / 2^309` the freshness of the opening's challenges, `1 / 2^200` a grind
that finds no nonce, `m2Error` two equal leaves, and `srcNodupError Q` two edges of the simulator
with one source. -/
noncomputable def refusalErrorZk (Q : Nat) : ℚ :=
  (32 / 2 ^ 128 + ((Q : ℚ) + 2 ^ 40) / 2 ^ 200) + 6 / 2 ^ 128 +
    (((Q : ℚ) + 2 ^ 34) / 2 ^ 191 + ((Q : ℚ) + 2 ^ 36) / 2 ^ 309) + 1 / 2 ^ 200 + m2Error +
      srcNodupError Q

theorem refusalErrorZk_nonneg (Q : Nat) : 0 ≤ refusalErrorZk Q := by
  unfold refusalErrorZk srcNodupError m2Error
  positivity

/-- The four causes of a refusal. -/
def fourCauses : CauseEvent := fun c m z ↦ decideNone c m z ∨ (foldOrGrind c m z ∨
  (srcDup c m z ∨ PlantedCollide c.1.n c.1.logInvRate c.1.data m))

/-- A refusal is a cause among the four. -/
theorem refusalCause_imp (c : ZeroKnowledgeChoice × (RomSim × RomCache)) (m z) :
    RefusalCause c m z → fourCauses c m z := by
  unfold fourCauses RefusalCause OpenCause decideNone foldOrGrind srcDup
  rintro (h | h | h | h | h)
  · exact .inl h
  · exact .inr (.inl (.inl h))
  · exact .inr (.inl (.inr h))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

set_option exponentiation.threshold 1700 in
/-- **The Merkle-lazy world says `false` to the distinguisher that counts the refusals** with
probability at most `refusalErrorZk Q`. -/
theorem lazyFalse_le {adversary : ZkCompletenessAdversary} {Q : ℕ}
    (hA : adversary.CallsAtMost Q) :
    Pr{let b ← lazyWorld false realPick (Complete.refusalDistinguisher adversary)}[b = false] ≤
      ENNReal.ofReal (refusalErrorZk Q : ℝ) := by
  have hD := Complete.refusalDistinguisher_calls hA
  refine (prEvent_refusal_le adversary).trans ?_
  set mx := choiceRun plainBase (Complete.refusalDistinguisher adversary)
    (Common.SimState.init Common.KState320.zero, ∅) with hmx
  have h1 : Pr{let x ← mx >>= refusalCauses}[x] ≤ Pr{let x ← mx >>= causeRun fourCauses}[x] :=
    choice_mono _ fun c m z h ↦ refusalCause_imp c m z h
  refine h1.trans ((choice_or_le _ _ _).trans ?_)
  refine (add_le_add (decideNone_le hD) ((choice_or_le _ _ _).trans
    (add_le_add (foldOrGrind_le hD) ((choice_or_le _ _ _).trans
      (add_le_add (srcDup_le hD) (collide_le _)))))).trans (le_of_eq ?_)
  have p1 : 0 ≤ refuseHeadError Q := by unfold refuseHeadError; positivity
  have p2 : 0 ≤ foldError := by unfold foldError; positivity
  have p3 : 0 ≤ freshError Q := by unfold freshError; positivity
  have p4 : 0 ≤ grindError := by unfold grindError; positivity
  have p5 : (0 : ℝ) ≤ (((Q + 2 ^ 82) * (Q + 2 ^ 82) : ℕ) : ℝ) / 2 ^ 1600 := by positivity
  have p6 : (0 : ℝ) ≤ (m2Error : ℝ) := by unfold m2Error; positivity
  rw [natCast_div_two_pow, ← ENNReal.ofReal_add p2 p3, ← ENNReal.ofReal_add (add_nonneg p2 p3) p4,
    ← ENNReal.ofReal_add p5 p6, ← ENNReal.ofReal_add (add_nonneg (add_nonneg p2 p3) p4)
      (add_nonneg p5 p6), ← ENNReal.ofReal_add p1
      (add_nonneg (add_nonneg (add_nonneg p2 p3) p4) (add_nonneg p5 p6))]
  congr 1
  unfold refusalErrorZk srcNodupError refuseHeadError foldError freshError grindError
  push_cast
  ring

/-- **The Merkle-lazy world makes a commitment and opens it on a point that hides the data**,
except with probability `refusalErrorZk Q`. -/
theorem lazyRefusalRare : Complete.LazyRefusalRare lazyTrue refusalErrorZk := by
  intro adversary Q hA
  have h := lazyFalse_le hA
  have h1 : Pr{let b ← lazyWorld false realPick (Complete.refusalDistinguisher adversary)}[
      b = false] = 1 - lazyTrue (Complete.refusalDistinguisher adversary) := by
    unfold lazyTrue
    rw [← prEvent_not_eq_one_sub]
    exact prEvent_congr _ _ _ fun b ↦ by cases b <;> simp
  rw [h1] at h
  exact tsub_le_iff_left.mp h

end LeanPcs.Zk

end
