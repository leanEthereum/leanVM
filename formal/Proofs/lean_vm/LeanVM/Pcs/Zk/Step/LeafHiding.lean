module

public import LeanVM.Pcs.Zk.Step.LeafEnv

/-!
# A distinguisher whose point hides the data turns the history bad as often

A distinguisher is turned into one whose point always hides the data (`hidingDistinguisher`), of
the same number of calls (`hidingDistinguisher_callsAtMost`). The history of its run turns bad
(`LeafBad`) at least as often (`turnsLeafBadPlain_le_hiding`): the two runs are one until an
`announce`, which the first answers by nothing where its point does not hide the data, ending the
history, and the second by a point; a history that is bad when it ends so is bad however it goes
on (`everBad_leafBad_none`).
-/

@[expose] public section

namespace Rpm.Free

open OracleComp

variable {Q : Type} {A : Q → Type} {α β σ : Type}

/-- A cost before a continuation holds for a weaker condition on what the continuation gets. -/
theorem QueryCostWithin.mono {cost : Q → Nat} {next next' : α → Nat → Prop}
    (h : ∀ a r, next a r → next' a r) :
    ∀ (c : Free Q A α) (budget : Nat), c.QueryCostWithin cost budget next →
      c.QueryCostWithin cost budget next'
  | .pure a, budget, hc => h a budget hc
  | .query _ k, _, hc => ⟨hc.1, fun r ↦ QueryCostWithin.mono h (k r) _ (hc.2 r)⟩

/-- A computation whose value is read through `f` has the cost of the computation. -/
theorem queryCostWithin_map (cost : Q → Nat) (f : α → β) (next : β → Nat → Prop) :
    ∀ (c : Free Q A α) (budget : Nat),
      c.QueryCostWithin cost budget (fun a r ↦ next (f a) r) →
        (c >>= fun a ↦ pure (f a)).QueryCostWithin cost budget next
  | .pure _, _, hc => hc
  | .query _ k, _, hc => ⟨hc.1, fun r ↦ queryCostWithin_map cost f next (k r) _ (hc.2 r)⟩

/-- **An event of the transcript of a run that starts with a move**: the move's answer, then the
event of the rest. -/
theorem prEvent_runTrace_query (env : (q : Q) → StateT σ ProbComp (A q)) (q : Q)
    (k : A q → Free Q A α) (s : σ) (ev : Transcript Q A → Prop) :
    Pr{let y ← (Free.query q k).runTrace env s}[ev (Trace.transcript y.1)] =
      prEvent ((env q).run s >>= fun z ↦
        (fun y ↦ ev ((⟨q, z.1⟩ : (q : Q) × A q) :: Trace.transcript y.1)) <$>
          (k z.1).runTrace env z.2) := by
  rw [runTrace_query]
  simp only [map_bind, Functor.map_map, Trace.transcript_cons]

end Rpm.Free

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open Rpm.Free (Trace)
open scoped ENNReal

/-! ## The distinguisher -/

/-- **A distinguisher whose point hides the data**: its choice read through `hidingChoice`. -/
def hidingDistinguisher (distinguisher : ZeroKnowledgeDistinguisher) :
    ZeroKnowledgeDistinguisher :=
  distinguisher >>= fun c ↦ pure (hidingChoice c)

/-- The distinguisher whose point hides the data makes as many calls. -/
theorem hidingDistinguisher_callsAtMost {distinguisher : ZeroKnowledgeDistinguisher} {Q : Nat}
    (hD : distinguisher.CallsAtMost Q) : (hidingDistinguisher distinguisher).CallsAtMost Q := by
  refine Rpm.Free.queryCostWithin_map _ hidingChoice _ distinguisher Q
    (Rpm.Free.QueryCostWithin.mono (fun c rest h commitment ↦ ?_) distinguisher Q hD)
  refine Rpm.Free.queryCostWithin_map _ (fun pd ↦ (hidePoint pd.1, pd.2)) _ _ rest
    (Rpm.Free.QueryCostWithin.mono (fun pd left h ↦ ?_) _ _ (h commitment))
  obtain ⟨p, decide⟩ := pd
  exact h

/-- **The choice of the distinguisher whose point hides the data**, in the run: the
distinguisher's choice read through `hidingChoice`, with the state it leaves. -/
theorem choiceRun_hiding (distinguisher : ZeroKnowledgeDistinguisher) (s : RomSim × RomCache) :
    choiceRun plainBase (hidingDistinguisher distinguisher) s =
      choiceRun plainBase distinguisher s >>= fun c ↦ pure (hidingChoice c.1, c.2) := by
  rw [choiceRun, choiceRun, hidingDistinguisher, lazyOps_lift_bind, inRom_bind, StateT.run_bind]
  refine bind_congr fun c ↦ ?_
  rw [lazyOps_lift_pure, inRom_pure, StateT.run_pure]

/-! ## The two environments -/

/-- The environment of a hiding choice plants as the choice's. -/
theorem gameEnv_hiding_plant (c : ZeroKnowledgeChoice) :
    gameEnv plainBase (hidingChoice c) .plant = gameEnv plainBase c .plant := rfl

/-- The environment of a hiding choice answers a move of the script as the choice's. -/
theorem gameEnv_hiding_iop (c : ZeroKnowledgeChoice) (mv : Move Word) :
    gameEnv plainBase (hidingChoice c) (.iop mv) = gameEnv plainBase c (.iop mv) := rfl

/-- The script's moves run alike in the two environments. -/
theorem runTrace_iopMoves_hiding (c : ZeroKnowledgeChoice) {α : Type}
    (x : Rpm.Free (Move Word) Move.Answer α) (st : GameState c.n × (RomSim × RomCache)) :
    (iopMoves x).runTrace (gameEnv plainBase (hidingChoice c)) st =
      (iopMoves x).runTrace (gameEnv plainBase c) st := by
  induction x generalizing st with
  | pure a => rfl
  | query q k ih =>
    rw [iopMoves, Rpm.Free.runTrace_query, Rpm.Free.runTrace_query, gameEnv_hiding_iop]
    exact bind_congr fun z ↦ by rw [ih]

/-- The moves of an opening run alike in the two environments. -/
theorem runTrace_openingMoves_hiding (c : ZeroKnowledgeChoice) (pick : Pick c.n)
    (m : Vector K (2 ^ (c.n + 2))) (r : Option (Vector E c.n × E × List E))
    (st : GameState c.n × (RomSim × RomCache)) :
    (openingMoves pick c.logInvRate m r).runTrace (gameEnv plainBase (hidingChoice c)) st =
      (openingMoves pick c.logInvRate m r).runTrace (gameEnv plainBase c) st := by
  rcases r with _ | ⟨p, v, z⟩
  · rfl
  · exact runTrace_iopMoves_hiding c _ st

/-- **The start of an opening at a point**, in the game's own state: the out-of-domain point and
the seed, and the first state of the run of the opening. -/
def announceOpen (c : ZeroKnowledgeChoice) (o : E) (g : GameState c.n) (p : Vector E c.n)
    (decide : Option Proof → Rpm.Comp Bool) :
    OracleComp LSpec (Option (Vector E c.n × E × List E) × GameState c.n) :=
  openStep c.n c.logInvRate ⟨plantedRoot c.n c.logInvRate g.levels, o⟩ p
      (evalWords c.data p.toList) >>= fun w ↦
    pure (some (p, evalWords c.data p.toList, w.1),
      { g with
        commitment := ⟨plantedRoot c.n c.logInvRate g.levels, o⟩
        decide := some decide, claim := some (p, evalWords c.data p.toList)
        driver := openDriver c.n c.logInvRate g.levels
          ⟨plantedRoot c.n c.logInvRate g.levels, o⟩ p (evalWords c.data p.toList) w.1 w.2 })

/-- An `announce` in the game: the distinguisher's point, and the start of an opening there if
the point hides the data. -/
theorem gameMove_announce_eq (c : ZeroKnowledgeChoice) (o : E) (g : GameState c.n) :
    (gameMove c (.announce o)).run g =
      lazyOps.lift (c.choosePoint ⟨plantedRoot c.n c.logInvRate g.levels, o⟩) >>= fun pd ↦
        if Zk.hides pd.1 = true then announceOpen c o g pd.1 pd.2
        else pure (none,
          { g with
            commitment := ⟨plantedRoot c.n c.logInvRate g.levels, o⟩
            decide := some pd.2, claim := none }) :=
  gameMove_announce_run c o g

/-- An `announce` in the game of a hiding choice: the distinguisher's point, and the start of an
opening at the point read through `hidePoint`. -/
theorem gameMove_announce_hiding (c : ZeroKnowledgeChoice) (hn : 7 ≤ c.n) (o : E)
    (g : GameState c.n) :
    (gameMove (hidingChoice c) (.announce o)).run g =
      lazyOps.lift (c.choosePoint ⟨plantedRoot c.n c.logInvRate g.levels, o⟩) >>= fun pd ↦
        announceOpen c o g (hidePoint pd.1) pd.2 := by
  rw [gameMove_announce_run]
  show lazyOps.lift (c.choosePoint _ >>= fun pd ↦ pure (hidePoint pd.1, pd.2)) >>= _ = _
  rw [lazyOps_lift_bind, bind_assoc]
  refine bind_congr fun pd ↦ ?_
  rw [lazyOps_lift_pure, pure_bind]
  simp only [hides_hidePoint hn pd.1, ↓reduceIte]
  rfl

/-- A move of the environment, then a continuation, as the move in the game run in the
random-oracle model. -/
theorem gameEnv_run_bind (c : ZeroKnowledgeChoice) (q : GMove c.n)
    (st : GameState c.n × (RomSim × RomCache)) {β : Type}
    (F : q.Answer × (GameState c.n × (RomSim × RomCache)) → ProbComp β) :
    (gameEnv plainBase c q).run st >>= F =
      (inRom plainBase ((gameMove c q).run st.1)).run st.2 >>= fun r ↦
        F (r.1.1, (r.1.2, r.2)) := by
  rw [gameEnv, inRomS_run, bind_map_left]

/-- A sequence of the game run in the random-oracle model, then a continuation. -/
theorem inRom_bind_run {α β γ : Type} (x : OracleComp LSpec α) (f : α → OracleComp LSpec β)
    (s : RomSim × RomCache) (G : β × (RomSim × RomCache) → ProbComp γ) :
    (inRom plainBase (x >>= f)).run s >>= G =
      (inRom plainBase x).run s >>= fun a ↦ (inRom plainBase (f a.1)).run a.2 >>= G := by
  rw [inRom_bind, StateT.run_bind, bind_assoc]

/-! ## The comparison -/

/-- A returned proposition is at most as likely as an event that it implies on every value. -/
theorem prEvent_pure_le_of_imp (P : Prop) (mx : ProbComp Prop) (h : P → ∀ b ∈ support mx, b) :
    Pr{let b ← (pure P : ProbComp Prop)}[b] ≤ Pr{let b ← mx}[b] := by
  classical
  by_cases hP : P
  · have h1 := prEvent_eq_one_of_forall_mem_support mx (fun b ↦ b) (h hP)
    simp only [id_map'] at h1
    rw [h1]
    exact prEvent_le_one _
  · rw [prEvent_pure_prop]
    simp only [hP, ↓reduceIte]
    simp

/-- **An attempt whose commitment is accepted**, in the two environments: an event of the
history that, if it holds when an `announce` answered by nothing ends the history, holds when the
`announce` is answered by a point, however the history goes on, is at least as likely in the
environment of the hiding choice. -/
theorem attempt_le_hiding (c : ZeroKnowledgeChoice) (hn : 7 ≤ c.n) (pick : Pick c.n)
    (m : Vector K (2 ^ (c.n + 2))) (z₁ : List E) (ev : GHistory c.n → Prop)
    (hev : ∀ (o : E) (x : Vector E c.n × E × List E) (rest : GHistory c.n),
      ev [⟨.announce o, none⟩] → ev (⟨.announce o, some x⟩ :: rest))
    (st : GameState c.n × (RomSim × RomCache)) :
    prEvent ((fun y ↦ ev (Trace.transcript y.1)) <$>
        (attemptMoves pick c.logInvRate m z₁).runTrace (gameEnv plainBase c) st) ≤
      prEvent ((fun y ↦ ev (Trace.transcript y.1)) <$>
        (attemptMoves pick c.logInvRate m z₁).runTrace
          (gameEnv plainBase (hidingChoice c)) st) := by
  rw [attemptMoves, Rpm.Free.prEvent_runTrace_query, Rpm.Free.prEvent_runTrace_query,
    gameEnv_run_bind, gameEnv_run_bind, gameMove_announce_eq, gameMove_announce_hiding c hn,
    inRom_bind_run, inRom_bind_run]
  refine prEvent_bind_mono _ _ _ fun a ↦ ?_
  by_cases hh : Zk.hides a.1.1 = true
  · have hp : hidePoint a.1.1 = a.1.1 := by
      rw [hidePoint]
      simp only [hh, ↓reduceIte]
    rw [hp]
    simp only [hh, ↓reduceIte]
    refine prEvent_bind_mono _ _ _ fun r ↦ le_of_eq ?_
    rw [runTrace_openingMoves_hiding]
  · simp only [hh, Bool.false_eq_true, ↓reduceIte]
    rw [inRom_pure, StateT.run_pure, pure_bind]
    simp only [openingMoves, Rpm.Free.runTrace_pure, map_pure, Trace.transcript_nil]
    refine prEvent_pure_le_of_imp _ _ fun hP b hb ↦ ?_
    rw [announceOpen, inRom_bind_run] at hb
    simp only [inRom_pure, StateT.run_pure, pure_bind, support_bind, support_map, Set.mem_iUnion,
      Set.mem_image, exists_prop] at hb
    obtain ⟨w, -, y, -, rfl⟩ := hb
    exact hev _ _ _ hP

/-- **The strategy's run in the two environments**: an event of the history that, if it holds
when an `announce` answered by nothing ends the history, holds when the `announce` is answered by
a point, however the history goes on, is at least as likely in the environment of the hiding
choice. -/
theorem strategy_le_hiding (c : ZeroKnowledgeChoice) (hn : 7 ≤ c.n) (pick : Pick c.n) :
    ∀ (masks : List (Vector K (2 ^ (c.n + 2)))) (ev : GHistory c.n → Prop),
      (∀ (pre : GHistory c.n) (o : E) (x : Vector E c.n × E × List E) (rest : GHistory c.n),
        ev (pre ++ [⟨.announce o, none⟩]) → ev (pre ++ ⟨.announce o, some x⟩ :: rest)) →
      ∀ st : GameState c.n × (RomSim × RomCache),
        prEvent ((fun y ↦ ev (Trace.transcript y.1)) <$>
            (gameStrategy pick c.logInvRate masks).runTrace (gameEnv plainBase c) st) ≤
          prEvent ((fun y ↦ ev (Trace.transcript y.1)) <$>
            (gameStrategy pick c.logInvRate masks).runTrace
              (gameEnv plainBase (hidingChoice c)) st)
  | [], ev, _, st => by
    rw [gameStrategy, Rpm.Free.runTrace_pure, Rpm.Free.runTrace_pure]
  | m :: rest, ev, hev, st => by
    rw [gameStrategy, Rpm.Free.prEvent_runTrace_query, Rpm.Free.prEvent_runTrace_query,
      gameEnv_hiding_plant]
    refine prEvent_bind_mono _ _ _ fun z ↦ ?_
    by_cases hacc : (z.1.2.all fun x ↦ !inK x) = true
    · simp only [hacc, ↓reduceIte]
      exact attempt_le_hiding c hn pick m z.1.1 (fun τ ↦ ev (⟨.plant, z.1⟩ :: τ))
        (fun o x rest' h ↦ hev [⟨.plant, z.1⟩] o x rest' h) z.2
    · simp only [hacc, Bool.false_eq_true, ↓reduceIte]
      exact strategy_le_hiding c hn pick rest (fun τ ↦ ev (⟨.plant, z.1⟩ :: τ))
        (fun pre o x rest' h ↦ hev (⟨.plant, z.1⟩ :: pre) o x rest' h) z.2

/-! ## The bad histories -/

/-- The script's moves of a history that an `announce` ends are those of the history before. -/
theorem iopPart_concat_announce {n : Nat} (pre : GHistory n) (o : E)
    (r : Option (Vector E n × E × List E)) :
    iopPart (pre ++ [⟨.announce o, r⟩]) = iopPart pre := by
  rw [iopPart, List.filterMap_append]
  exact List.append_nil _

/-- **A history that an `announce` answered by nothing ends is bad only if the history before
is.** -/
theorem leafBad_of_concat_none {n logInvRate : Nat} {data : Vector K (2 ^ n)}
    {pre : GHistory n} {o : E} (h : LeafBad logInvRate data (pre ++ [⟨.announce o, none⟩])) :
    LeafBad logInvRate data pre := by
  have hplant : ∀ z : List E × List E,
      (⟨.plant, z⟩ : (q : GMove n) × q.Answer) ∈ pre ++ [⟨.announce o, none⟩] →
        (⟨.plant, z⟩ : (q : GMove n) × q.Answer) ∈ pre := fun z hz ↦ by
    rcases List.mem_append.mp hz with h | h
    · exact h
    · exact nomatch (Sigma.mk.inj (List.mem_singleton.mp h)).1
  have hsome : ∀ (o' : E) (y : Vector E n × E × List E),
      (⟨.announce o', some y⟩ : (q : GMove n) × q.Answer) ∈ pre ++ [⟨.announce o, none⟩] →
        (⟨.announce o', some y⟩ : (q : GMove n) × q.Answer) ∈ pre := fun o' y hy ↦ by
    rcases List.mem_append.mp hy with h | h
    · exact h
    · obtain ⟨h1, h2⟩ := Sigma.mk.inj (List.mem_singleton.mp h)
      cases h1
      exact nomatch eq_of_heq h2
  rcases h with (⟨z, hz, h⟩ | ⟨o', p, v, z', hmem, h⟩) | ⟨z, hz, hacc, hrest⟩ |
    ⟨o', p, v, z', hmem, leaf, hleaf, hop, hno⟩
  · exact .inl (.inl ⟨z, hplant z hz, h⟩)
  · rcases h with h | ⟨z, hz, h⟩ | h
    · exact .inl (.inr ⟨o', p, v, z', hsome o' _ hmem, .inl h⟩)
    · exact .inl (.inr ⟨o', p, v, z', hsome o' _ hmem, .inr (.inl ⟨z, hplant z hz, h⟩)⟩)
    · rw [iopPart_concat_announce] at h
      exact .inl (.inr ⟨o', p, v, z', hsome o' _ hmem, .inr (.inr h)⟩)
  · exact .inr (.inl ⟨z, hplant z hz, hacc, hrest⟩)
  · rw [iopPart_concat_announce] at hop hno
    exact .inr (.inr ⟨o', p, v, z', hsome o' _ hmem, leaf, hleaf, hop, hno⟩)

/-- **A history that turns bad when an `announce` answered by nothing ends it** turns bad when
the `announce` is answered by a point, however it goes on. -/
theorem everBad_leafBad_none {n logInvRate : Nat} {data : Vector K (2 ^ n)}
    {pre : GHistory n} {o : E} (x : Vector E n × E × List E) (rest : GHistory n)
    (h : Rpm.Free.EverBad (LeafBad logInvRate data) (pre ++ [⟨.announce o, none⟩])) :
    Rpm.Free.EverBad (LeafBad logInvRate data) (pre ++ ⟨.announce o, some x⟩ :: rest) := by
  obtain ⟨τ', hp, hbad⟩ := h
  rcases List.prefix_concat_iff.mp hp with rfl | hp'
  · exact ⟨pre, List.prefix_append _ _, leafBad_of_concat_none hbad⟩
  · exact ⟨τ', hp'.trans (List.prefix_append _ _), hbad⟩

/-- Whether the history of the run of a hiding choice turns bad. -/
theorem turnsLeafBadPlain_hiding (c : ZeroKnowledgeChoice × (RomSim × RomCache)) :
    turnsLeafBadPlain (hidingChoice c.1, c.2) =
      if ZkValid c.1.n c.1.logInvRate then
        masksLaw (c.1.n + 2) >>= fun masks ↦
          (fun y ↦ Rpm.Free.EverBad (LeafBad c.1.logInvRate c.1.data) y.1.transcript) <$>
            (gameStrategy (realPick c.1.n c.1.data) c.1.logInvRate masks).runTrace
              (gameEnv plainBase (hidingChoice c.1)) (GameState.start c.1.n, c.2)
      else pure False := rfl

/-- **The history of the run of the hiding choice turns bad at least as often** as that of the
choice, from each state. -/
theorem turnsLeafBadPlain_le_hiding (c : ZeroKnowledgeChoice × (RomSim × RomCache)) :
    Pr{let b ← turnsLeafBadPlain c}[b] ≤
      Pr{let b ← turnsLeafBadPlain (hidingChoice c.1, c.2)}[b] := by
  rw [turnsLeafBadPlain_hiding, turnsLeafBadPlain]
  by_cases hvalid : ZkValid c.1.n c.1.logInvRate
  · have hn : 7 ≤ c.1.n := by
      have := hvalid.2
      simp only [Zk.minVariables] at this
      omega
    simp only [hvalid, ↓reduceIte]
    refine prEvent_bind_mono _ _ _ fun masks ↦ ?_
    exact strategy_le_hiding c.1 hn _ masks _
      (fun pre o x rest h ↦ everBad_leafBad_none x rest h) _
  · simp only [hvalid, ↓reduceIte]
    exact le_rfl

end LeanPcs.Zk

end
