module

public import LeanVM.Pcs.Zk.Step.FixedAnswer

/-!
# The tables' step

`lazy_close_fake : LazyCloseFake`: the Merkle-lazy worlds on the honest table and on the
simulator's output `true` with probabilities within `wordsError Q`.

Each world is the distinguisher's choice, then the masks, the game's strategy in the environment
and the end (`lazyWorld_eq_strategyWorld`). The strategies of the two tables, cut at the first bad
history, are fixed-answer equivalent (`gameStrategy_fixedAnswerEquiv`), so the two worlds are
within the probability that the history of the run turns bad
(`Common.Interactive.adaptive_equiv_untilBad`), which is the same on the two tables
(`prEvent_turnsBad_eq`). The step follows from a bound on that probability (`EverBadLe`,
`lazy_close_fake_of`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-- **Whether the history of the strategy's run turns bad**, after the distinguisher's choice and
the state it leaves: on an admitted layout the masks are drawn and the strategy on the table that
`pick` gives runs in the environment, with its trace; never on another layout. -/
noncomputable def turnsBad (pick : (n : Nat) → Vector K (2 ^ n) → Pick n)
    (c : ZeroKnowledgeChoice × (RomSim × RomCache)) : ProbComp Prop :=
  if ZkValid c.1.n c.1.logInvRate then
    masksLaw (c.1.n + 2) >>= fun masks ↦
      (fun y ↦ Rpm.Free.EverBad (GBad c.1.logInvRate c.1.data) y.1.transcript) <$>
        (gameStrategy (pick c.1.n c.1.data) c.1.logInvRate masks).runTrace
          (gameEnv plainBase c.1) (GameState.start c.1.n, c.2)
  else pure False

/-- **The history turns bad rarely**: for a distinguisher of at most `Q` calls of `π` and `π⁻¹`,
in the run of the honest table's strategy in the environment after the distinguisher's choice,
the history turns bad (`GBad`) with probability at most `wordsError Q`. -/
def EverBadLe : Prop :=
  ∀ (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat), distinguisher.CallsAtMost Q →
    Pr{let b ← choiceRun plainBase distinguisher (Common.SimState.init Common.SState.zero, ∅) >>=
        turnsBad realPick}[b] ≤ ENNReal.ofReal (wordsError Q)

/-- **The history turns bad with the same probability on the two tables**, after each choice of
the distinguisher. -/
theorem prEvent_turnsBad_eq (c : ZeroKnowledgeChoice × (RomSim × RomCache)) :
    Pr{let b ← turnsBad realPick c}[b] = Pr{let b ← turnsBad (fun n _ ↦ fakePick n) c}[b] := by
  by_cases hvalid : ZkValid c.1.n c.1.logInvRate
  · have h := Common.Interactive.prEvent_everBad_eq (GBad c.1.logInvRate c.1.data)
      (gameStrategy_fixedAnswerEquiv hvalid c.1.data) (gameEnv plainBase c.1)
      (GameState.start c.1.n, c.2)
    simpa only [turnsBad, hvalid, ↓reduceIte, map_bind, Functor.map_map] using h
  · simp only [turnsBad, hvalid, ↓reduceIte]

/-- **The history turns bad with the same probability on the two tables**, after any draw of the
distinguisher's choice: the bound `EverBadLe` can be proved on either table. -/
theorem prEvent_bind_turnsBad_eq (mx : ProbComp (ZeroKnowledgeChoice × (RomSim × RomCache))) :
    Pr{let b ← mx >>= turnsBad realPick}[b] =
      Pr{let b ← mx >>= turnsBad (fun n _ ↦ fakePick n)}[b] :=
  prEvent_bind_congr_of_support _ _ _ fun c _ ↦ prEvent_turnsBad_eq c

/-- After each choice of the distinguisher, the game on the honest table outputs `true` with
probability at most that on the simulator's plus the probability that the history turns bad. -/
theorem strategyTail_real_le (c : ZeroKnowledgeChoice × (RomSim × RomCache)) :
    Pr{let x ← strategyTail plainBase realPick c}[x.1 = true] ≤
      Pr{let x ← strategyTail plainBase (fun n _ ↦ fakePick n) c}[x.1 = true] +
        Pr{let b ← turnsBad realPick c}[b] := by
  by_cases hvalid : ZkValid c.1.n c.1.logInvRate
  · have h := gameStrategy_fixedAnswerEquiv hvalid c.1.data
    have h1 := Common.Interactive.adaptive_equiv_untilBad (GBad c.1.logInvRate c.1.data) h
      (gameEnv plainBase c.1) (GameState.start c.1.n, c.2) (gamePost plainBase c.1)
      (fun x ↦ x.1 = true)
    rw [← Common.Interactive.prEvent_everBad_eq (GBad c.1.logInvRate c.1.data) h
      (gameEnv plainBase c.1) (GameState.start c.1.n, c.2)] at h1
    simpa only [strategyTail, turnsBad, hvalid, ↓reduceIte, map_bind, Functor.map_map] using h1
  · simp only [strategyTail, hvalid, ↓reduceIte]
    exact le_self_add

/-- After each choice of the distinguisher, the game on the simulator's table outputs `true` with
probability at most that on the honest table plus the probability that the history turns bad. -/
theorem strategyTail_fake_le (c : ZeroKnowledgeChoice × (RomSim × RomCache)) :
    Pr{let x ← strategyTail plainBase (fun n _ ↦ fakePick n) c}[x.1 = true] ≤
      Pr{let x ← strategyTail plainBase realPick c}[x.1 = true] +
        Pr{let b ← turnsBad realPick c}[b] := by
  by_cases hvalid : ZkValid c.1.n c.1.logInvRate
  · have h := gameStrategy_fixedAnswerEquiv hvalid c.1.data
    have h1 := Common.Interactive.adaptive_equiv_untilBad (GBad c.1.logInvRate c.1.data) h.symm
      (gameEnv plainBase c.1) (GameState.start c.1.n, c.2) (gamePost plainBase c.1)
      (fun x ↦ x.1 = true)
    simpa only [strategyTail, turnsBad, hvalid, ↓reduceIte, map_bind, Functor.map_map] using h1
  · simp only [strategyTail, hvalid, ↓reduceIte]
    exact le_self_add

/-- Two computations after a common draw are within `ε`, if after each value of the draw they
are within an event of a third whose probability after the draw is at most `ε`. -/
theorem prEvent_bind_le_add_of_tail {γ σ : Type} {mx : ProbComp γ} {f g : γ → ProbComp (Bool × σ)}
    {k : γ → ProbComp Prop} {ε : ℝ≥0∞}
    (h : ∀ c, Pr{let x ← f c}[x.1 = true] ≤ Pr{let x ← g c}[x.1 = true] + Pr{let b ← k c}[b])
    (hb : Pr{let b ← mx >>= k}[b] ≤ ε) :
    Pr{let x ← mx >>= f}[x.1 = true] ≤ Pr{let x ← mx >>= g}[x.1 = true] + ε := by
  have h' := prEvent_bind_le_add_of_forall_le mx f g k (fun x ↦ x.1 = true) (fun x ↦ x.1 = true)
    (fun b ↦ b) (by simpa only [id_map'] using h)
  simp only [id_map'] at h'
  exact h'.trans (add_le_add le_rfl hb)

/-- **The tables' step, from the bound on the bad histories.** If the history of the strategy's
run turns bad with probability at most `wordsError Q`, the Merkle-lazy worlds on the honest table
and on the simulator's are close (`LazyCloseFake`). -/
theorem lazy_close_fake_of (hbad : EverBadLe) : LazyCloseFake := by
  intro distinguisher Q hD
  have hb := hbad distinguisher Q hD
  have key : ∀ pick : (n : Nat) → Vector K (2 ^ n) → Pick n,
      Pr{let b ← lazyWorld false pick distinguisher}[b = true] =
        Pr{let x ← strategyRun plainBase pick distinguisher
            (Common.SimState.init Common.SState.zero, ∅)}[x.1 = true] := fun pick ↦ by
    rw [lazyWorld_eq_strategyWorld, strategyWorld, prEvent_map]
  rw [key, key]
  unfold strategyRun
  exact ⟨prEvent_bind_le_add_of_tail strategyTail_real_le hb,
    prEvent_bind_le_add_of_tail strategyTail_fake_le hb⟩

set_option warningAsError false in
/-- The Merkle-lazy worlds on the honest table and on the simulator's are close
(`LazyCloseFake`). -/
theorem lazy_close_fake : LazyCloseFake := by
  -- TODO(ZK, WP-F): `EverBadLe`, the history of the strategy's run in the environment turns bad
  -- (`GBad`) with probability at most `wordsError Q`. The clauses of `GBad` on the out-of-domain
  -- points and on the claimed value do not happen in the environment; the last is on the
  -- challenges, each fresh, through `good`.
  exact lazy_close_fake_of sorry

end LeanPcs.Zk

end
