module

public import LeanVM.Pcs.Zk.Steps.MerkleBadEngine
public import LeanVM.Pcs.Zk.Steps.MerkleBadImp

/-!
# The bad events of the Merkle-lazy world are unlikely

`merkleLazy_bad_le`: in the Merkle-lazy world with its log, `H` is queried at the bytes of
a planted leaf that is not yet opened (`M1`), or two planted leaves have the same bytes (`M2`),
with probability at most `lazyError Q`.

Each planted leaf is a row of a matrix the honest prover commits, and each query of `H` is a guess
of such a row. A row that the history of the prover's moves has not opened is unpredictable given
that history (`row_unpredictable`): `2^-832` a guess and a leaf, for at most `Q + 2^34` queries
and `2^31` leaves, and as much for two equal leaves.

The theorem is assembled from the statements of `MerkleBadGame.lean`, `MerkleBadEngine.lean`
and `MerkleBadImp.lean`: the prover's coins are drawn late (`logged_late`), the log has at most
`Q + 2^34` queries of `H` (`loggedLate_hashed_le`), the world is the run of the prover's strategy
in an environment (`loggedLate_engine`), a bad log meets a hit at a step or at the end of that
run (`bad_imp_hit`), and the hits are unlikely (`stepHit_le`, `endHit_le`, `hit_bound_le`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open Rpm.Free (Trace)
open scoped ENNReal

/-- The bound on the hits of a run with at most `N` queries of `H`. -/
noncomputable def hitBound (N : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal (2 ^ 31 * (2 * (N : ℝ) + 2 ^ 31) / 2 ^ 832) +
    ENNReal.ofReal ((N : ℝ) * 2 ^ 31 / 2 ^ 832)

/-- **An opening in the engine's form has a bad log of at most `N` queries of `H` with
probability at most `hitBound N`.** -/
theorem engineTriple_bad_le (o : Opening) (first : Level) (rest : List Level) (N : Nat)
    (hlevels : ladder o.shape.n o.shape.logInvRate = some (first :: rest)) (s : QState) :
    Pr{let t ← engineTriple o first rest s}[LogBad (engineOut o first rest s t) ∧
        (hashedOf (engineOut o first rest s t).1).length ≤ N] ≤ hitBound N := by
  have hmono := prEvent_mono_of_support (engineTriple o first rest s)
    (fun t ↦ LogBad (engineOut o first rest s t) ∧
      (hashedOf (engineOut o first rest s t).1).length ≤ N)
    (fun t ↦ Trace.Any (StepHit o first rest N t.1) (o.start first rest s) t.2.1.1 ∨
      EndHit o first rest N s t.1 t.2.1 t.2.2)
    fun t ht h ↦ bad_imp_hit o first rest N hlevels s t ht h.1 h.2
  have hor := prEvent_or_le (engineTriple o first rest s)
    (fun t ↦ Trace.Any (StepHit o first rest N t.1) (o.start first rest s) t.2.1.1)
    (fun t ↦ EndHit o first rest N s t.1 t.2.1 t.2.2)
  have hstep : Pr{let t ← engineTriple o first rest s}[
      Trace.Any (StepHit o first rest N t.1) (o.start first rest s) t.2.1.1] ≤
      Pr{let cy ← enginePair o first rest s}[
        Trace.Any (StepHit o first rest N cy.1) (o.start first rest s) cy.2.1] := by
    refine prEvent_bind_le_prEvent_of_forall_eq_zero (enginePair o first rest s) _
      (fun cy ↦ Trace.Any (StepHit o first rest N cy.1) (o.start first rest s) cy.2.1) _
      fun cy hcy ↦ ?_
    rw [bind_pure_comp, prEvent_map]
    exact prEvent_eq_zero_of_forall_not _ _ fun _ ↦ hcy
  exact hmono.trans (hor.trans (add_le_add (hstep.trans (stepHit_le o first rest N hlevels s))
    (endHit_le o first rest N hlevels s)))

/-- **The engine's form has a bad log of at most `N` queries of `H` with probability at most
`hitBound N`.** -/
theorem engineWorld_bad_le (distinguisher : ZeroKnowledgeDistinguisher) (N : Nat) :
    Pr{let out ← engineWorld distinguisher}[LogBad out ∧ (hashedOf out.1).length ≤ N] ≤
      hitBound N := by
  have hnone : ∀ log : List LazyEvent,
      Pr{let out ← (pure (log, []) : ProbComp (List LazyEvent × List (List Bytes)))}[
        LogBad out ∧ (hashedOf out.1).length ≤ N] ≤ hitBound N := fun log ↦ by
    refine le_trans (le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun out hout h ↦ ?_))
      zero_le
    rw [support_pure, Set.mem_singleton_iff] at hout
    subst hout
    rcases h.1 with ⟨_, _, _, _, _, hmem⟩ | hdup
    · exact absurd hmem (by simp)
    · exact hdup (by simp)
  unfold engineWorld
  refine prEvent_bind_le_of_forall_le _ _ _ fun pre ↦ ?_
  split
  · exact hnone _
  · rename_i o _
    split
    · rename_i first rest hlevels
      rw [prEvent_map]
      exact engineTriple_bad_le o first rest N hlevels pre.2
    · exact hnone _

/-- **The bad events of the Merkle-lazy world are unlikely**, for a distinguisher of at most `Q`
calls of `π` and `π⁻¹`. -/
theorem merkleLazy_bad_le (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat)
    (hD : distinguisher.CallsAtMost Q) :
    Pr{let r ← lazyWorldLogged distinguisher}[M1 r.2 ∨ M2 r.2] ≤
      ENNReal.ofReal (lazyError Q) := by
  rw [logged_late]
  calc Pr{let r ← loggedLate distinguisher}[M1 r.2 ∨ M2 r.2]
      ≤ Pr{let r ← loggedLate distinguisher}[LogBad (quietOf r.2, plantedOf r.2) ∧
          (hashedOf (quietOf r.2, plantedOf r.2).1).length ≤ Q + 2 ^ 34] :=
        prEvent_mono_of_support _ _ _ fun r hr h ↦ ⟨logBad_of_M r.2 h, by
          rw [hashedOf_quietOf]
          exact loggedLate_hashed_le distinguisher Q hD r hr⟩
    _ = Pr{let out ← (fun r : Bool × List LazyEvent ↦ (quietOf r.2, plantedOf r.2)) <$>
          loggedLate distinguisher}[LogBad out ∧ (hashedOf out.1).length ≤ Q + 2 ^ 34] :=
        (prEvent_map (loggedLate distinguisher)
          (fun r : Bool × List LazyEvent ↦ (quietOf r.2, plantedOf r.2))
          (fun out ↦ LogBad out ∧ (hashedOf out.1).length ≤ Q + 2 ^ 34)).symm
    _ = Pr{let out ← engineWorld distinguisher}[LogBad out ∧
          (hashedOf out.1).length ≤ Q + 2 ^ 34] :=
        (loggedLate_engine distinguisher).prEvent_eq _
    _ ≤ hitBound (Q + 2 ^ 34) := engineWorld_bad_le distinguisher _
    _ ≤ ENNReal.ofReal (lazyError Q) := hit_bound_le Q

end LeanPcs.Zk

end
