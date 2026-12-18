module

public import LeanVM.Pcs.Zk.Stop.Tables
import Mathlib.Algebra.CharP.Two

/-!
# The stopped strategies of the two tables are fixed-answer equivalent

`gameStrategyStop_fixedAnswerEquiv`: Lemma E (`gameStrategy_fixedAnswerEquiv`) for the strategies
whose opening stops at the first fold challenge of level `0` in `K`, cut at the first bad history
of the stopped game (`GBadStop`). The proof is that of `Step/FixedAnswer.lean`, with
`tableMovesStop_add_invisible` in place of `tableMoves_add_invisible`: along a history that is
not bad, good challenges complete the script's moves up to the first fold challenge in `K`, and
the masks that cancel the difference of the data at those challenges carry the honest prover's
stopped moves to the simulator's.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-- A bad history stays bad with an answer to `plant` before it. -/
theorem gBadStop_cons_plant {n logInvRate : Nat} {data : Vector K (2 ^ n)} {history : GHistory n}
    (z : List E × List E) (h : GBadStop logInvRate data history) :
    GBadStop logInvRate data (⟨.plant, z⟩ :: history) := by
  rcases h with ⟨z₀, hz₀, h⟩ | ⟨o, p, v, z', hmem, h⟩
  · exact .inl ⟨z₀, List.mem_cons_of_mem _ hz₀, h⟩
  · refine .inr ⟨o, p, v, z', List.mem_cons_of_mem _ hmem, ?_⟩
    rcases h with h | ⟨z₀, hz₀, hacc, hne⟩ | h
    · exact .inl h
    · exact .inr (.inl ⟨z₀, List.mem_cons_of_mem _ hz₀, hacc, hne⟩)
    · exact .inr (.inr (by rwa [iopPart_cons_plant]))

/-! ## The correspondence of the secrets, with the stopped opening -/

/-- **One attempt, followed alike on the two tables.** After an accepted answer to `plant` whose
out-of-domain point `z` has `n + 2` coordinates, none in `K`, along a rest of the history whose
answer to `announce`, if any, claims the data's value, gives the point `z` again and has good
challenges completing the script's moves, a bijection of the masks carries the honest prover's
moves to the simulator's. -/
theorem attemptMovesStop_same {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) (z : List E) (hlen : z.length = n + 2)
    (hall : (z.all fun x ↦ !inK x) = true) (σ : GHistory n)
    (hσ : ∀ (o : E) (p : Vector E n) (v : E) (z' : List E),
      (⟨.announce o, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ∈ σ →
        v = evalWords data p.toList ∧ z' = z ∧
          ∃ coins, good n logInvRate p z' coins ∧ WithinStop coins (iopPart σ)) :
    ∃ g : Vector K (2 ^ (n + 2)) → Vector K (2 ^ (n + 2)), Function.Bijective g ∧
      ∀ masks, Same (attemptMovesStop (realPick n data) logInvRate masks z)
        (attemptMovesStop (fakePick n) logInvRate (g masks) z) σ := by
  obtain ⟨κ, hκ⟩ := algFacts'.existsOodMask n logInvRate hvalid z hlen hall data
  have hshift : ∀ masks, evalWords ((fakePick n).committed (addWords masks κ)) z =
      evalWords ((realPick n data).committed masks) z := fun masks ↦ by
    have e : Zk.table data masks =
        addWords (Zk.table (Vector.replicate _ 0) (addWords masks κ)) (Zk.table data κ) := by
      rw [← table_add, zero_addWords, addWords_cancel_right]
    show evalWords (Zk.table (Vector.replicate _ 0) (addWords masks κ)) z =
      evalWords (Zk.table data masks) z
    rw [e, evalWords_add, hκ, add_zero]
  have hbij : Function.Bijective fun masks : Vector K (2 ^ (n + 2)) ↦ addWords masks κ :=
    Function.Involutive.bijective fun masks ↦ addWords_cancel_right masks κ
  rcases σ with _ | ⟨⟨q, r⟩, σ'⟩
  · refine ⟨_, hbij, fun masks ↦ ?_⟩
    unfold attemptMovesStop
    rw [hshift masks]
    exact same_query_nil
  · cases q with
    | plant =>
      exact ⟨id, Function.bijective_id, fun masks ↦
        same_query_cons_of_ne (fun h ↦ nomatch h) (fun h ↦ nomatch h)⟩
    | iop m =>
      exact ⟨id, Function.bijective_id, fun masks ↦
        same_query_cons_of_ne (fun h ↦ nomatch h) (fun h ↦ nomatch h)⟩
    | announce o =>
      rcases r with _ | ⟨p, v, z'⟩
      · refine ⟨_, hbij, fun masks ↦ ?_⟩
        unfold attemptMovesStop
        rw [hshift masks]
        by_cases ho : o = evalWords ((realPick n data).committed masks) z
        · subst ho
          exact same_query_cons_self (same_refl (.pure ()) _)
        · exact same_query_cons_of_ne (fun h ↦ ho (GMove.announce.inj h))
            (fun h ↦ ho (GMove.announce.inj h))
      · obtain ⟨rfl, rfl, coins, hgood, hwithin⟩ := hσ o p v z' List.mem_cons_self
        have hp : Zk.hides p = true := hgood.1
        obtain ⟨first, rest, hladder, hfold, -⟩ := ladder_zkValid hvalid
        have hl : zkLevels n logInvRate = first :: rest := by
          simp only [zkLevels, hladder, Option.getD_some]
        have hzero : evalWords (addWords data (fakeData p (evalWords data p.toList))) p.toList =
            0 := by
          rw [evalWords_add, evalWords_fakeData algFacts' p hp, CharTwo.add_self_eq_zero]
        obtain ⟨ρ, hinv⟩ := algFacts'.cancel n logInvRate hvalid p z' coins hgood _ hzero
        refine ⟨shiftMasks z' p (evalWords data p.toList) ρ,
          (shiftMasks_involutive z' p (evalWords data p.toList) ρ).bijective, fun masks ↦ ?_⟩
        have hcommit := fake_committed_eval data z' p (evalWords data p.toList) ρ masks
          (evalWords_fakeMask algFacts' hvalid z' hlen hall p _) hinv.ood
        unfold attemptMovesStop
        rw [hcommit]
        by_cases ho : o = evalWords ((realPick n data).committed masks) z'
        · subst ho
          refine same_query_cons_self ?_
          show Same
            (iopMoves (tableMovesStop (zkLevels n logInvRate) (n + 2) logInvRate (Zk.point p).toList z'
              ((realPick n data).opened masks z' p (evalWords data p.toList))))
            (iopMoves (tableMovesStop (zkLevels n logInvRate) (n + 2) logInvRate (Zk.point p).toList z'
              ((fakePick n).opened (shiftMasks z' p (evalWords data p.toList) ρ masks) z' p
                (evalWords data p.toList)))) σ'
          rw [fake_opened_eq data z' p _ ρ masks, hl]
          refine same_iopMoves fun history hh ↦ ?_
          have hw : WithinStop coins history := by
            rw [iopPart_cons_announce, hh, iopPart_liftHistory] at hwithin
            exact hwithin
          exact tableMovesStop_add_invisible first rest hfold _ z' coins _ _ hinv history hw
        · exact same_query_cons_of_ne (fun h ↦ ho (GMove.announce.inj h))
            (fun h ↦ ho (GMove.announce.inj h))

/-- **The strategies of the two tables are followed alike** along a history that is not bad, the
masks of the simulator's being those of the honest prover's with one table replaced by its image
under a bijection. -/
theorem gameStrategyStop_same {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) :
    ∀ τ : GHistory n, ¬GBadStop logInvRate data τ →
      ∃ (i : Nat) (g : Vector K (2 ^ (n + 2)) → Vector K (2 ^ (n + 2))), Function.Bijective g ∧
        ∀ l, Same (gameStrategyStop (realPick n data) logInvRate l)
          (gameStrategyStop (fakePick n) logInvRate (l.modify i g)) τ
  | [], _ => ⟨0, id, Function.bijective_id, fun l ↦ by
      cases l with
      | nil =>
        simp only [List.modify_nil, gameStrategyStop]
        exact same_refl _ _
      | cons m rest =>
        simp only [List.modify_zero_cons, gameStrategyStop]
        exact same_query_nil⟩
  | ⟨q, r⟩ :: τ, hbad => by
    cases q with
    | announce o =>
      refine ⟨0, id, Function.bijective_id, fun l ↦ ?_⟩
      cases l with
      | nil =>
        simp only [List.modify_nil, gameStrategyStop]
        exact same_refl _ _
      | cons m rest =>
        simp only [List.modify_zero_cons, gameStrategyStop]
        exact same_query_cons_of_ne (fun h ↦ nomatch h) (fun h ↦ nomatch h)
    | iop move =>
      refine ⟨0, id, Function.bijective_id, fun l ↦ ?_⟩
      cases l with
      | nil =>
        simp only [List.modify_nil, gameStrategyStop]
        exact same_refl _ _
      | cons m rest =>
        simp only [List.modify_zero_cons, gameStrategyStop]
        exact same_query_cons_of_ne (fun h ↦ nomatch h) (fun h ↦ nomatch h)
    | plant =>
      by_cases hacc : (r.2.all fun x ↦ !inK x) = true
      · have hz : r.1 = r.2 ∧ r.1.length = n + 2 := by
          by_contra hne
          exact hbad (.inl ⟨r, List.mem_cons_self, by tauto⟩)
        have hall : (r.1.all fun x ↦ !inK x) = true := by rw [hz.1]; exact hacc
        obtain ⟨g, hg, hsame⟩ := attemptMovesStop_same hvalid data r.1 hz.2 hall τ
          fun o p v z' hmem ↦ by
            refine ⟨?_, ?_, ?_⟩
            · by_contra hv
              exact hbad (.inr ⟨o, p, v, z', List.mem_cons_of_mem _ hmem, .inl hv⟩)
            · by_contra hz'
              exact hbad (.inr ⟨o, p, v, z', List.mem_cons_of_mem _ hmem,
                .inr (.inl ⟨r, List.mem_cons_self, hacc, fun h ↦ hz' h.symm⟩)⟩)
            · by_contra hc
              exact hbad (.inr ⟨o, p, v, z', List.mem_cons_of_mem _ hmem, .inr (.inr hc)⟩)
        refine ⟨0, g, hg, fun l ↦ ?_⟩
        cases l with
        | nil =>
          simp only [List.modify_nil, gameStrategyStop]
          exact same_refl _ _
        | cons m rest =>
          simp only [List.modify_zero_cons, gameStrategyStop]
          refine same_query_cons_self ?_
          simp only [hacc, ↓reduceIte]
          exact hsame m
      · obtain ⟨i, g, hg, hsame⟩ := gameStrategyStop_same hvalid data τ
          fun h ↦ hbad (gBadStop_cons_plant r h)
        refine ⟨i + 1, g, hg, fun l ↦ ?_⟩
        cases l with
        | nil =>
          simp only [List.modify_nil, gameStrategyStop]
          exact same_refl _ _
        | cons m rest =>
          simp only [List.modify_succ_cons, gameStrategyStop]
          refine same_query_cons_self ?_
          simp only [hacc]
          exact hsame rest

/-! ## Fixed-answer equivalence, with the stopped opening -/

/-- **Lemma E, for any bad histories that hold those of `GBadStop`.** On an admitted layout, the
strategies of the honest table and of the simulator's, each cut at the first bad history, follow
every transcript to every result with the same probability, the masks drawn by `masksLaw`. -/
theorem gameStrategyStop_fixedAnswerEquiv_of_bad {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) (bad : GHistory n → Prop)
    (hbad : ∀ τ, GBadStop logInvRate data τ → bad τ) :
    Common.Interactive.FixedAnswerEquiv (masksLaw (n + 2))
      (fun masks ↦ (gameStrategyStop (realPick n data) logInvRate masks).trim bad)
      (masksLaw (n + 2))
      (fun masks ↦ (gameStrategyStop (fakePick n) logInvRate masks).trim bad) := by
  refine Common.Interactive.fixedAnswerEquiv_trim bad (fun τ a hτ ↦ ?_) (fun τ q hτ ↦ ?_)
  · obtain ⟨i, g, hg, hsame⟩ := gameStrategyStop_same hvalid data τ
      fun h ↦ hτ ⟨τ, List.prefix_refl τ, hbad τ h⟩
    exact (prEvent_congr _ _ _ fun masks ↦ (hsame masks).1 a).trans
      ((prEvent_map (masksLaw (n + 2)) (fun masks ↦ masks.modify i g)
        (fun masks ↦ (gameStrategyStop (fakePick n) logInvRate masks).Follows τ a)).symm.trans
        ((masksLaw_modify_evalDistEq i hg).prEvent_eq _))
  · obtain ⟨i, g, hg, hsame⟩ := gameStrategyStop_same hvalid data τ
      fun h ↦ hτ ⟨τ, List.prefix_refl τ, hbad τ h⟩
    exact (prEvent_congr _ _ _ fun masks ↦ (hsame masks).2 q).trans
      ((prEvent_map (masksLaw (n + 2)) (fun masks ↦ masks.modify i g)
        (fun masks ↦ (gameStrategyStop (fakePick n) logInvRate masks).Reaches τ q)).symm.trans
        ((masksLaw_modify_evalDistEq i hg).prEvent_eq _))

/-- **Lemma E.** On an admitted layout, the strategies of the honest table and of the
simulator's, each cut at the first bad history (`GBadStop`), are fixed-answer equivalent, the masks
drawn by `masksLaw`. -/
theorem gameStrategyStop_fixedAnswerEquiv {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) :
    Common.Interactive.FixedAnswerEquiv (masksLaw (n + 2))
      (fun masks ↦ (gameStrategyStop (realPick n data) logInvRate masks).trim (GBadStop logInvRate data))
      (masksLaw (n + 2))
      (fun masks ↦ (gameStrategyStop (fakePick n) logInvRate masks).trim (GBadStop logInvRate data)) :=
  gameStrategyStop_fixedAnswerEquiv_of_bad hvalid data _ fun _ h ↦ h

end LeanPcs.Zk

end
