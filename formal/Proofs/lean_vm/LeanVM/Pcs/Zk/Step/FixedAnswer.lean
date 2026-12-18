module

public import LeanVM.Pcs.Zk.Step.Strategy
public import LeanVM.Pcs.Zk.ExistsData
import Mathlib.Algebra.CharP.Two

/-!
# The strategies of the two tables, cut at the first bad history, are fixed-answer equivalent

The Merkle-lazy game's strategies on the honest table and on the simulator's
(`gameStrategy (realPick n data)`, `gameStrategy (fakePick n)`), each cut at the first bad history
(`GBad`), follow every transcript to every result with the same probability, the masks drawn by
`masksLaw` (`gameStrategy_fixedAnswerEquiv`, the hypothesis of
`Common.Interactive.adaptive_equiv_untilBad`).

* **The bad histories** (`GBad`). A history is bad if an answer to `plant` gives two different
  out-of-domain points, or a point that has not `n + 2` coordinates; or if an answer to `announce`
  claims a value that is not the data's at the point, gives an out-of-domain point that differs
  from that of an accepted `plant`, or is such that no good challenges (`good`) complete the
  script's moves of the history (`Within`). The first four cannot happen in the environment; the
  last is a condition on the challenges.
* **The correspondence of the secrets** (`gameStrategy_same`). Along a history that is not bad the
  honest strategy on the masks `l` and the simulator's on `l.modify i g` are followed alike, `i`
  the attempt that is announced and `g` a bijection of the masks: the shift by masks that cancel
  the data at the out-of-domain point before the distinguisher's point is known, and
  `shiftMasks` after, with the masks that complete the difference of the data into an invisible
  table at a good completion of the history.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Computations followed alike -/

section Same

variable {Q : Type} {A : Q → Type} {α : Type}

/-- A computation is followed as itself. -/
theorem same_refl (c : Rpm.Free Q A α) (h : Rpm.Free.Transcript Q A) : Same c c h :=
  ⟨fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩

/-- Two computations that ask one move are followed alike along the empty history. -/
theorem same_query_nil {q : Q} {k₁ k₂ : A q → Rpm.Free Q A α} :
    Same (.query q k₁) (.query q k₂) [] :=
  ⟨fun _ ↦ iff_of_false Rpm.Free.not_follows_query_nil Rpm.Free.not_follows_query_nil,
    fun q' ↦ by simp only [Rpm.Free.reaches_query_nil_iff]⟩

/-- Two computations that ask one move are followed alike along a history that starts with it,
if their continuations are along the rest. -/
theorem same_query_cons_self {q : Q} {k₁ k₂ : A q → Rpm.Free Q A α} {r : A q}
    {t : Rpm.Free.Transcript Q A} (h : Same (k₁ r) (k₂ r) t) :
    Same (.query q k₁) (.query q k₂) (⟨q, r⟩ :: t) :=
  ⟨fun a ↦ by
      rw [Rpm.Free.follows_query_cons_self_iff, Rpm.Free.follows_query_cons_self_iff]
      exact h.1 a,
    fun q' ↦ by
      rw [Rpm.Free.reaches_query_cons_self_iff, Rpm.Free.reaches_query_cons_self_iff]
      exact h.2 q'⟩

/-- Two computations that ask moves other than the first of a history are followed alike along
it: neither follows it. -/
theorem same_query_cons_of_ne {q₁ q₂ q' : Q} {k₁ : A q₁ → Rpm.Free Q A α}
    {k₂ : A q₂ → Rpm.Free Q A α} {r : A q'} {t : Rpm.Free.Transcript Q A} (h₁ : q' ≠ q₁)
    (h₂ : q' ≠ q₂) : Same (.query q₁ k₁) (.query q₂ k₂) (⟨q', r⟩ :: t) :=
  ⟨fun _ ↦ iff_of_false (Rpm.Free.not_follows_query_cons_of_ne h₁)
      (Rpm.Free.not_follows_query_cons_of_ne h₂),
    fun _ ↦ iff_of_false (Rpm.Free.not_reaches_query_cons_of_ne h₁)
      (Rpm.Free.not_reaches_query_cons_of_ne h₂)⟩

end Same

/-! ## The script's moves in a history of the game -/

/-- **The script's moves of a history of the game**, in order. -/
def iopPart {n : Nat} (history : GHistory n) : History :=
  history.filterMap fun
    | ⟨.iop move, answer⟩ => some ⟨move, answer⟩
    | _ => none

/-- A history of the script's moves as a history of the game. -/
def liftHistory {n : Nat} (history : History) : GHistory n :=
  history.map fun x ↦ ⟨.iop x.1, x.2⟩

theorem iopPart_cons_plant {n : Nat} (z : List E × List E) (history : GHistory n) :
    iopPart (⟨.plant, z⟩ :: history) = iopPart history := rfl

theorem iopPart_cons_announce {n : Nat} (o : E) (answer : Option (Vector E n × E × List E))
    (history : GHistory n) : iopPart (⟨.announce o, answer⟩ :: history) = iopPart history := rfl

theorem iopPart_liftHistory {n : Nat} (history : History) :
    iopPart (liftHistory (n := n) history) = history := by
  induction history with
  | nil => rfl
  | cons x t ih => exact congrArg (x :: ·) ih

/-- **The game's form of a script follows a history of the game** exactly when the history is one
of the script's moves that the script follows. -/
theorem follows_iopMoves_iff {n : Nat} {α : Type} (c : Rpm.Free (Move Word) Move.Answer α)
    (σ : GHistory n) (a : α) :
    (iopMoves c).Follows σ a ↔ ∃ h : History, σ = liftHistory h ∧ c.Follows h a := by
  induction c generalizing σ with
  | pure a' =>
    rw [iopMoves, Rpm.Free.follows_pure_iff]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨[], rfl, Rpm.Free.follows_pure_iff.mpr ⟨rfl, rfl⟩⟩
    · rintro ⟨h, rfl, hf⟩
      obtain ⟨rfl, rfl⟩ := Rpm.Free.follows_pure_iff.mp hf
      exact ⟨rfl, rfl⟩
  | query q k ih =>
    rw [iopMoves]
    cases σ with
    | nil =>
      refine iff_of_false Rpm.Free.not_follows_query_nil ?_
      rintro ⟨h, hσ, hf⟩
      cases h with
      | nil => exact Rpm.Free.not_follows_query_nil hf
      | cons x t => exact List.cons_ne_nil _ _ hσ.symm
    | cons y σ' =>
      constructor
      · intro hf
        obtain ⟨r, rfl, hr⟩ := Rpm.Free.after_query_cons_iff.mp hf
        obtain ⟨h, rfl, hh⟩ := (ih r σ').mp hr
        exact ⟨⟨q, r⟩ :: h, rfl, Rpm.Free.follows_query_cons_self_iff.mpr hh⟩
      · rintro ⟨h, hσ, hf⟩
        cases h with
        | nil => exact absurd hf Rpm.Free.not_follows_query_nil
        | cons x t =>
          obtain ⟨r, rfl, hr⟩ := Rpm.Free.after_query_cons_iff.mp hf
          obtain ⟨rfl, rfl⟩ := List.cons.inj hσ
          exact Rpm.Free.follows_query_cons_self_iff.mpr ((ih r _).mpr ⟨t, rfl, hr⟩)

/-- **The game's form of a script reaches a move after a history of the game** exactly when the
history is one of the script's moves after which the script reaches that move. -/
theorem reaches_iopMoves_iff {n : Nat} {α : Type} (c : Rpm.Free (Move Word) Move.Answer α)
    (σ : GHistory n) (q : GMove n) :
    (iopMoves c).Reaches σ q ↔
      ∃ (h : History) (m : Move Word), σ = liftHistory h ∧ q = .iop m ∧ c.Reaches h m := by
  induction c generalizing σ with
  | pure a' =>
    rw [iopMoves]
    exact iff_of_false Rpm.Free.not_reaches_pure fun ⟨_, _, _, _, hr⟩ ↦
      Rpm.Free.not_reaches_pure hr
  | query q₀ k ih =>
    rw [iopMoves]
    cases σ with
    | nil =>
      constructor
      · intro hq
        exact ⟨[], q₀, rfl, Rpm.Free.reaches_query_nil_iff.mp hq,
          Rpm.Free.reaches_query_nil_iff.mpr rfl⟩
      · rintro ⟨h, m, hσ, rfl, hr⟩
        cases h with
        | nil =>
          rw [Rpm.Free.reaches_query_nil_iff.mp hr]
          exact Rpm.Free.reaches_query_nil_iff.mpr rfl
        | cons x t => exact absurd hσ.symm (List.cons_ne_nil _ _)
    | cons y σ' =>
      constructor
      · rintro ⟨k', hk'⟩
        obtain ⟨r, rfl, hr⟩ := Rpm.Free.after_query_cons_iff.mp hk'
        obtain ⟨h, m, rfl, rfl, hm⟩ := (ih r σ').mp ⟨k', hr⟩
        exact ⟨⟨q₀, r⟩ :: h, m, rfl, rfl, Rpm.Free.reaches_query_cons_self_iff.mpr hm⟩
      · rintro ⟨h, m, hσ, rfl, hr⟩
        cases h with
        | nil => exact absurd hσ (List.cons_ne_nil _ _)
        | cons x t =>
          obtain ⟨k', hk'⟩ := hr
          obtain ⟨r, rfl, hr'⟩ := Rpm.Free.after_query_cons_iff.mp hk'
          obtain ⟨rfl, rfl⟩ := List.cons.inj hσ
          exact Rpm.Free.reaches_query_cons_self_iff.mpr ((ih r _).mpr ⟨t, m, rfl, rfl, k', hr'⟩)

/-- **The game's forms of two scripts are followed alike** along a history of the game, if the
scripts are along it as a history of the script's moves. -/
theorem same_iopMoves {n : Nat} {α : Type} {c₁ c₂ : Rpm.Free (Move Word) Move.Answer α}
    {σ : GHistory n} (h : ∀ history : History, σ = liftHistory history → Same c₁ c₂ history) :
    Same (iopMoves c₁) (iopMoves c₂) σ :=
  ⟨fun a ↦ by
      rw [follows_iopMoves_iff, follows_iopMoves_iff]
      exact exists_congr fun history ↦ and_congr_right fun hσ ↦ (h history hσ).1 a,
    fun q ↦ by
      rw [reaches_iopMoves_iff, reaches_iopMoves_iff]
      exact exists_congr fun history ↦ exists_congr fun m ↦ and_congr_right fun hσ ↦
        and_congr_right fun _ ↦ (h history hσ).2 m⟩

/-! ## The bad histories -/

/-- **A bad history of the game** on `data` at a rate exponent. An answer to `plant` gives two
different out-of-domain points, or a point that has not `n + 2` coordinates. Or an answer to
`announce` claims a value that is not the data's at the point; or gives an out-of-domain point
that is not the first of an accepted answer to `plant`; or no good challenges complete the
script's moves of the history. -/
def GBad {n : Nat} (logInvRate : Nat) (data : Vector K (2 ^ n)) (history : GHistory n) : Prop :=
  (∃ z : List E × List E, (⟨.plant, z⟩ : (q : GMove n) × q.Answer) ∈ history ∧
    (z.1 ≠ z.2 ∨ z.1.length ≠ n + 2)) ∨
  ∃ (o : E) (p : Vector E n) (v : E) (z' : List E),
    (⟨.announce o, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ∈ history ∧
      (v ≠ evalWords data p.toList ∨
        (∃ z : List E × List E, (⟨.plant, z⟩ : (q : GMove n) × q.Answer) ∈ history ∧
          (z.2.all fun x ↦ !inK x) = true ∧ z.1 ≠ z') ∨
        ¬∃ coins, good n logInvRate p z' coins ∧ Within coins (iopPart history))

/-- A bad history stays bad with an answer to `plant` before it. -/
theorem gBad_cons_plant {n logInvRate : Nat} {data : Vector K (2 ^ n)} {history : GHistory n}
    (z : List E × List E) (h : GBad logInvRate data history) :
    GBad logInvRate data (⟨.plant, z⟩ :: history) := by
  rcases h with ⟨z₀, hz₀, h⟩ | ⟨o, p, v, z', hmem, h⟩
  · exact .inl ⟨z₀, List.mem_cons_of_mem _ hz₀, h⟩
  · refine .inr ⟨o, p, v, z', List.mem_cons_of_mem _ hmem, ?_⟩
    rcases h with h | ⟨z₀, hz₀, hacc, hne⟩ | h
    · exact .inl h
    · exact .inr (.inl ⟨z₀, List.mem_cons_of_mem _ hz₀, hacc, hne⟩)
    · exact .inr (.inr (by rwa [iopPart_cons_plant]))

/-! ## The correspondence of the secrets -/

/-- **One attempt, followed alike on the two tables.** After an accepted answer to `plant` whose
out-of-domain point `z` has `n + 2` coordinates, none in `K`, along a rest of the history whose
answer to `announce`, if any, claims the data's value, gives the point `z` again and has good
challenges completing the script's moves, a bijection of the masks carries the honest prover's
moves to the simulator's. -/
theorem attemptMoves_same {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) (z : List E) (hlen : z.length = n + 2)
    (hall : (z.all fun x ↦ !inK x) = true) (σ : GHistory n)
    (hσ : ∀ (o : E) (p : Vector E n) (v : E) (z' : List E),
      (⟨.announce o, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ∈ σ →
        v = evalWords data p.toList ∧ z' = z ∧
          ∃ coins, good n logInvRate p z' coins ∧ Within coins (iopPart σ)) :
    ∃ g : Vector K (2 ^ (n + 2)) → Vector K (2 ^ (n + 2)), Function.Bijective g ∧
      ∀ masks, Same (attemptMoves (realPick n data) logInvRate masks z)
        (attemptMoves (fakePick n) logInvRate (g masks) z) σ := by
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
    unfold attemptMoves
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
        unfold attemptMoves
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
        unfold attemptMoves
        rw [hcommit]
        by_cases ho : o = evalWords ((realPick n data).committed masks) z'
        · subst ho
          refine same_query_cons_self ?_
          show Same
            (iopMoves (tableMoves (zkLevels n logInvRate) (n + 2) logInvRate (Zk.point p).toList z'
              ((realPick n data).opened masks z' p (evalWords data p.toList))))
            (iopMoves (tableMoves (zkLevels n logInvRate) (n + 2) logInvRate (Zk.point p).toList z'
              ((fakePick n).opened (shiftMasks z' p (evalWords data p.toList) ρ masks) z' p
                (evalWords data p.toList)))) σ'
          rw [fake_opened_eq data z' p _ ρ masks, hl]
          refine same_iopMoves fun history hh ↦ ?_
          have hw : Within coins history := by
            rw [iopPart_cons_announce, hh, iopPart_liftHistory] at hwithin
            exact hwithin
          exact tableMoves_add_invisible first rest hfold _ z' coins _ _ hinv history hw
        · exact same_query_cons_of_ne (fun h ↦ ho (GMove.announce.inj h))
            (fun h ↦ ho (GMove.announce.inj h))

/-- **The strategies of the two tables are followed alike** along a history that is not bad, the
masks of the simulator's being those of the honest prover's with one table replaced by its image
under a bijection. -/
theorem gameStrategy_same {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) :
    ∀ τ : GHistory n, ¬GBad logInvRate data τ →
      ∃ (i : Nat) (g : Vector K (2 ^ (n + 2)) → Vector K (2 ^ (n + 2))), Function.Bijective g ∧
        ∀ l, Same (gameStrategy (realPick n data) logInvRate l)
          (gameStrategy (fakePick n) logInvRate (l.modify i g)) τ
  | [], _ => ⟨0, id, Function.bijective_id, fun l ↦ by
      cases l with
      | nil =>
        simp only [List.modify_nil, gameStrategy]
        exact same_refl _ _
      | cons m rest =>
        simp only [List.modify_zero_cons, gameStrategy]
        exact same_query_nil⟩
  | ⟨q, r⟩ :: τ, hbad => by
    cases q with
    | announce o =>
      refine ⟨0, id, Function.bijective_id, fun l ↦ ?_⟩
      cases l with
      | nil =>
        simp only [List.modify_nil, gameStrategy]
        exact same_refl _ _
      | cons m rest =>
        simp only [List.modify_zero_cons, gameStrategy]
        exact same_query_cons_of_ne (fun h ↦ nomatch h) (fun h ↦ nomatch h)
    | iop move =>
      refine ⟨0, id, Function.bijective_id, fun l ↦ ?_⟩
      cases l with
      | nil =>
        simp only [List.modify_nil, gameStrategy]
        exact same_refl _ _
      | cons m rest =>
        simp only [List.modify_zero_cons, gameStrategy]
        exact same_query_cons_of_ne (fun h ↦ nomatch h) (fun h ↦ nomatch h)
    | plant =>
      by_cases hacc : (r.2.all fun x ↦ !inK x) = true
      · have hz : r.1 = r.2 ∧ r.1.length = n + 2 := by
          by_contra hne
          exact hbad (.inl ⟨r, List.mem_cons_self, by tauto⟩)
        have hall : (r.1.all fun x ↦ !inK x) = true := by rw [hz.1]; exact hacc
        obtain ⟨g, hg, hsame⟩ := attemptMoves_same hvalid data r.1 hz.2 hall τ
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
          simp only [List.modify_nil, gameStrategy]
          exact same_refl _ _
        | cons m rest =>
          simp only [List.modify_zero_cons, gameStrategy]
          refine same_query_cons_self ?_
          simp only [hacc, ↓reduceIte]
          exact hsame m
      · obtain ⟨i, g, hg, hsame⟩ := gameStrategy_same hvalid data τ
          fun h ↦ hbad (gBad_cons_plant r h)
        refine ⟨i + 1, g, hg, fun l ↦ ?_⟩
        cases l with
        | nil =>
          simp only [List.modify_nil, gameStrategy]
          exact same_refl _ _
        | cons m rest =>
          simp only [List.modify_succ_cons, gameStrategy]
          refine same_query_cons_self ?_
          simp only [hacc]
          exact hsame rest

/-! ## Fixed-answer equivalence -/

/-- **Lemma E, for any bad histories that hold those of `GBad`.** On an admitted layout, the
strategies of the honest table and of the simulator's, each cut at the first bad history, follow
every transcript to every result with the same probability, the masks drawn by `masksLaw`. -/
theorem gameStrategy_fixedAnswerEquiv_of_bad {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) (bad : GHistory n → Prop)
    (hbad : ∀ τ, GBad logInvRate data τ → bad τ) :
    Common.Interactive.FixedAnswerEquiv (masksLaw (n + 2))
      (fun masks ↦ (gameStrategy (realPick n data) logInvRate masks).trim bad)
      (masksLaw (n + 2))
      (fun masks ↦ (gameStrategy (fakePick n) logInvRate masks).trim bad) := by
  refine Common.Interactive.fixedAnswerEquiv_trim bad (fun τ a hτ ↦ ?_) (fun τ q hτ ↦ ?_)
  · obtain ⟨i, g, hg, hsame⟩ := gameStrategy_same hvalid data τ
      fun h ↦ hτ ⟨τ, List.prefix_refl τ, hbad τ h⟩
    exact (prEvent_congr _ _ _ fun masks ↦ (hsame masks).1 a).trans
      ((prEvent_map (masksLaw (n + 2)) (fun masks ↦ masks.modify i g)
        (fun masks ↦ (gameStrategy (fakePick n) logInvRate masks).Follows τ a)).symm.trans
        ((masksLaw_modify_evalDistEq i hg).prEvent_eq _))
  · obtain ⟨i, g, hg, hsame⟩ := gameStrategy_same hvalid data τ
      fun h ↦ hτ ⟨τ, List.prefix_refl τ, hbad τ h⟩
    exact (prEvent_congr _ _ _ fun masks ↦ (hsame masks).2 q).trans
      ((prEvent_map (masksLaw (n + 2)) (fun masks ↦ masks.modify i g)
        (fun masks ↦ (gameStrategy (fakePick n) logInvRate masks).Reaches τ q)).symm.trans
        ((masksLaw_modify_evalDistEq i hg).prEvent_eq _))

/-- **Lemma E.** On an admitted layout, the strategies of the honest table and of the
simulator's, each cut at the first bad history (`GBad`), are fixed-answer equivalent, the masks
drawn by `masksLaw`. -/
theorem gameStrategy_fixedAnswerEquiv {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) :
    Common.Interactive.FixedAnswerEquiv (masksLaw (n + 2))
      (fun masks ↦ (gameStrategy (realPick n data) logInvRate masks).trim (GBad logInvRate data))
      (masksLaw (n + 2))
      (fun masks ↦ (gameStrategy (fakePick n) logInvRate masks).trim (GBad logInvRate data)) :=
  gameStrategy_fixedAnswerEquiv_of_bad hvalid data _ fun _ h ↦ h

end LeanPcs.Zk

end
