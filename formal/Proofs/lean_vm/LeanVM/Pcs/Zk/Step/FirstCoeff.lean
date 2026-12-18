module

public import LeanVM.Pcs.Zk.Step.BadSplit
public import LeanVM.Pcs.Zk.FirstMessage

/-!
# The first round message is uniform given the history up to the opening's first challenge

Before the opening's first challenge the strategy of the honest table reads the masks of the
announced attempt only through the value it announces, the committed table's at the out-of-domain
point. Masks that are zero there and set the first round message's constant coefficient
(`exists_masks_firstMessage`) can be added to them: the masks' law is kept, the history is
followed alike, and the coefficient moves by any value. So, given that the strategy reaches the
first challenge, the coefficient is uniform.

* `prEvent_and_eq_some_le_of_shift`: a value that shifts of the secret move by every element of
  a finite group, the law and an event kept, takes each value with probability at most the
  event's over the order of the group.
* `firstCoeff`: the first round message's constant coefficient that the masks give on a history
  of answers to `plant`, all refused but the last, and one answered `announce`.
* `firstCoeff_shift`: the shift of the masks, along a history with no mismatch.
* `firstCoeff_uniform`: the result. `firstCoeffHit_le` is its form for
  `Common.Interactive.secret_unpredictable`, and `firstCoeff_unpredictable` that theorem on it:
  no guess of an environment hits the coefficient but with probability its budget over `|E|`.
* `reaches_after_sample`: after the batching challenge the strategy sends the coefficient that
  `firstCoeff` gives on the history before it.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (prodRound)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## A value that shifts of the secret move is uniform -/

section Shift

variable {Ω G : Type}

/-- **The values of a function split an event**: summed over the values, the probabilities of an
event with each value of a partial function are at most the event's. -/
theorem sum_prEvent_and_eq_some_le [Fintype G] (μ : ProbComp Ω) (R : Ω → Prop)
    (F : Ω → Option G) :
    ∑ g : G, Pr{let ω ← μ}[R ω ∧ F ω = some g] ≤ Pr{let ω ← μ}[R ω] := by
  classical
  calc ∑ g : G, Pr{let ω ← μ}[R ω ∧ F ω = some g]
      = ∑ g : G, ∑' ω, if R ω ∧ F ω = some g then Pr{let y ← μ}[y = ω] else 0 :=
        Finset.sum_congr rfl fun g _ ↦ prEvent_eq_tsum_ite μ _
    _ = ∑' ω, ∑ g : G, if R ω ∧ F ω = some g then Pr{let y ← μ}[y = ω] else 0 :=
        (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
    _ ≤ ∑' ω, if R ω then Pr{let y ← μ}[y = ω] else 0 := by
        refine tsum_le_tsum fun ω ↦ ?_
        by_cases hR : R ω
        · simp only [hR, true_and, ↓reduceIte]
          cases F ω with
          | none => simp
          | some x => simp
        · simp [hR]
    _ = Pr{let ω ← μ}[R ω] := (prEvent_eq_tsum_ite μ R).symm

/-- **A value that shifts of the secret move is uniform.** Let `F` be a partial function of the
secret with values in a finite group. If for each `c` of the group a map of the secrets keeps
their law and the event `R`, and adds `c` to `F`, then `R` holds with `F` at a given value with
probability at most that of `R` over the order of the group. -/
theorem prEvent_and_eq_some_le_of_shift [AddGroup G] [Fintype G] (μ : ProbComp Ω) (R : Ω → Prop)
    (F : Ω → Option G)
    (hshift : ∀ c : G, ∃ m : Ω → Ω, m <$> μ =ᵈ μ ∧
      ∀ ω, (R ω ↔ R (m ω)) ∧ F (m ω) = (F ω).map (· + c))
    (g : G) :
    Pr{let ω ← μ}[R ω ∧ F ω = some g] ≤ (Fintype.card G : ℝ≥0∞)⁻¹ * Pr{let ω ← μ}[R ω] := by
  have heq : ∀ g' : G,
      Pr{let ω ← μ}[R ω ∧ F ω = some g'] = Pr{let ω ← μ}[R ω ∧ F ω = some g] := fun g' ↦ by
    obtain ⟨m, hm, hmR⟩ := hshift (-g' + g)
    refine (prEvent_congr μ _ _ fun ω ↦ ?_).trans
      ((prEvent_map μ m fun ω ↦ R ω ∧ F ω = some g).symm.trans (hm.prEvent_eq _))
    rw [(hmR ω).2, ← (hmR ω).1]
    refine and_congr_right fun _ ↦ ?_
    cases F ω with
    | none => simp
    | some x =>
      simp only [Option.map_some, Option.some.injEq]
      exact ⟨by rintro rfl; exact add_neg_cancel_left x g,
        fun h ↦ add_right_cancel (h.trans (add_neg_cancel_left g' g).symm)⟩
  have hsum := sum_prEvent_and_eq_some_le μ R F
  simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact (ENNReal.mul_le_iff_le_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)).mp hsum

end Shift

/-! ## The first round message's constant coefficient on a history -/

/-- **The first round message's constant coefficient of an opening**, from the masks of its
commitment, a batching challenge and the history after the accepted answer to `plant`: if the
history is one answered `announce`, the constant coefficient of the first round polynomial of
level `0` of the table the honest prover opens. None on another history. -/
def openingCoeff {n : Nat} (data : Vector K (2 ^ n)) (masks : Vector K (2 ^ (n + 2))) (ε : E) :
    GHistory n → Option E
  | [⟨.announce _, some (p, v, z')⟩] =>
    some ((prodRound (level0Fold ε (Zk.point p).toList z'
      ((realPick n data).opened masks z' p v) [])).headD 0)
  | _ => none

/-- **The first round message's constant coefficient that the masks give on a history**, at a
batching challenge. On a history of answers to `plant`, all refused but the last, then one
answered `announce`, it is that of the opening (`openingCoeff`) on the masks of the accepted
attempt. None on another history, or if the masks are too few. -/
def firstCoeff {n : Nat} (data : Vector K (2 ^ n)) :
    List (Vector K (2 ^ (n + 2))) → GHistory n → E → Option E
  | [], _, _ => none
  | _ :: _, [], _ => none
  | masks :: rest, ⟨.plant, z⟩ :: τ, ε =>
    if z.2.all fun x ↦ !inK x then openingCoeff data masks ε τ else firstCoeff data rest τ ε
  | _ :: _, ⟨.announce _, _⟩ :: _, _ => none
  | _ :: _, ⟨.iop _, _⟩ :: _, _ => none

theorem firstCoeff_cons_plant {n : Nat} (data : Vector K (2 ^ n))
    (masks : Vector K (2 ^ (n + 2))) (rest : List (Vector K (2 ^ (n + 2))))
    (z : List E × List E) (τ : GHistory n) (ε : E) :
    firstCoeff data (masks :: rest) (⟨.plant, z⟩ :: τ) ε =
      if z.2.all fun x ↦ !inK x then openingCoeff data masks ε τ
      else firstCoeff data rest τ ε := rfl

/-- The opening has no first round message on a history that is not one answered `announce`. -/
theorem openingCoeff_eq_none {n : Nat} (data : Vector K (2 ^ n))
    (masks : Vector K (2 ^ (n + 2))) (ε : E) {τ : GHistory n}
    (h : ∀ (o : E) (p : Vector E n) (v : E) (z' : List E),
      τ ≠ [⟨.announce o, some (p, v, z')⟩]) :
    openingCoeff data masks ε τ = none := by
  unfold openingCoeff
  split
  · exact absurd rfl (h _ _ _ _)
  · rfl

/-! ## The strategy up to the opening's first challenge -/

/-- A mismatch stays with an answer to `plant` before the history. -/
theorem Mismatch.cons_plant {n : Nat} {data : Vector K (2 ^ n)} {τ : GHistory n}
    (z : List E × List E) (h : Mismatch data τ) : Mismatch data (⟨.plant, z⟩ :: τ) := by
  rcases h with ⟨z₀, hz₀, h⟩ | ⟨o, p, v, z', hmem, h | ⟨z₀, hz₀, h⟩⟩
  · exact .inl ⟨z₀, List.mem_cons_of_mem _ hz₀, h⟩
  · exact .inr ⟨o, p, v, z', List.mem_cons_of_mem _ hmem, .inl h⟩
  · exact .inr ⟨o, p, v, z', List.mem_cons_of_mem _ hmem,
      .inr ⟨z₀, List.mem_cons_of_mem _ hz₀, h⟩⟩

/-- The prover's first move on a table is to ask the batching challenge. -/
theorem tableMoves_eq_query (levels : List LeanPcs.Level) (m logInvRate : Nat)
    (point oodPoint : List E) (table : Vector K (2 ^ m)) :
    ∃ k, tableMoves levels m logInvRate point oodPoint table = .query .sample k :=
  ⟨_, rfl⟩

/-- **An attempt reaches the opening's first challenge after its answered announcement** exactly
when the announced value is the committed table's at the out-of-domain point. -/
theorem attemptMoves_reaches_sample {n : Nat} (pick : Pick n) (logInvRate : Nat)
    (masks : Vector K (2 ^ (n + 2))) (z : List E) (o : E) (p : Vector E n) (v : E)
    (z' : List E) :
    (attemptMoves pick logInvRate masks z).Reaches [⟨.announce o, some (p, v, z')⟩]
        (.iop .sample) ↔
      o = evalWords (pick.committed masks) z := by
  unfold attemptMoves
  constructor
  · intro h
    by_contra ho
    exact Rpm.Free.not_reaches_query_cons_of_ne (fun h' ↦ ho (GMove.announce.inj h')) h
  · rintro rfl
    rw [Rpm.Free.reaches_query_cons_self_iff]
    obtain ⟨k, hk⟩ := tableMoves_eq_query (zkLevels n logInvRate) (n + 2) logInvRate
      (Zk.point p).toList z' (pick.opened masks z' p v)
    show (iopMoves (tableMoves (zkLevels n logInvRate) (n + 2) logInvRate (Zk.point p).toList z'
      (pick.opened masks z' p v))).Reaches [] (.iop .sample)
    rw [hk, iopMoves]
    exact Rpm.Free.reaches_query_nil_iff.mpr rfl

/-- **A shift of the masks of the announced attempt moves the first round message.** Along a
history with no mismatch that gives a first round message, at a batching challenge that is not
zero, for each `c` some masks added to those of one attempt keep whether the strategy of the
honest table reaches the opening's first challenge, and add `c` to the first round message's
constant coefficient. -/
theorem firstCoeff_shift {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) (ε : E) (hε : ε ≠ 0) (c : E) :
    ∀ τ : GHistory n, ¬Mismatch data τ →
      (∀ l, firstCoeff data l τ ε = none) ∨
        ∃ (i : Nat) (ρ : Vector K (2 ^ (n + 2))), ∀ l,
          ((gameStrategy (realPick n data) logInvRate l).Reaches τ (.iop .sample) ↔
            (gameStrategy (realPick n data) logInvRate
              (l.modify i fun masks ↦ addWords masks ρ)).Reaches τ (.iop .sample)) ∧
          firstCoeff data (l.modify i fun masks ↦ addWords masks ρ) τ ε =
            (firstCoeff data l τ ε).map (· + c)
  | [], _ => .inl fun l ↦ by cases l <;> rfl
  | ⟨.announce o, r⟩ :: τ, _ => .inl fun l ↦ by cases l <;> rfl
  | ⟨.iop move, r⟩ :: τ, _ => .inl fun l ↦ by cases l <;> rfl
  | ⟨.plant, z⟩ :: τ, hτ => by
    by_cases hacc : (z.2.all fun x ↦ !inK x) = true
    · by_cases hshape : ∃ (o : E) (p : Vector E n) (v : E) (z' : List E),
          τ = [⟨.announce o, some (p, v, z')⟩]
      · obtain ⟨o, p, v, z', rfl⟩ := hshape
        have hz : z.1 = z.2 ∧ z.1.length = n + 2 := by
          by_contra hne
          exact hτ (.inl ⟨z, List.mem_cons_self, by tauto⟩)
        have hz' : z.1 = z' := by
          by_contra hne
          exact hτ (.inr ⟨o, p, v, z', List.mem_cons_of_mem _ List.mem_cons_self,
            .inr ⟨z, List.mem_cons_self, hacc, hne⟩⟩)
        have hood : ∀ x ∈ z', inK x = false := fun x hx ↦ by
          have := List.all_eq_true.mp hacc x (by rw [← hz.1, hz']; exact hx)
          simpa using this
        obtain ⟨ρ, hρ, hc⟩ := exists_masks_firstMessage hvalid p z' (hz' ▸ hz.2) hood ε hε c
        have htable : ∀ masks, Zk.table data (addWords masks ρ) =
            addWords (Zk.table data masks) (Zk.table (Vector.replicate _ 0) ρ) := fun masks ↦ by
          rw [← table_add, addWords_zero]
        refine .inr ⟨0, ρ, fun l ↦ ?_⟩
        cases l with
        | nil => exact ⟨Iff.rfl, rfl⟩
        | cons masks rest =>
          rw [List.modify_zero_cons]
          constructor
          · simp only [gameStrategy]
            rw [Rpm.Free.reaches_query_cons_self_iff, Rpm.Free.reaches_query_cons_self_iff,
              ite_eq_left hacc, ite_eq_left hacc, attemptMoves_reaches_sample,
              attemptMoves_reaches_sample]
            show o = evalWords (Zk.table data masks) z.1 ↔
              o = evalWords (Zk.table data (addWords masks ρ)) z.1
            rw [htable, evalWords_add, hz', hρ, add_zero]
          · rw [firstCoeff_cons_plant, firstCoeff_cons_plant, ite_eq_left hacc, ite_eq_left hacc]
            show some ((prodRound (level0Fold ε (Zk.point p).toList z'
                (Zk.table data (addWords masks ρ)) [])).headD 0) =
              some ((prodRound (level0Fold ε (Zk.point p).toList z'
                (Zk.table data masks) [])).headD 0 + c)
            rw [htable, firstMessage_add, hc]
      · refine .inl fun l ↦ ?_
        cases l with
        | nil => rfl
        | cons masks rest =>
          rw [firstCoeff_cons_plant, ite_eq_left hacc]
          exact openingCoeff_eq_none data masks ε fun o p v z' h ↦ hshape ⟨o, p, v, z', h⟩
    · rcases firstCoeff_shift hvalid data ε hε c τ (fun h ↦ hτ (h.cons_plant z)) with
        h | ⟨i, ρ, h⟩
      · refine .inl fun l ↦ ?_
        cases l with
        | nil => rfl
        | cons masks rest =>
          rw [firstCoeff_cons_plant, ite_eq_right hacc]
          exact h rest
      · refine .inr ⟨i + 1, ρ, fun l ↦ ?_⟩
        cases l with
        | nil => exact ⟨Iff.rfl, rfl⟩
        | cons masks rest =>
          rw [List.modify_succ_cons]
          constructor
          · simp only [gameStrategy]
            rw [Rpm.Free.reaches_query_cons_self_iff, Rpm.Free.reaches_query_cons_self_iff,
              ite_eq_right hacc, ite_eq_right hacc]
            exact (h rest).1
          · rw [firstCoeff_cons_plant, firstCoeff_cons_plant, ite_eq_right hacc, ite_eq_right hacc]
            exact (h rest).2

/-! ## The result -/

/-- **The first round message is uniform given the history up to the opening's first
challenge.** Among the masks whose strategy reaches the opening's first challenge after a history
with no mismatch, each value of the first round message's constant coefficient, at a batching
challenge that is not zero, has probability at most `1 / |E|`. -/
theorem firstCoeff_uniform {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) (τ : GHistory n) (hτ : ¬Mismatch data τ) (ε : E) (hε : ε ≠ 0)
    (g : E) :
    Pr{let l ← masksLaw (n + 2)}[
        (gameStrategy (realPick n data) logInvRate l).Reaches τ (.iop .sample) ∧
          firstCoeff data l τ ε = some g] ≤
      (Fintype.card E : ℝ≥0∞)⁻¹ * Pr{let l ← masksLaw (n + 2)}[
        (gameStrategy (realPick n data) logInvRate l).Reaches τ (.iop .sample)] := by
  by_cases hnone : ∀ l, firstCoeff data l τ ε = none
  · rw [prEvent_eq_zero_of_forall_not _ _ fun l h ↦ by
      rw [hnone l] at h
      exact nomatch h.2]
    exact zero_le
  · refine prEvent_and_eq_some_le_of_shift _ _ _ (fun c ↦ ?_) g
    rcases firstCoeff_shift hvalid data ε hε c τ hτ with h | ⟨i, ρ, h⟩
    · exact absurd h hnone
    · exact ⟨fun l ↦ l.modify i fun masks ↦ addWords masks ρ,
        masksLaw_modify_evalDistEq i
          (Function.Involutive.bijective fun masks ↦ addWords_cancel_right masks ρ), h⟩

/-- `firstCoeff_uniform`, with the order of `E`. -/
theorem firstCoeff_uniform_pow {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) (τ : GHistory n) (hτ : ¬Mismatch data τ) (ε : E) (hε : ε ≠ 0)
    (g : E) :
    Pr{let l ← masksLaw (n + 2)}[
        (gameStrategy (realPick n data) logInvRate l).Reaches τ (.iop .sample) ∧
          firstCoeff data l τ ε = some g] ≤
      (2 ^ 192 : ℝ≥0∞)⁻¹ * Pr{let l ← masksLaw (n + 2)}[
        (gameStrategy (realPick n data) logInvRate l).Reaches τ (.iop .sample)] := by
  have h := firstCoeff_uniform hvalid data τ hτ ε hε g
  rwa [E.card, Nat.cast_pow, Nat.cast_ofNat] at h

/-- **A guess hits the first round message**: the move reached is the opening's first challenge,
the history before it has no mismatch, and the guess is a batching challenge that is not zero
with the first round message's constant coefficient that the masks give at it. -/
def FirstCoeffHit {n : Nat} (data : Vector K (2 ^ n)) (l : List (Vector K (2 ^ (n + 2))))
    (τ : GHistory n) (q : GMove n) (guess : E × E) : Prop :=
  q = .iop .sample ∧ ¬Mismatch data τ ∧ guess.1 ≠ 0 ∧ firstCoeff data l τ guess.1 = some guess.2

/-- **No guess hits the first round message but with probability `1 / |E|`**, given that the
strategy of the honest table reaches the move after the history. -/
theorem firstCoeffHit_le {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) (τ : GHistory n) (q : GMove n) (guess : E × E) :
    Pr{let l ← masksLaw (n + 2)}[
        (gameStrategy (realPick n data) logInvRate l).Reaches τ q ∧
          FirstCoeffHit data l τ q guess] ≤
      (Fintype.card E : ℝ≥0∞)⁻¹ * Pr{let l ← masksLaw (n + 2)}[
        (gameStrategy (realPick n data) logInvRate l).Reaches τ q] := by
  by_cases h : q = .iop .sample ∧ ¬Mismatch data τ ∧ guess.1 ≠ 0
  · obtain ⟨rfl, hτ, hε⟩ := h
    exact (prEvent_mono _ _ _ fun l hl ↦ ⟨hl.1, hl.2.2.2.2⟩).trans
      (firstCoeff_uniform hvalid data τ hτ guess.1 hε guess.2)
  · rw [prEvent_eq_zero_of_forall_not _ _ fun l hl ↦ h ⟨hl.2.1, hl.2.2.1, hl.2.2.2.1⟩]
    exact zero_le

/-- **No guess of an environment hits the first round message.** Let an environment of the game's
moves make guesses in each step, each a batching challenge with a value, paid from a budget of
the state on the states of an invariant it keeps. Then in the run of the strategy of the honest
table, the masks drawn by `masksLaw`, some guess hits the first round message (`FirstCoeffHit`)
with probability at most the budget at the start over `|E|`. -/
theorem firstCoeff_unpredictable {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) {σ : Type} (env : (q : GMove n) → StateT σ ProbComp q.Answer)
    (guesses : (q : GMove n) → σ → q.Answer → σ → List (E × E)) (inv : σ → Prop)
    (budget : σ → ℕ) (hinv : ∀ q s, inv s → ∀ z ∈ support ((env q).run s), inv z.2)
    (hbudget : ∀ q s, inv s → ∀ z ∈ support ((env q).run s),
      (guesses q s z.1 z.2).length + budget z.2 ≤ budget s)
    (s : σ) (hs : inv s) :
    Pr{let l ← masksLaw (n + 2);
        let y ← (gameStrategy (realPick n data) logInvRate l).runTrace env s}[
        y.1.Any (fun τ q s r s' ↦ ∃ guess ∈ guesses q s r s', FirstCoeffHit data l τ q guess)
          s] ≤
      budget s * (Fintype.card E : ℝ≥0∞)⁻¹ :=
  Common.Interactive.secret_unpredictable (masksLaw (n + 2))
    (fun l ↦ gameStrategy (realPick n data) logInvRate l) env guesses
    (fun l τ q guess ↦ FirstCoeffHit data l τ q guess) _
    (fun τ q guess ↦ firstCoeffHit_le hvalid data τ q guess) inv budget hinv hbudget s hs

/-! ## The coefficient is the one the strategy sends -/

/-- The game's form of a script is not answered along a history with an answer to `announce`. -/
theorem not_after_iopMoves_announce {n : Nat} {α : Type}
    (c : Rpm.Free (Move Word) Move.Answer α) (σ σ' : GHistory n) (o : E)
    (r : Option (Vector E n × E × List E)) (c' : Rpm.Free (GMove n) GMove.Answer α) :
    ¬(iopMoves c).After (σ ++ ⟨.announce o, r⟩ :: σ') c' := by
  induction c generalizing σ with
  | pure a =>
    rw [iopMoves, Rpm.Free.after_pure_iff]
    exact fun h ↦ absurd h.1 (by simp)
  | query q k ih =>
    rw [iopMoves]
    cases σ with
    | nil =>
      rw [List.nil_append]
      exact Rpm.Free.not_after_query_cons_of_ne fun h ↦ nomatch h
    | cons y σ₀ =>
      rw [List.cons_append, Rpm.Free.after_query_cons_iff]
      rintro ⟨r', -, h⟩
      exact ih r' σ₀ h

/-- **After an answered announcement the strategy opens the table of one of its masks**, and
`firstCoeff` gives the first round message's constant coefficient of that table: if the strategy
of the honest table, answered along a history that ends with an answer to `announce` of a point
`p` and an out-of-domain point `z'`, continues as `c`, then `c` is the prover's moves on the
table of the data and one of the masks. -/
theorem after_announce {n logInvRate : Nat} (data : Vector K (2 ^ n)) (o : E) (p : Vector E n)
    (v : E) (z' : List E) (c : Rpm.Free (GMove n) GMove.Answer Unit)
    (l : List (Vector K (2 ^ (n + 2)))) (τ : GHistory n)
    (h : (gameStrategy (realPick n data) logInvRate l).After
      (τ ++ [⟨.announce o, some (p, v, z')⟩]) c) :
    ∃ masks ∈ l,
      c = iopMoves (tableMoves (zkLevels n logInvRate) (n + 2) logInvRate (Zk.point p).toList z'
        (Zk.table data masks)) ∧
      ∀ ε, firstCoeff data l (τ ++ [⟨.announce o, some (p, v, z')⟩]) ε =
        some ((prodRound (level0Fold ε (Zk.point p).toList z' (Zk.table data masks) [])).headD
          0) := by
  induction l generalizing τ with
  | nil =>
    rw [gameStrategy, Rpm.Free.after_pure_iff] at h
    exact absurd h.1 (by simp)
  | cons masks rest ih =>
    rw [gameStrategy] at h
    cases τ with
    | nil => exact absurd h (Rpm.Free.not_after_query_cons_of_ne fun h' ↦ nomatch h')
    | cons y τ =>
      rw [List.cons_append, Rpm.Free.after_query_cons_iff] at h
      obtain ⟨z, rfl, h⟩ := h
      by_cases hacc : (z.2.all fun x ↦ !inK x) = true
      · rw [ite_eq_left hacc, attemptMoves] at h
        cases τ with
        | nil =>
          by_cases ho : o = evalWords ((realPick n data).committed masks) z.1
          · rw [List.nil_append, ho, Rpm.Free.after_query_cons_self_iff,
              Rpm.Free.after_nil_iff] at h
            refine ⟨masks, List.mem_cons_self, h, fun ε ↦ ?_⟩
            rw [List.cons_append, List.nil_append, firstCoeff_cons_plant, ite_eq_left hacc]
            rfl
          · exact absurd h (Rpm.Free.not_after_query_cons_of_ne fun h' ↦
              ho (GMove.announce.inj h'))
        | cons y' τ' =>
          rw [List.cons_append, Rpm.Free.after_query_cons_iff] at h
          obtain ⟨r, -, h⟩ := h
          rcases r with _ | ⟨p', v', z''⟩
          · exact absurd (Rpm.Free.after_pure_iff.mp h).1 (by simp)
          · exact absurd h (not_after_iopMoves_announce _ τ' [] o _ c)
      · rw [ite_eq_right hacc] at h
        obtain ⟨m, hm, hc, hF⟩ := ih τ h
        refine ⟨m, List.mem_cons_of_mem _ hm, hc, fun ε ↦ ?_⟩
        rw [List.cons_append, firstCoeff_cons_plant, ite_eq_right hacc]
        exact hF ε

/-- **The prover's first two moves on a table**: it asks the batching challenge `ε`, then sends
the constant coefficient of the first round polynomial of level `0`. -/
theorem tableMoves_eq_sample_send {m logInvRate : Nat} (first : LeanPcs.Level)
    (rest : List LeanPcs.Level) (hfold : first.whir.fold = Whir.initialFold)
    (point oodPoint : List E) (table : Vector K (2 ^ m)) :
    ∃ k : E → Unit → Rpm.Free (Move Word) Move.Answer Unit,
      tableMoves (first :: rest) m logInvRate point oodPoint table =
        .query .sample fun ε ↦
          .query (.send ((prodRound (level0Fold ε point oodPoint table [])).headD 0)) (k ε) := by
  obtain ⟨⟨fold, rate, queries⟩, bits⟩ := first
  obtain rfl : fold = Whir.initialFold := hfold
  exact ⟨_, rfl⟩

/-- **The strategy sends the coefficient that `firstCoeff` gives.** On an admitted layout, the
move that the strategy of the honest table reaches after a history that ends with an answer to
`announce` and the batching challenge `ε` is to send the first round message's constant
coefficient that the masks give on the history at `ε`. -/
theorem reaches_after_sample {n logInvRate : Nat} (hvalid : ZkValid n logInvRate)
    (data : Vector K (2 ^ n)) (l : List (Vector K (2 ^ (n + 2)))) (τ : GHistory n) (o : E)
    (p : Vector E n) (v : E) (z' : List E) (ε : E) (q : GMove n)
    (h : (gameStrategy (realPick n data) logInvRate l).Reaches
      (τ ++ [⟨.announce o, some (p, v, z')⟩] ++ [⟨.iop .sample, ε⟩]) q) :
    ∃ x, q = .iop (.send x) ∧
      firstCoeff data l (τ ++ [⟨.announce o, some (p, v, z')⟩]) ε = some x := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨c, hc, hk⟩ := Rpm.Free.after_append_iff.mp hk
  obtain ⟨masks, -, rfl, hF⟩ := after_announce data o p v z' c l τ hc
  obtain ⟨first, rest, hladder, hfold, -⟩ := ladder_zkValid hvalid
  have hl : zkLevels n logInvRate = first :: rest := by
    simp only [zkLevels, hladder, Option.getD_some]
  obtain ⟨k', hk'⟩ := tableMoves_eq_sample_send (logInvRate := logInvRate) first rest hfold
    (Zk.point p).toList z' (Zk.table data masks)
  rw [hl, hk'] at hk
  have hq : Rpm.Free.query q k = .query (.iop (.send ((prodRound
      (level0Fold ε (Zk.point p).toList z' (Zk.table data masks) [])).headD 0)))
      fun r ↦ iopMoves (k' ε r) :=
    Rpm.Free.after_nil_iff.mp (Rpm.Free.after_query_cons_self_iff.mp hk)
  injection hq with hq
  exact ⟨_, hq, hF ε⟩

end LeanPcs.Zk

end
