module

public import LeanVM.Pcs.Zk.Step.RunIdeal

/-!
# The accepted out-of-domain point against the ideal commitment

`acceptedPoint_le_ideal`: in the run of the strategy on any table, after the choice of a
distinguisher of at most `Q` calls, an event of the out-of-domain point of the accepted answer
to `plant` is at most as likely as at the out-of-domain point of the ideal commitment
(`idealPoint`), plus the freshness term. It is the part of `run_le_ideal` before any answer to
`announce`, from `plant_step` and `choice_step` alone.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The histories of the strategy -/

/-- **The accepted point of a history of the strategy is in `A`**: the first accepted answer to
`plant` gives a point of `A`. -/
def EvAcc {n : Nat} (A : List E → Prop) : GHistory n → Prop
  | ⟨.plant, z⟩ :: τ => if (z.2.all fun x ↦ !inK x) = true then A z.1 else EvAcc A τ
  | _ => False

theorem evAcc_cons_plant {n : Nat} (A : List E → Prop) (z₁ z₂ : List E) (τ : GHistory n) :
    EvAcc A (⟨.plant, (z₁, z₂)⟩ :: τ) =
      if (z₂.all fun x ↦ !inK x) = true then A z₁ else EvAcc A τ := rfl

/-- A history that the attempt's moves follow is an answer to `announce` and moves of the
script. -/
theorem attemptMoves_follows_shape {n : Nat} (pick : Pick n) (logInvRate : Nat)
    (m : Vector K (2 ^ (n + 2))) (z : List E) (τ : GHistory n) (a : Unit)
    (hf : (attemptMoves pick logInvRate m z).Follows τ a) :
    ∃ (o : E) (r : Option (Vector E n × E × List E)) (hh : History),
      τ = ⟨.announce o, r⟩ :: liftHistory hh := by
  rw [attemptMoves] at hf
  cases τ with
  | nil => exact absurd hf Rpm.Free.not_follows_query_nil
  | cons y τ'' =>
    obtain ⟨r, rfl, hr⟩ := Rpm.Free.after_query_cons_iff.mp hf
    rcases r with _ | ⟨p, v, z'⟩
    · rw [openingMoves] at hr
      obtain ⟨rfl, -⟩ := Rpm.Free.follows_pure_iff.mp hr
      exact ⟨_, none, [], rfl⟩
    · rw [openingMoves] at hr
      obtain ⟨hh, rfl, -⟩ := (follows_iopMoves_iff _ _ _).mp hr
      exact ⟨_, some (p, v, z'), hh, rfl⟩

/-- **An accepted answer to `plant` with a point of `A`**, in a history that the strategy
follows, is the first accepted one. -/
theorem evAcc_of_follows {n : Nat} (A : List E → Prop) (pick : Pick n) (logInvRate : Nat) :
    ∀ (masks : List (Vector K (2 ^ (n + 2)))) (τ : GHistory n) (a : Unit),
      (gameStrategy pick logInvRate masks).Follows τ a →
      (∃ z : List E × List E, (⟨.plant, z⟩ : (q : GMove n) × q.Answer) ∈ τ ∧
        (z.2.all fun x ↦ !inK x) = true ∧ A z.1) → EvAcc A τ
  | [], τ, a, hf, h => by
    rw [gameStrategy] at hf
    obtain ⟨rfl, -⟩ := Rpm.Free.follows_pure_iff.mp hf
    obtain ⟨z, hz, -⟩ := h
    exact absurd hz List.not_mem_nil
  | m :: rest, τ, a, hf, h => by
    rw [gameStrategy] at hf
    cases τ with
    | nil => exact absurd hf Rpm.Free.not_follows_query_nil
    | cons y τ' =>
      obtain ⟨z, rfl, hz⟩ := Rpm.Free.after_query_cons_iff.mp hf
      obtain ⟨z₁, z₂⟩ := z
      rw [evAcc_cons_plant]
      obtain ⟨z₀, hz₀, hacc₀, hA⟩ := h
      by_cases hacc : (z₂.all fun x ↦ !inK x) = true
      · rw [ite_eq_left hacc]
        have hz' : (attemptMoves pick logInvRate m z₁).Follows τ' a := by
          simp only [hacc, ↓reduceIte] at hz
          exact hz
        obtain ⟨o, r, hh, rfl⟩ := attemptMoves_follows_shape pick logInvRate m z₁ τ' a hz'
        obtain rfl := plant_mem_attempt hz₀
        exact hA
      · rw [ite_eq_right hacc]
        have hz' : (gameStrategy pick logInvRate rest).Follows τ' a := by
          simp only [hacc, Bool.false_eq_true, ↓reduceIte] at hz
          exact hz
        refine evAcc_of_follows A pick logInvRate rest τ' a hz' ⟨z₀, ?_, hacc₀, hA⟩
        rcases List.mem_cons.mp hz₀ with he | he
        · obtain rfl : z₀ = (z₁, z₂) := eq_of_heq (Sigma.mk.inj he).2
          exact absurd hacc₀ hacc
        · exact he

/-! ## The attempts in turn -/

/-- An event that does not read a draw is at most as likely after it. -/
theorem prEvent_map_const_le {α : Type} (mx : ProbComp α) (P : Prop) :
    Pr{let b ← (fun _ ↦ P) <$> mx}[b] ≤ Pr{let b ← (pure P : ProbComp Prop)}[b] := by
  have h := prEvent_bind_const_le mx (pure P : ProbComp Prop)
  rw [bind_pure_comp] at h
  exact h

section Strategy

variable {choice : ZeroKnowledgeChoice} (hvalid : ZkValid choice.n choice.logInvRate)
  (pick : Pick choice.n) (A : List E → Prop) (G : List E → ProbComp Prop)
  (hG : ∀ z, Pr{let b ← (pure (A z) : ProbComp Prop)}[b] ≤ Pr{let b ← G z}[b])

include hvalid hG in
/-- One attempt more, for the accepted point: as `strategy_cons_le`. -/
theorem point_cons_le (m : Vector K (2 ^ (choice.n + 2)))
    (rest : List (Vector K (2 ^ (choice.n + 2)))) {N : Nat} (st : GState choice.n)
    (hs : Sized3 N st.2.1 st.2.2) (hinv : SimInv st.2.1 st.2.2)
    (Tl : (Fin (choice.n + 2) → E) → ProbComp Prop) (R η' : ℝ≥0∞)
    (ih : ∀ st' : GState choice.n, Sized3 (N + plantCost) st'.2.1 st'.2.2 →
      SimInv st'.2.1 st'.2.2 →
      Pr{let b ← (fun y ↦ EvAcc A y.1.transcript) <$>
          (gameStrategy pick choice.logInvRate rest).runTrace (gameEnv plainBase choice) st'}[b] ≤
        R)
    (hTl : ∀ u, R ≤ Pr{let b ← Tl u}[b] + η') :
    Pr{let b ← (fun y ↦ EvAcc A y.1.transcript) <$>
        (gameStrategy pick choice.logInvRate (m :: rest)).runTrace (gameEnv plainBase choice)
          st}[b] ≤
      Pr{let b ← ($ᵗ (Fin (choice.n + 2) → E)) >>= fun u ↦
          if ((List.ofFn u).all fun x ↦ !inK x) = true then G (List.ofFn u) else Tl u}[b] +
        0 +
        Pr{let u ← $ᵗ (Fin (choice.n + 2) → E)}[¬((List.ofFn u).all fun x ↦ !inK x) = true] *
          η' + ENNReal.ofReal (plantErr N) := by
  rw [gameStrategy, map_runTrace_query]
  refine plant_step_proved hvalid st hs hinv _ _ (fun u ↦ ((List.ofFn u).all fun x ↦ !inK x) = true) _
    η' ?_
  rintro ⟨⟨z1, z2⟩, st'⟩ hw u ⟨h1, h2, hg, hpt, hs', hinv'⟩
  dsimp only at h1 h2 hg hpt hs' hinv'
  subst h1 h2
  constructor
  · intro hP
    simp only [hP, ↓reduceIte]
    rw [add_zero]
    refine (prEvent_mono_of_support _ _ _ fun y _ hy ↦ ?_).trans
      ((prEvent_map_const_le _ (A (List.ofFn u))).trans (hG _))
    have hy' : EvAcc A (⟨.plant, (List.ofFn u, List.ofFn u)⟩ :: y.1.transcript) := hy
    rw [evAcc_cons_plant, ite_eq_left hP] at hy'
    exact hy'
  · intro hP
    simp only [hP]
    rw [add_zero]
    refine (prEvent_mono_of_support _ _ _ fun y _ hy ↦ ?_).trans ((ih st' hs' hinv').trans (hTl u))
    have hy' : EvAcc A (⟨.plant, (List.ofFn u, List.ofFn u)⟩ :: y.1.transcript) := hy
    rw [evAcc_cons_plant, ite_eq_right hP] at hy'
    exact hy'

include hvalid hG in
/-- **The accepted point of the strategy against the ideal commitment**, from states of size `N`
with the invariant of the simulator, for an event `G` of the point that holds where `A` does. -/
theorem point_strategy_le :
    ∀ (masks : List (Vector K (2 ^ (choice.n + 2)))) (N : Nat) (st : GState choice.n),
      Sized3 N st.2.1 st.2.2 → SimInv st.2.1 st.2.2 →
      Pr{let b ← (fun y ↦ EvAcc A y.1.transcript) <$>
          (gameStrategy pick choice.logInvRate masks).runTrace (gameEnv plainBase choice) st}[b] ≤
        Pr{let b ← idealPoint (choice.n + 2) (masks.length - 1) >>= fun w ↦
            G (List.ofFn w)}[b] + pErr choice.n masks.length N
  | [], N, st, _, _ => by
    rw [gameStrategy, Rpm.Free.runTrace_pure, map_pure]
    exact (prEvent_pure_of_not id).le.trans zero_le
  | [m], N, st, hs, hinv => by
    refine (point_cons_le hvalid pick A G hG m [] st hs hinv (fun u ↦ G (List.ofFn u)) 0 0
      (fun st' _ _ ↦ ?_) fun u ↦ zero_le).trans (le_of_eq ?_)
    · rw [gameStrategy, Rpm.Free.runTrace_pure, map_pure]
      exact (prEvent_pure_of_not id).le
    · rw [show ([m].length - 1) = 0 from rfl, idealPoint]
      simp only [ite_self]
      show _ = _ + (_ + _ * 0)
      ring
  | m :: m' :: rest, N, st, hs, hinv => by
    refine (point_cons_le hvalid pick A G hG m (m' :: rest) st hs hinv
      (fun _ ↦ idealPoint (choice.n + 2) rest.length >>= fun w ↦ G (List.ofFn w)) _
      (pErr choice.n (m' :: rest).length (N + plantCost))
      (fun st' hs' hinv' ↦ point_strategy_le (m' :: rest) (N + plantCost) st' hs' hinv')
      fun u ↦ le_rfl).trans (le_of_eq ?_)
    rw [show (m :: m' :: rest).length - 1 = rest.length + 1 from rfl, idealPoint_succ_bind]
    show _ = _ + (_ + _ * _)
    ring

end Strategy

/-! ## The accepted point -/

/-- The errors of the `plant`s of the attempts, as a real number. -/
theorem pErr_attempts_le {n logInvRate : Nat} (hvalid : ZkValid n logInvRate) (N : Nat) :
    pErr n zkAttempts N ≤
      ENNReal.ofReal (plantErr N + 32 / 2 ^ 128 * plantErr (N + plantCost)) := by
  show ENNReal.ofReal (plantErr N) + _ * (ENNReal.ofReal (plantErr (N + plantCost)) + _ * 0) ≤ _
  rw [mul_zero, add_zero,
    ENNReal.ofReal_add (plantErr_nonneg _) (mul_nonneg (by positivity) (plantErr_nonneg _)),
    ENNReal.ofReal_mul (by positivity)]
  exact add_le_add le_rfl (mul_le_mul' (prEvent_refused_le hvalid) le_rfl)

set_option exponentiation.threshold 600 in
/-- **The accepted out-of-domain point against the ideal commitment.** Let `A` be a set of
points, for each layout, that the out-of-domain point of the ideal commitment meets with
probability at most `δ`. Then in the run of the strategy on any table, after the choice of a
distinguisher of at most `Q` calls, the history has an accepted answer to `plant` whose point is
in `A` with probability at most `δ` plus the freshness term. -/
theorem acceptedPoint_le_ideal {distinguisher : ZeroKnowledgeDistinguisher} {Q : Nat}
    (hD : distinguisher.CallsAtMost Q) (pick : (n : Nat) → Vector K (2 ^ n) → Pick n)
    (A : (n : Nat) → Nat → List E → Prop) (δ : ℝ≥0∞)
    (hA : ∀ (n logInvRate : Nat), ZkValid n logInvRate →
      Pr{let b ← idealPoint (n + 2) (zkAttempts - 1) >>= fun w ↦
          pure (A n logInvRate (List.ofFn w))}[b] ≤ δ) :
    Pr{let b ← choiceRun plainBase distinguisher (Common.SimState.init Common.KState320.zero, ∅) >>=
        runHas pick fun choice τ _ ↦
          ∃ z : List E × List E, (⟨.plant, z⟩ : (q : GMove choice.n) × q.Answer) ∈ τ ∧
            (z.2.all fun x ↦ !inK x) = true ∧ A choice.n choice.logInvRate z.1}[b] ≤
      δ + ENNReal.ofReal (freshError Q) := by
  by_cases hsmall : Q + 2 ^ 36 ≤ 2 ^ 191
  swap
  · have h1 : (1 : ℝ) ≤ freshError Q := by
      have hbig : (2 : ℝ) ^ 191 ≤ (Q : ℝ) + 2 ^ 36 := by exact_mod_cast (not_le.mp hsmall).le
      unfold freshError
      have := (one_le_div (by positivity : (0 : ℝ) < 2 ^ 191)).mpr hbig
      have h20 : (0 : ℝ) ≤ ((Q : ℝ) + 2 ^ 36) / 2 ^ 309 := by positivity
      linarith
    calc _ ≤ (1 : ℝ≥0∞) := prEvent_le_one _
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (freshError Q) := ENNReal.ofReal_le_ofReal h1
      _ ≤ δ + ENNReal.ofReal (freshError Q) := le_add_self
  · obtain ⟨tail, htail0, hβ0, hterms, htail⟩ := fresh_tail hsmall
    refine (choice_step hD _ (δ + ENNReal.ofReal (freshError Q - tail))
      fun c Q₁ Q₂ hQ hs hinv hcalls ↦ ?_).trans (le_of_eq ?_)
    · by_cases hvalid : ZkValid c.1.n c.1.logInvRate
      swap
      · rw [runHas, ite_eq_right hvalid]
        exact (prEvent_pure_of_not id).le.trans zero_le
      · rw [runHas, ite_eq_left hvalid]
        have h2 : ∀ l ∈ support (masksLaw (c.1.n + 2)),
            Pr{let b ← (fun y ↦ ∃ z : List E × List E,
                  (⟨.plant, z⟩ : (q : GMove c.1.n) × q.Answer) ∈ y.1.transcript ∧
                    (z.2.all fun x ↦ !inK x) = true ∧ A c.1.n c.1.logInvRate z.1) <$>
                (gameStrategy (pick c.1.n c.1.data) c.1.logInvRate l).runTrace
                  (gameEnv plainBase c.1) (GameState.start c.1.n, c.2)}[b] ≤
              δ + pErr c.1.n zkAttempts Q₁ := by
          intro l hl
          have hlen := length_of_mem_support_masksLaw hl
          have h := point_strategy_le hvalid (pick c.1.n c.1.data) (A c.1.n c.1.logInvRate)
            (fun z ↦ pure (A c.1.n c.1.logInvRate z)) (fun _ ↦ le_rfl) l Q₁
            (GameState.start c.1.n, c.2) hs hinv
          rw [hlen] at h
          have hA' : prEvent (idealPoint (c.1.n + 2) (zkAttempts - 1) >>= fun w ↦
              (pure (A c.1.n c.1.logInvRate (List.ofFn w)) : ProbComp Prop)) ≤ δ := by
            rw [bind_pure_comp]
            exact hA c.1.n c.1.logInvRate hvalid
          refine (prEvent_mono_of_support _ _ _ fun y hy hev ↦ ?_).trans
            (h.trans (add_le_add hA' le_rfl))
          exact evAcc_of_follows _ _ _ l _ _ (follows_of_mem_support_runTrace _ _ _ y hy) hev
        refine (prEvent_bind_le _ _ h2).trans ?_
        have hterms := hterms Q₁ Q₂ hQ
        have ha := announceErr_nonneg (Q₁ + zkAttempts * plantCost) Q₂
        have hb := invErr_nonneg (Q₁ + zkAttempts * plantCost + Q₂ + openCost) 1
        have hc := openErr_nonneg (Q₁ + zkAttempts * plantCost + Q₂ + openCost + 1)
        have hh := hitErr_nonneg Q₁ Q₂
        calc δ + pErr c.1.n zkAttempts Q₁
            ≤ δ + ENNReal.ofReal (plantErr Q₁ + 32 / 2 ^ 128 * plantErr (Q₁ + plantCost)) :=
              add_le_add le_rfl (pErr_attempts_le hvalid Q₁)
          _ ≤ δ + ENNReal.ofReal (freshError Q - tail + (Q₂ : ℝ) / 2 ^ 192) :=
              add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
          _ = δ + ENNReal.ofReal (freshError Q - tail) + ENNReal.ofReal ((Q₂ : ℝ) / 2 ^ 192) := by
              rw [ENNReal.ofReal_add hβ0 (by positivity)]
              ring
    · rw [← htail, add_assoc, ← ENNReal.ofReal_add hβ0 htail0, sub_add_cancel]

end LeanPcs.Zk

end
