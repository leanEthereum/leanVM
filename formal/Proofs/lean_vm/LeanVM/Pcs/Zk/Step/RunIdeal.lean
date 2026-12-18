module

public import LeanVM.Pcs.Zk.Step.RunIdealSample
public import LeanVM.Pcs.Zk.Step.RunIdealOpeningStep
public import LeanVM.Pcs.Zk.Step.RunIdealPlant

/-!
# The run against the ideal opening

`run_le_ideal`: in the Merkle-lazy run on the honest table, after the choice of a distinguisher
of at most `Q` calls, the history has a mismatch, or an opening all of whose completions are in a
set `B`, or a proof of work of the opening finds no nonce, with probability at most that of the
challenges of the ideal opening being in `B`, plus the freshness term and the term of the proofs
of work. It is assembled here from the steps of `RunIdealSteps.lean`:

* `evTail_of_follows`: on a history that the strategy follows, a mismatch or such an opening is
  an event of the answers in order (`EvTail`).
* `attempt_le`: after an accepted answer to `plant`, with no edge that holds the first round
  message (`Hit`), the opening is bad with probability at most that of the ideal challenges at
  the best point and batching challenge, from `announce_step`, `sample_step`, `opening_step`.
* `strategy_le`: the attempts in turn, each `plant` against a uniform point (`plant_step`), give
  the out-of-domain point of the ideal commitment (`idealPoint`).
* `runHas_le`: the masks drawn; an edge holds the first round message rarely (`hit_le`).
* `run_le_ideal`: the distinguisher's choice (`choice_step`), and the terms (`fresh_terms_le`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanVM.Prover (prodRound)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Events after draws -/

/-- An event computed after a draw is bounded by an event of the draw plus a bound that holds
outside it. -/
theorem prEvent_bind_le_bad {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop) (p : α → Prop)
    {ε : ℝ≥0∞} (h : ∀ a ∈ support mx, ¬p a → Pr{let b ← f a}[b] ≤ ε) :
    Pr{let b ← mx >>= f}[b] ≤ Pr{let a ← mx}[p a] + ε := by
  have h' := prEvent_bind_le_prEvent_add_of_support mx f p (fun b ↦ b) (ε := ε)
    (by simpa only [id_map'] using h)
  simpa only [id_map'] using h'

/-- An event that does not hold has probability zero. -/
theorem prEvent_pure_of_not {P : Prop} (h : ¬P) : Pr{let b ← (pure P : ProbComp Prop)}[b] = 0 := by
  have h0 := prEvent_eq_zero_of_forall_mem_support (pure P : ProbComp Prop) (fun b ↦ b)
    fun a ha ↦ by
      simp only [support_pure, Set.mem_singleton_iff] at ha
      subst ha
      exact h
  simpa only [id_map'] using h0

/-! ## Traces -/

section Trace

variable {Q σ α β : Type} {A : Q → Type}

/-- A step of a trace that satisfies a predicate satisfies every weaker one. -/
theorem trace_any_mono :
    ∀ (T : Rpm.Free.Trace Q A σ) {H H' : Rpm.Free.Transcript Q A → (q : Q) → σ → A q → σ → Prop}
      (_ : ∀ τ q s r s', H τ q s r s' → H' τ q s r s') (s : σ),
      Rpm.Free.Trace.Any H s T → Rpm.Free.Trace.Any H' s T
  | [], _, _, _, _, h => h.elim
  | x :: T, H, H', hH, s, h => by
    rw [Rpm.Free.Trace.any_cons_iff] at h ⊢
    rcases h with h | h
    · exact .inl (hH _ _ _ _ _ h)
    · exact .inr (trace_any_mono T (fun τ ↦ hH (⟨x.1, x.2.1⟩ :: τ)) _ h)

/-- A function of the run with its trace, after the first move. -/
theorem map_runTrace_query (env : (q : Q) → StateT σ ProbComp (A q)) (q : Q)
    (k : A q → Rpm.Free Q A α) (s : σ) (ev : Rpm.Free.Trace Q A σ × α → β) :
    ev <$> (Rpm.Free.query q k).runTrace env s =
      (env q).run s >>= fun z ↦
        (fun y ↦ ev (⟨q, z⟩ :: y.1, y.2)) <$> (k z.1).runTrace env z.2 := by
  rw [Rpm.Free.runTrace_query, map_bind]
  simp only [Functor.map_map]

end Trace

/-! ## The histories of the strategy -/

section Shape

variable {n : Nat} {data : Vector K (2 ^ n)} {B : Vector E n → List E → Level0Coins → Prop}

theorem evAtt_cons_some (z : List E) (o : E) (p : Vector E n) (v : E) (z' : List E)
    (τ : GHistory n) :
    EvAtt data B z (⟨.announce o, some (p, v, z')⟩ :: τ) =
      (v ≠ evalWords data p.toList ∨ z ≠ z' ∨ B p z' (coinsOf (iopPart τ))) := rfl

theorem evTail_cons_plant (z₁ z₂ : List E) (τ : GHistory n) :
    EvTail data B (⟨.plant, (z₁, z₂)⟩ :: τ) =
      ((z₁ ≠ z₂ ∨ z₁.length ≠ n + 2) ∨
        if (z₂.all fun x ↦ !inK x) = true then EvAtt data B z₁ τ else EvTail data B τ) := rfl

/-- A mismatch of a history after a refused answer to `plant` with one point of `n + 2`
coordinates is one of the history. -/
theorem mismatch_of_cons_refused {z : List E × List E} {τ : GHistory n}
    (hz : ¬(z.1 ≠ z.2 ∨ z.1.length ≠ n + 2)) (hacc : ¬(z.2.all fun x ↦ !inK x) = true)
    (h : Mismatch data (⟨.plant, z⟩ :: τ)) : Mismatch data τ := by
  rcases h with ⟨z₀, hz₀, hb⟩ | ⟨o, p, v, z', hmem, hv | ⟨z₀, hz₀, hacc₀, hne⟩⟩
  · rcases List.mem_cons.mp hz₀ with he | he
    · obtain rfl : z₀ = z := eq_of_heq (Sigma.mk.inj he).2
      exact absurd hb hz
    · exact .inl ⟨z₀, he, hb⟩
  · rcases List.mem_cons.mp hmem with he | he
    · exact nomatch (Sigma.mk.inj he).1
    · exact .inr ⟨o, p, v, z', he, .inl hv⟩
  · rcases List.mem_cons.mp hmem with he | he
    · exact nomatch (Sigma.mk.inj he).1
    · rcases List.mem_cons.mp hz₀ with he₀ | he₀
      · obtain rfl : z₀ = z := eq_of_heq (Sigma.mk.inj he₀).2
        exact absurd hacc₀ hacc
      · exact .inr ⟨o, p, v, z', he, .inr ⟨z₀, he₀, hacc₀, hne⟩⟩

/-- An opening of a history after an answer to `plant` is one of the history. -/
theorem opened_of_cons_plant {z : List E × List E} {τ : GHistory n}
    (h : Opened B (⟨.plant, z⟩ :: τ)) : Opened B τ := by
  obtain ⟨o, p, v, z', hmem, hall⟩ := h
  rcases List.mem_cons.mp hmem with he | he
  · exact nomatch (Sigma.mk.inj he).1
  · exact ⟨o, p, v, z', he, fun coins hw ↦ hall coins hw⟩

/-- The answer to `plant` in a history of one, an answer to `announce` and moves of the
script. -/
theorem plant_mem_attempt {z₀ z : List E × List E} {o : E}
    {r : Option (Vector E n × E × List E)} {hh : History}
    (h : (⟨.plant, z₀⟩ : (q : GMove n) × q.Answer) ∈
      (⟨.plant, z⟩ : (q : GMove n) × q.Answer) :: ⟨.announce o, r⟩ :: liftHistory hh) :
    z₀ = z := by
  rcases List.mem_cons.mp h with he | he
  · exact eq_of_heq (Sigma.mk.inj he).2
  · rcases List.mem_cons.mp he with he | he
    · exact nomatch (Sigma.mk.inj he).1
    · obtain ⟨y, -, hy⟩ := List.mem_map.mp he
      exact nomatch (Sigma.mk.inj hy).1

/-- The answer to `announce` in such a history. -/
theorem announce_mem_attempt {z : List E × List E} {o o' : E} {x : Vector E n × E × List E}
    {r : Option (Vector E n × E × List E)} {hh : History}
    (h : (⟨.announce o', some x⟩ : (q : GMove n) × q.Answer) ∈
      (⟨.plant, z⟩ : (q : GMove n) × q.Answer) :: ⟨.announce o, r⟩ :: liftHistory hh) :
    r = some x := by
  rcases List.mem_cons.mp h with he | he
  · exact nomatch (Sigma.mk.inj he).1
  · rcases List.mem_cons.mp he with he | he
    · exact (eq_of_heq (Sigma.mk.inj he).2).symm
    · obtain ⟨y, -, hy⟩ := List.mem_map.mp he
      exact nomatch (Sigma.mk.inj hy).1

/-- **A mismatch or an opening in `B`, after an accepted answer to `plant`**, on a history that
the attempt's moves follow, is a bad opening (`EvAtt`). -/
theorem evAtt_of_follows (pick : Pick n) (logInvRate : Nat) (m : Vector K (2 ^ (n + 2)))
    (z : List E × List E) (hz : ¬(z.1 ≠ z.2 ∨ z.1.length ≠ n + 2)) (τ : GHistory n) (a : Unit)
    (hf : (attemptMoves pick logInvRate m z.1).Follows τ a)
    (h : Mismatch data (⟨.plant, z⟩ :: τ) ∨ Opened B (⟨.plant, z⟩ :: τ)) :
    EvAtt data B z.1 τ := by
  rw [attemptMoves] at hf
  cases τ with
  | nil => exact absurd hf Rpm.Free.not_follows_query_nil
  | cons y τ'' =>
    obtain ⟨r, rfl, hr⟩ := Rpm.Free.after_query_cons_iff.mp hf
    have hlift : ∃ hh : History, τ'' = liftHistory hh := by
      rcases r with _ | ⟨p, v, z'⟩
      · rw [openingMoves] at hr
        obtain ⟨rfl, -⟩ := Rpm.Free.follows_pure_iff.mp hr
        exact ⟨[], rfl⟩
      · rw [openingMoves] at hr
        obtain ⟨hh, rfl, -⟩ := (follows_iopMoves_iff _ _ _).mp hr
        exact ⟨hh, rfl⟩
    obtain ⟨hh, rfl⟩ := hlift
    rcases h with (⟨z₀, hz₀, hb⟩ | ⟨o, p', v', z'', hmem, hv | ⟨z₀, hz₀, hacc₀, hne⟩⟩) |
      ⟨o, p', v', z'', hmem, hall⟩
    · obtain rfl := plant_mem_attempt hz₀
      exact absurd hb hz
    · obtain rfl := announce_mem_attempt hmem
      exact .inl hv
    · obtain rfl := announce_mem_attempt hmem
      obtain rfl := plant_mem_attempt hz₀
      exact .inr (.inl hne)
    · obtain rfl := announce_mem_attempt hmem
      exact .inr (.inr (hall _ (within_coinsOf _)))

/-- **A mismatch or an opening in `B`**, on a history that the strategy follows, is a bad
history of the strategy (`EvTail`). -/
theorem evTail_of_follows (pick : Pick n) (logInvRate : Nat) :
    ∀ (masks : List (Vector K (2 ^ (n + 2)))) (τ : GHistory n) (a : Unit),
      (gameStrategy pick logInvRate masks).Follows τ a → Mismatch data τ ∨ Opened B τ →
        EvTail data B τ
  | [], τ, a, hf, h => by
    rw [gameStrategy] at hf
    obtain ⟨rfl, -⟩ := Rpm.Free.follows_pure_iff.mp hf
    rcases h with (⟨z, hz, -⟩ | ⟨o, p, v, z', hmem, -⟩) | ⟨o, p, v, z', hmem, -⟩
    · exact absurd hz List.not_mem_nil
    · exact absurd hmem List.not_mem_nil
    · exact absurd hmem List.not_mem_nil
  | m :: rest, τ, a, hf, h => by
    rw [gameStrategy] at hf
    cases τ with
    | nil => exact absurd hf Rpm.Free.not_follows_query_nil
    | cons y τ' =>
      obtain ⟨z, rfl, hz⟩ := Rpm.Free.after_query_cons_iff.mp hf
      obtain ⟨z₁, z₂⟩ := z
      rw [evTail_cons_plant]
      by_cases hbad : z₁ ≠ z₂ ∨ z₁.length ≠ n + 2
      · exact .inl hbad
      · refine .inr ?_
        by_cases hacc : (z₂.all fun x ↦ !inK x) = true
        · rw [ite_eq_left hacc]
          have hz' : (attemptMoves pick logInvRate m z₁).Follows τ' a := by
            simp only [hacc, ↓reduceIte] at hz
            exact hz
          exact evAtt_of_follows pick logInvRate m (z₁, z₂) hbad τ' a hz' h
        · rw [ite_eq_right hacc]
          have hz' : (gameStrategy pick logInvRate rest).Follows τ' a := by
            simp only [hacc, Bool.false_eq_true, ↓reduceIte] at hz
            exact hz
          exact evTail_of_follows pick logInvRate rest τ' a hz'
            (h.imp (mismatch_of_cons_refused hbad hacc) opened_of_cons_plant)

/-- The history of an accepted answer to `plant` with one point of `n + 2` coordinates and an
answer to `announce` that claims the data's value and gives the point again has no mismatch. -/
theorem not_mismatch_attempt (z : List E) (hz : z.length = n + 2) (o : E) (p : Vector E n) :
    ¬Mismatch data [⟨.plant, (z, z)⟩, ⟨.announce o, some (p, evalWords data p.toList, z)⟩] := by
  have hl : ([] : GHistory n) = liftHistory [] := rfl
  rw [hl]
  rintro (⟨z₀, hz₀, hb⟩ | ⟨o', p', v', z'', hmem, hv | ⟨z₀, hz₀, -, hne⟩⟩)
  · obtain rfl := plant_mem_attempt hz₀
    rcases hb with hb | hb
    · exact hb rfl
    · exact hb hz
  · have e := announce_mem_attempt hmem
    injection e with e
    injection e with e1 e
    injection e with e2 e3
    subst e1 e2
    exact hv rfl
  · have e := announce_mem_attempt hmem
    injection e with e
    injection e with e1 e
    injection e with e2 e3
    obtain rfl := plant_mem_attempt hz₀
    exact hne e3

end Shape

/-! ## One attempt -/

/-- **The error of an attempt** from states of size `N`, for a distinguisher that chooses its
point in at most `Q₂` calls: the terms of `announce_step`, `sample_step` and `opening_step`. -/
noncomputable def attErr (N Q₂ : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal (announceErr N Q₂) + (ENNReal.ofReal (invErr (N + Q₂ + openCost) 1) +
    (ENNReal.ofReal (openErr (N + Q₂ + openCost + 1)) + ENNReal.ofReal grindError))

section Attempt

variable {choice : ZeroKnowledgeChoice} (hvalid : ZkValid choice.n choice.logInvRate)
  (B : Vector E choice.n → List E → Level0Coins → Prop) (G : List E → ProbComp Prop)
  {Nmax Q₂ : Nat}
  (hcalls : ∀ commitment,
    Common.QueryCostAtMost (lazyOps.lift (choice.choosePoint commitment)) callCost Q₂)
  (hmax : ∀ (z : List E) (p : Vector E choice.n) (ε : E), Zk.hides p = true →
    Pr{let b ← idealCoins choice.logInvRate B p z ε}[b] ≤ Pr{let b ← G z}[b])

include hvalid hcalls hmax in
/-- **One attempt against the ideal challenges.** After an accepted answer to `plant` of the
point `z`, from states of size `Nmax` with the invariant of the simulator that hold `z`, the
opening is bad (`EvAtt`) or a proof of work finds no nonce, and no edge holds the first round
message at the first challenge, with probability at most that of `G z`, which bounds the ideal
challenges at `z` for every point that hides the data and every batching challenge, plus
`attErr`. -/
theorem attempt_le (m : Vector K (2 ^ (choice.n + 2)))
    (rest : List (Vector K (2 ^ (choice.n + 2)))) (z : List E)
    (hacc : (z.all fun x ↦ !inK x) = true) (st : GState choice.n)
    (hs : Sized3 Nmax st.2.1 st.2.2) (hinv : SimInv st.2.1 st.2.2)
    (hz : PointAt choice.n choice.logInvRate st.2.1
      (plantedRoot choice.n choice.logInvRate st.1.levels) z)
    (hfail : st.1.driver.failed = false) :
    Pr{let b ← (fun y ↦ (EvAtt choice.data B z y.1.transcript ∨
          (Rpm.Free.Trace.finalState st y.1).1.driver.failed = true) ∧
          ¬Rpm.Free.Trace.Any (fun τ ↦ Hit choice.data (m :: rest) (⟨.plant, (z, z)⟩ :: τ)) st
            y.1) <$>
        (attemptMoves (realPick choice.n choice.data) choice.logInvRate m z).runTrace
          (gameEnv plainBase choice) st}[b] ≤
      Pr{let b ← G z}[b] + attErr Nmax Q₂ := by
  rw [attemptMoves, map_runTrace_query]
  refine (prEvent_bind_le_bad _ _
    (fun w ↦ ¬AnnouncePost choice Nmax Q₂ st z
      (evalWords ((realPick choice.n choice.data).committed m) z) w)
    (ε := Pr{let b ← G z}[b] + (ENNReal.ofReal (invErr (Nmax + Q₂ + openCost) 1) +
      (ENNReal.ofReal (openErr (Nmax + Q₂ + openCost + 1)) + ENNReal.ofReal grindError)))
    fun w hw hpost ↦ ?_).trans ?_
  · obtain ⟨r, st'⟩ := w
    obtain ⟨hs', hinv', hw1⟩ := not_not.mp hpost
    rcases r with _ | ⟨p, v, z'⟩
    · -- the point does not hide the data: no opening
      have hd : st'.1.driver = st.1.driver := hw1
      refine le_trans (le_of_eq ?_) zero_le
      show Pr{let b ← (fun y ↦ _) <$> (Rpm.Free.pure ()).runTrace (gameEnv plainBase choice) st'}[b]
        = 0
      rw [Rpm.Free.runTrace_pure, map_pure]
      refine prEvent_pure_of_not ?_
      rintro ⟨hev | hev, -⟩
      · exact hev
      · have hev' : st'.1.driver.failed = true := hev
        rw [hd, hfail] at hev'
        exact absurd hev' (by simp)
    · -- the opening
      obtain ⟨rfl, hhide, rfl, seed, hdrv, hseed⟩ := hw1
      obtain ⟨R, hR⟩ := tableMoves_eq_query (zkLevels choice.n choice.logInvRate) (choice.n + 2)
        choice.logInvRate (Zk.point p).toList z'
        ((realPick choice.n choice.data).opened m z' p (evalWords choice.data p.toList))
      have hmoves : openingMoves (realPick choice.n choice.data) choice.logInvRate m
          (some (p, evalWords choice.data p.toList, z')) =
            .query (.iop .sample) fun ε ↦ iopMoves (R ε) := by
        rw [openingMoves, hR, iopMoves]
      dsimp only
      rw [hmoves, map_runTrace_query]
      refine (prEvent_bind_le_bad _ _
        (fun w2 ↦ ¬SamplePost choice (Nmax + Q₂ + openCost) st' w2)
        (ε := Pr{let b ← G z'}[b] + ENNReal.ofReal (openErr (Nmax + Q₂ + openCost + 1)) +
          ENNReal.ofReal grindError)
        fun w2 hw2 hpost2 ↦ ?_).trans ?_
      · obtain ⟨ε, st2⟩ := w2
        obtain ⟨state, hε, hε0, hg2, hs2, hinv2, hfreshImp⟩ := not_not.mp hpost2
        dsimp only at hε hε0 hg2 hs2 hinv2 hfreshImp
        by_cases hhit : ∃ e ∈ st2.2.1.edges, headOf e.1 = (prodRound (level0Fold ε
            (Zk.point p).toList z' ((realPick choice.n choice.data).opened m z' p
              (evalWords choice.data p.toList)) [])).headD 0
        · -- an edge holds the first round message: the event does not hold
          obtain ⟨e, he, hhead⟩ := hhit
          refine le_trans (le_of_eq ?_) zero_le
          refine prEvent_eq_zero_of_forall_not _ _ fun y hy ↦ hy.2 ?_
          refine .inr (.inl ⟨ε, rfl, e, he, rfl, not_mismatch_attempt z' hz.1 _ p, hε0, ?_⟩)
          refine (firstCoeff_cons_plant choice.data m rest (z', z') _ ε).trans
            ((ite_eq_left hacc).trans ?_)
          rw [hhead]
          rfl
        · -- a fresh start
          have hfresh := hfreshImp _ fun e he h ↦ hhit ⟨e, he, h⟩
          have hd2 : st2.1.driver = sampledDriver
              (openDriver choice.n choice.logInvRate st.1.levels
                ⟨plantedRoot choice.n choice.logInvRate st.1.levels,
                  evalWords ((realPick choice.n choice.data).committed m) z'⟩ p
                (evalWords choice.data p.toList) z' seed) ε state := by
            rw [hg2, hdrv]
          refine (prEvent_mono_of_support _ _ _ fun y _ hy ↦ ?_).trans
            ((opening_step_proved hvalid st2 _ _ p _ z' seed state ε _ R hR hz.1 hd2 hs2 hfresh
              B).trans (add_le_add (add_le_add (hmax z' p ε hhide) le_rfl) le_rfl))
          obtain ⟨hev, -⟩ := hy
          have hev' : (evalWords choice.data p.toList ≠ evalWords choice.data p.toList ∨
              z' ≠ z' ∨ B p z' (coinsOf (⟨.sample, ε⟩ :: iopPart y.1.transcript))) ∨
              (Rpm.Free.Trace.finalState st2 y.1).1.driver.failed = true := hev
          rcases hev' with (h | h | h) | h
          · exact absurd rfl h
          · exact absurd rfl h
          · exact .inl h
          · exact .inr h
      · refine (add_le_add (sample_step_proved st' _ _ p _ z' seed hdrv hseed hs' hinv') le_rfl).trans
          (le_of_eq ?_)
        ring
  · refine (add_le_add (announce_step_proved hvalid st z _ hs hinv hz hcalls) le_rfl).trans (le_of_eq ?_)
    rw [attErr]
    ring

end Attempt

/-! ## The attempts in turn -/

/-- **The bad runs of the strategy** from the state `st`: the history is bad (`EvTail`) or a
proof of work finds no nonce, and no edge holds the first round message that the masks give at
the opening's first challenge. -/
def RunBad {choice : ZeroKnowledgeChoice} (B : Vector E choice.n → List E → Level0Coins → Prop)
    (masks : List (Vector K (2 ^ (choice.n + 2)))) (st : GState choice.n)
    (y : Rpm.Free.Trace (GMove choice.n) GMove.Answer (GState choice.n) × Unit) : Prop :=
  (EvTail choice.data B y.1.transcript ∨
      (Rpm.Free.Trace.finalState st y.1).1.driver.failed = true) ∧
    ¬Rpm.Free.Trace.Any (Hit choice.data masks) st y.1

/-- An edge that holds the first round message of the next masks, after a refused answer to
`plant` with one point of `n + 2` coordinates, holds that of the masks. -/
theorem hit_cons_refused {n : Nat} {data : Vector K (2 ^ n)} (m : Vector K (2 ^ (n + 2)))
    (rest : List (Vector K (2 ^ (n + 2)))) (z : List E) (hz : z.length = n + 2)
    (hacc : ¬(z.all fun x ↦ !inK x) = true) (τ : GHistory n) (q : GMove n) (s : GState n)
    (r : q.Answer) (s' : GState n) (h : Hit data rest τ q s r s') :
    Hit data (m :: rest) (⟨.plant, (z, z)⟩ :: τ) q s r s' := by
  obtain ⟨ε, hε, e, he, hq, hmm, h0, hfc⟩ := h
  refine ⟨ε, hε, e, he, hq, fun hm ↦ hmm (mismatch_of_cons_refused ?_ hacc hm), h0, ?_⟩
  · rintro (h | h)
    · exact h rfl
    · exact h hz
  · exact (firstCoeff_cons_plant data m rest (z, z) τ ε).trans ((ite_eq_right hacc).trans hfc)

/-- **The errors of the attempts' `plant`s**, `k` attempts from states of size `N`: that of the
first, and those of the next ones as often as a uniform point is refused. -/
noncomputable def pErr (n : Nat) : Nat → Nat → ℝ≥0∞
  | 0, _ => 0
  | k + 1, N => ENNReal.ofReal (plantErr N) +
      Pr{let u ← $ᵗ (Fin (n + 2) → E)}[¬((List.ofFn u).all fun x ↦ !inK x) = true] *
        pErr n k (N + plantCost)

/-- The out-of-domain point of the ideal commitment with one attempt more, then an event. -/
theorem idealPoint_succ_bind (m k : Nat) (g : (Fin m → E) → ProbComp Prop) :
    idealPoint m (k + 1) >>= g =
      ($ᵗ (Fin m → E)) >>= fun w ↦
        if ((List.ofFn w).all fun x ↦ !inK x) = true then g w else idealPoint m k >>= g := by
  rw [idealPoint, bind_assoc]
  refine bind_congr fun w ↦ ?_
  split_ifs
  · rw [pure_bind]
  · rfl

section Strategy

variable {choice : ZeroKnowledgeChoice} (hvalid : ZkValid choice.n choice.logInvRate)
  (B : Vector E choice.n → List E → Level0Coins → Prop) (G : List E → ProbComp Prop)
  {Nmax Q₂ : Nat}
  (hcalls : ∀ commitment,
    Common.QueryCostAtMost (lazyOps.lift (choice.choosePoint commitment)) callCost Q₂)
  (hmax : ∀ (z : List E) (p : Vector E choice.n) (ε : E), Zk.hides p = true →
    Pr{let b ← idealCoins choice.logInvRate B p z ε}[b] ≤ Pr{let b ← G z}[b])

/-- The strategy with no masks left has no bad run. -/
theorem strategy_nil (st : GState choice.n) (hfail : st.1.driver.failed = false) :
    Pr{let b ← RunBad B [] st <$>
        (gameStrategy (realPick choice.n choice.data) choice.logInvRate []).runTrace
          (gameEnv plainBase choice) st}[b] = 0 := by
  rw [gameStrategy, Rpm.Free.runTrace_pure, map_pure]
  refine prEvent_pure_of_not ?_
  rintro ⟨hev | hev, -⟩
  · exact hev
  · have hev' : st.1.driver.failed = true := hev
    rw [hfail] at hev'
    exact absurd hev' (by simp)

include hvalid hcalls hmax in
/-- **One attempt more.** If the bad runs of the strategy on the next masks have probability at
most `R`, from the states that `plant` leaves, and `R` is at most the event `Tl u` with the
attempt's error and `η'`, then the bad runs on the masks have probability at most that of `G` at
an accepted uniform point and `Tl` at a refused one, with the attempt's error, `η'` as often as a
uniform point is refused, and the error of `plant`. -/
theorem strategy_cons_le (m : Vector K (2 ^ (choice.n + 2)))
    (rest : List (Vector K (2 ^ (choice.n + 2)))) {N : Nat} (st : GState choice.n)
    (hN : N + plantCost ≤ Nmax) (hs : Sized3 N st.2.1 st.2.2) (hinv : SimInv st.2.1 st.2.2)
    (hfail : st.1.driver.failed = false) (Tl : (Fin (choice.n + 2) → E) → ProbComp Prop)
    (R η' : ℝ≥0∞)
    (ih : ∀ st' : GState choice.n, Sized3 (N + plantCost) st'.2.1 st'.2.2 →
      SimInv st'.2.1 st'.2.2 → st'.1.driver.failed = false →
      Pr{let b ← RunBad B rest st' <$>
          (gameStrategy (realPick choice.n choice.data) choice.logInvRate rest).runTrace
            (gameEnv plainBase choice) st'}[b] ≤ R)
    (hTl : ∀ u, R ≤ Pr{let b ← Tl u}[b] + attErr Nmax Q₂ + η') :
    Pr{let b ← RunBad B (m :: rest) st <$>
        (gameStrategy (realPick choice.n choice.data) choice.logInvRate (m :: rest)).runTrace
          (gameEnv plainBase choice) st}[b] ≤
      Pr{let b ← ($ᵗ (Fin (choice.n + 2) → E)) >>= fun u ↦
          if ((List.ofFn u).all fun x ↦ !inK x) = true then G (List.ofFn u) else Tl u}[b] +
        attErr Nmax Q₂ +
        Pr{let u ← $ᵗ (Fin (choice.n + 2) → E)}[¬((List.ofFn u).all fun x ↦ !inK x) = true] *
          η' + ENNReal.ofReal (plantErr N) := by
  rw [gameStrategy, map_runTrace_query]
  refine plant_step_proved hvalid st hs hinv _ _ (fun u ↦ ((List.ofFn u).all fun x ↦ !inK x) = true) _
    η' ?_
  rintro ⟨⟨z1, z2⟩, st'⟩ hw u ⟨h1, h2, hg, hpt, hs', hinv'⟩
  dsimp only at h1 h2 hg hpt hs' hinv'
  subst h1 h2
  have hfail' : st'.1.driver.failed = false := by
    have hd : st'.1.driver = st.1.driver := by rw [hg]
    rw [hd]
    exact hfail
  constructor
  · intro hP
    simp only [hP, ↓reduceIte]
    refine (prEvent_mono_of_support _ _ _ fun y _ hy ↦ ?_).trans
      (attempt_le hvalid B G hcalls hmax m rest (List.ofFn u) hP st' (hs'.mono hN) hinv' hpt
        hfail')
    obtain ⟨hev, hnh⟩ := hy
    have hev' : EvTail choice.data B (⟨.plant, (List.ofFn u, List.ofFn u)⟩ :: y.1.transcript) ∨
        (Rpm.Free.Trace.finalState st' y.1).1.driver.failed = true := hev
    rw [evTail_cons_plant, ite_eq_left hP] at hev'
    refine ⟨?_, fun h ↦ hnh (.inr h)⟩
    rcases hev' with ((h | h) | h) | h
    · exact absurd rfl h
    · exact absurd List.length_ofFn h
    · exact .inl h
    · exact .inr h
  · intro hP
    simp only [hP]
    refine (prEvent_mono_of_support _ _ _ fun y _ hy ↦ ?_).trans
      ((ih st' hs' hinv' hfail').trans (hTl u))
    obtain ⟨hev, hnh⟩ := hy
    have hev' : EvTail choice.data B (⟨.plant, (List.ofFn u, List.ofFn u)⟩ :: y.1.transcript) ∨
        (Rpm.Free.Trace.finalState st' y.1).1.driver.failed = true := hev
    rw [evTail_cons_plant, ite_eq_right hP] at hev'
    refine ⟨?_, fun h ↦ hnh (.inr (trace_any_mono y.1
      (hit_cons_refused m rest (List.ofFn u) List.length_ofFn hP) st' h))⟩
    rcases hev' with ((h | h) | h) | h
    · exact absurd rfl h
    · exact absurd List.length_ofFn h
    · exact .inl h
    · exact .inr h

include hvalid hcalls hmax in
/-- **The strategy against the ideal commitment.** From states of size `N` with the invariant of
the simulator, the bad runs of the strategy on masks (`RunBad`) have probability at most that of
`G` at the out-of-domain point of the ideal commitment with as many attempts, plus the error of
an attempt and those of the attempts' `plant`s. -/
theorem strategy_le :
    ∀ (masks : List (Vector K (2 ^ (choice.n + 2)))) (N : Nat) (st : GState choice.n),
      N + masks.length * plantCost ≤ Nmax → Sized3 N st.2.1 st.2.2 → SimInv st.2.1 st.2.2 →
      st.1.driver.failed = false →
      Pr{let b ← RunBad B masks st <$>
          (gameStrategy (realPick choice.n choice.data) choice.logInvRate masks).runTrace
            (gameEnv plainBase choice) st}[b] ≤
        Pr{let b ← idealPoint (choice.n + 2) (masks.length - 1) >>= fun w ↦ G (List.ofFn w)}[b] +
          attErr Nmax Q₂ + pErr choice.n masks.length N
  | [], N, st, _, _, _, hfail => (strategy_nil B st hfail).le.trans zero_le
  | [m], N, st, hN, hs, hinv, hfail => by
    have hN' : N + plantCost ≤ Nmax := by simpa using hN
    refine (strategy_cons_le hvalid B G hcalls hmax m [] st hN' hs hinv hfail
      (fun u ↦ G (List.ofFn u)) 0 0 (fun st' _ _ hfail' ↦ (strategy_nil B st' hfail').le)
      fun u ↦ zero_le).trans (le_of_eq ?_)
    rw [show ([m].length - 1) = 0 from rfl, idealPoint]
    simp only [ite_self]
    show _ = _ + _ + (_ + _ * 0)
    ring
  | m :: m' :: rest, N, st, hN, hs, hinv, hfail => by
    have hN1 : N + plantCost ≤ Nmax := by
      simp only [List.length_cons, Nat.add_mul, one_mul] at hN
      omega
    have hN2 : N + plantCost + (m' :: rest).length * plantCost ≤ Nmax := by
      simp only [List.length_cons, Nat.add_mul, one_mul] at hN ⊢
      omega
    refine (strategy_cons_le hvalid B G hcalls hmax m (m' :: rest) st hN1 hs hinv hfail
      (fun _ ↦ idealPoint (choice.n + 2) rest.length >>= fun w ↦ G (List.ofFn w)) _
      (pErr choice.n (m' :: rest).length (N + plantCost))
      (fun st' hs' hinv' hfail' ↦
        strategy_le (m' :: rest) (N + plantCost) st' hN2 hs' hinv' hfail')
      fun u ↦ le_rfl).trans (le_of_eq ?_)
    rw [show (m :: m' :: rest).length - 1 = rest.length + 1 from rfl, idealPoint_succ_bind]
    show _ = _ + _ + (_ + _ * _)
    ring

end Strategy

/-! ## The masks drawn -/

/-- A pointwise split of an event computed after a draw into two survives the draw. -/
theorem prEvent_bind_le_add2 {α : Type} (mx : ProbComp α) (f g k : α → ProbComp Prop)
    (h : ∀ a, Pr{let b ← f a}[b] ≤ Pr{let b ← g a}[b] + Pr{let b ← k a}[b]) :
    Pr{let b ← mx >>= f}[b] ≤ Pr{let b ← mx >>= g}[b] + Pr{let b ← mx >>= k}[b] := by
  have h' := prEvent_bind_le_add_of_forall_le mx f g k (fun b ↦ b) (fun b ↦ b) (fun b ↦ b)
    (by simpa only [id_map'] using h)
  simpa only [id_map'] using h'

/-- **The run after the distinguisher's choice against the ideal commitment.** On an admitted
layout, from states of size `Q₁` with the invariant of the simulator, for a distinguisher that
chooses its point in at most `Q₂` calls, the run of the strategy of the honest table has a
mismatch, an opening all of whose completions are in `B`, or a failed proof of work, with
probability at most that of `G` at the out-of-domain point of the ideal commitment, plus the
errors of an attempt, of the attempts' `plant`s, and of an edge that holds the first round
message. -/
theorem runHas_le (B : (n : Nat) → Nat → Vector E n → List E → Level0Coins → Prop)
    (c : ZeroKnowledgeChoice × (RomSim × RomCache)) (hvalid : ZkValid c.1.n c.1.logInvRate)
    (G : List E → ProbComp Prop) {Q₁ Q₂ : Nat}
    (hcalls : ∀ commitment,
      Common.QueryCostAtMost (lazyOps.lift (c.1.choosePoint commitment)) callCost Q₂)
    (hmax : ∀ (z : List E) (p : Vector E c.1.n) (ε : E), Zk.hides p = true →
      Pr{let b ← idealCoins c.1.logInvRate (B c.1.n c.1.logInvRate) p z ε}[b] ≤
        Pr{let b ← G z}[b])
    (hs : Sized3 Q₁ c.2.1 c.2.2) (hinv : SimInv c.2.1 c.2.2) :
    Pr{let b ← runHas realPick (fun choice τ g ↦
        Mismatch choice.data τ ∨ Opened (B choice.n choice.logInvRate) τ ∨
          g.driver.failed = true) c}[b] ≤
      Pr{let b ← idealPoint (c.1.n + 2) (zkAttempts - 1) >>= fun w ↦ G (List.ofFn w)}[b] +
        attErr (Q₁ + zkAttempts * plantCost) Q₂ + pErr c.1.n zkAttempts Q₁ +
        ENNReal.ofReal (hitErr Q₁ Q₂) := by
  rw [runHas, ite_eq_left hvalid]
  have key : ∀ l : List (Vector K (2 ^ (c.1.n + 2))),
      Pr{let b ← (fun y ↦ Mismatch c.1.data y.1.transcript ∨
          Opened (B c.1.n c.1.logInvRate) y.1.transcript ∨
            (Rpm.Free.Trace.finalState (GameState.start c.1.n, c.2) y.1).1.driver.failed = true) <$>
        (gameStrategy (realPick c.1.n c.1.data) c.1.logInvRate l).runTrace
          (gameEnv plainBase c.1) (GameState.start c.1.n, c.2)}[b] ≤
      Pr{let b ← (fun y ↦ Rpm.Free.Trace.Any (Hit c.1.data l) (GameState.start c.1.n, c.2) y.1) <$>
        (gameStrategy (realPick c.1.n c.1.data) c.1.logInvRate l).runTrace
          (gameEnv plainBase c.1) (GameState.start c.1.n, c.2)}[b] +
      Pr{let b ← RunBad (B c.1.n c.1.logInvRate) l (GameState.start c.1.n, c.2) <$>
        (gameStrategy (realPick c.1.n c.1.data) c.1.logInvRate l).runTrace
          (gameEnv plainBase c.1) (GameState.start c.1.n, c.2)}[b] := by
    intro l
    refine (prEvent_mono_of_support _ _
      (fun y ↦ Rpm.Free.Trace.Any (Hit c.1.data l) (GameState.start c.1.n, c.2) y.1 ∨
        RunBad (B c.1.n c.1.logInvRate) l (GameState.start c.1.n, c.2) y)
      fun y hy hev ↦ ?_).trans (prEvent_or_le _ _ _)
    by_cases hh : Rpm.Free.Trace.Any (Hit c.1.data l) (GameState.start c.1.n, c.2) y.1
    · exact .inl hh
    · refine .inr ⟨?_, hh⟩
      have hf := follows_of_mem_support_runTrace _ _ _ y hy
      rcases hev with h | h | h
      · exact .inl (evTail_of_follows _ _ l _ _ hf (.inl h))
      · exact .inl (evTail_of_follows _ _ l _ _ hf (.inr h))
      · exact .inr h
  refine (prEvent_bind_le_add2 _ _ _ _ key).trans ?_
  have h1 := hit_le_proved hvalid c.2.1 c.2.2 hs hcalls
  have h2 :
      Pr{let b ← masksLaw (c.1.n + 2) >>= fun l ↦
            RunBad (B c.1.n c.1.logInvRate) l (GameState.start c.1.n, c.2) <$>
              (gameStrategy (realPick c.1.n c.1.data) c.1.logInvRate l).runTrace
                (gameEnv plainBase c.1) (GameState.start c.1.n, c.2)}[b] ≤
        Pr{let b ← idealPoint (c.1.n + 2) (zkAttempts - 1) >>= fun w ↦ G (List.ofFn w)}[b] +
          attErr (Q₁ + zkAttempts * plantCost) Q₂ + pErr c.1.n zkAttempts Q₁ := by
    refine prEvent_bind_le _ _ fun l hl ↦ ?_
    have hlen := length_of_mem_support_masksLaw hl
    have h := strategy_le hvalid (B c.1.n c.1.logInvRate) G hcalls hmax l Q₁
      (GameState.start c.1.n, c.2) (by rw [hlen]) hs hinv rfl
    rw [hlen] at h
    exact h
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  ring

/-! ## The terms -/

theorem invErr_nonneg (N M : Nat) : 0 ≤ invErr N M := by unfold invErr; positivity

theorem plantErr_nonneg (N : Nat) : 0 ≤ plantErr N :=
  add_nonneg (by positivity) (invErr_nonneg _ _)

theorem announceErr_nonneg (N Q₂ : Nat) : 0 ≤ announceErr N Q₂ :=
  add_nonneg (by positivity) (invErr_nonneg _ _)

theorem hitErr_nonneg (N Q₂ : Nat) : 0 ≤ hitErr N Q₂ := by unfold hitErr; positivity

theorem openErr_nonneg (N : Nat) : 0 ≤ openErr N := by unfold openErr; positivity

/-- **A uniform point is refused**, a coordinate in `K`, with probability at most `32 / 2^128`
on an admitted layout. -/
theorem prEvent_refused_le {n logInvRate : Nat} (hvalid : ZkValid n logInvRate) :
    Pr{let u ← $ᵗ (Fin (n + 2) → E)}[¬((List.ofFn u).all fun x ↦ !inK x) = true] ≤
      ENNReal.ofReal (32 / 2 ^ 128) := by
  refine (prEvent_mono _ _ _ fun u hu ↦ ?_).trans
    ((prEvent_uniform_exists_inK_le (n + 2)).trans (ENNReal.ofReal_le_ofReal ?_))
  · by_contra hne
    refine hu (List.all_eq_true.mpr fun x hx ↦ ?_)
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hx
    have hf : inK (u i) = false := Bool.eq_false_iff.mpr fun h ↦ hne ⟨i, h⟩
    rw [hf]
    rfl
  · obtain ⟨⟨-, hmax, -, -⟩, -⟩ := hvalid
    dsimp only at hmax
    unfold LeanPcs.maxVariables at hmax
    have h32 : ((n + 2 : ℕ) : ℝ) ≤ 32 := by exact_mod_cast hmax
    exact div_le_div_of_nonneg_right h32 (by positivity)

set_option exponentiation.threshold 600 in
/-- The terms of the steps are within the freshness term, as an inequality of real numbers. -/
theorem fresh_terms_real (q q₁ q₂ : ℝ) (h₁ : 0 ≤ q₁) (h₂ : 0 ≤ q₂) (hq : q₁ + q₂ ≤ q)
    (hs : q + 2 ^ 40 ≤ 2 ^ 191) :
    (q₁ + q₂ + 2 ^ 34) / 2 ^ 192 +
      (q₂ * 32 / 2 ^ 600 + ((q₂ + 2 ^ 10) / 2 ^ 192 +
        (q₂ + 2 ^ 10) * (2 * (q₁ + 2 * 2 ^ 32) + 2 * (q₂ + 2 ^ 10) + 3) / 2 ^ 512)) +
      (1 / 2 ^ 192 + 1 * (2 * (q₁ + 2 * 2 ^ 32 + q₂ + 2 ^ 10) + 2 * 1 + 3) / 2 ^ 512) +
      (q₁ + 2 * 2 ^ 32 + q₂ + 2 ^ 10 + 1 + 2 ^ 40) / 2 ^ 380 +
      ((q₁ + 2 ^ 32) / 2 ^ 315 + (2 ^ 32 / 2 ^ 192 +
        2 ^ 32 * (2 * q₁ + 2 * 2 ^ 32 + 3) / 2 ^ 512)) +
      32 / 2 ^ 128 * ((q₁ + 2 ^ 32 + 2 ^ 32) / 2 ^ 315 + (2 ^ 32 / 2 ^ 192 +
        2 ^ 32 * (2 * (q₁ + 2 ^ 32) + 2 * 2 ^ 32 + 3) / 2 ^ 512)) +
      (q / 2 ^ 192 + q * (2 * q + 3) / 2 ^ 512) ≤
    (q + 2 ^ 40) / 2 ^ 191 + 20 / 2 ^ 128 + q₂ / 2 ^ 192 := by
  have hq0 : 0 ≤ q := le_trans (add_nonneg h₁ h₂) hq
  have hA : q₂ * 32 / 2 ^ 600 ≤ 2 ^ 191 * 32 / 2 ^ 600 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by norm_num))
      (by positivity)
  have hB : (q₂ + 2 ^ 10) * (2 * (q₁ + 2 * 2 ^ 32) + 2 * (q₂ + 2 ^ 10) + 3) / 2 ^ 512 ≤
      2 ^ 191 * 2 ^ 192 / 2 ^ 512 :=
    div_le_div_of_nonneg_right (mul_le_mul (by linarith) (by linarith) (by positivity)
      (by positivity)) (by positivity)
  have hD : q * (2 * q + 3) / 2 ^ 512 ≤ 2 ^ 191 * 2 ^ 192 / 2 ^ 512 :=
    div_le_div_of_nonneg_right (mul_le_mul (by linarith) (by linarith) (by positivity)
      (by positivity)) (by positivity)
  linarith

set_option exponentiation.threshold 600 in
/-- **The terms of the steps are within the freshness term**, for a distinguisher of at most `Q`
calls, `Q₁` of them in its choice and `Q₂` for its point, where the first part of the freshness
term is below one. -/
theorem fresh_terms_le {Q Q₁ Q₂ : Nat} (hQ : Q₁ + Q₂ ≤ Q) (hsmall : Q + 2 ^ 40 ≤ 2 ^ 191) :
    hitErr Q₁ Q₂ + (announceErr (Q₁ + zkAttempts * plantCost) Q₂ +
        invErr (Q₁ + zkAttempts * plantCost + Q₂ + openCost) 1 +
        openErr (Q₁ + zkAttempts * plantCost + Q₂ + openCost + 1)) +
      (plantErr Q₁ + 32 / 2 ^ 128 * plantErr (Q₁ + plantCost)) +
      ((Q : ℝ) / 2 ^ 192 + (Q : ℝ) * (2 * Q + 3) / 2 ^ 512) ≤
    freshError Q + (Q₂ : ℝ) / 2 ^ 192 := by
  have hq : (Q₁ : ℝ) + Q₂ ≤ Q := by exact_mod_cast hQ
  have hs : (Q : ℝ) + 2 ^ 40 ≤ 2 ^ 191 := by exact_mod_cast hsmall
  have h := fresh_terms_real Q Q₁ Q₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hq hs
  simp only [hitErr, announceErr, invErr, openErr, plantErr, freshError, zkAttempts, plantCost,
    openCost]
  push_cast
  linarith

set_option exponentiation.threshold 600 in
/-- **The part of the freshness term that the distinguisher's choice pays**, `tail`, and the rest,
which is not negative and holds the terms of the steps, where the first part of the freshness
term is below one. -/
theorem fresh_tail {Q : Nat} (hsmall : Q + 2 ^ 40 ≤ 2 ^ 191) :
    ∃ tail : ℝ, 0 ≤ tail ∧ 0 ≤ freshError Q - tail ∧
      (∀ Q₁ Q₂ : Nat, Q₁ + Q₂ ≤ Q →
        hitErr Q₁ Q₂ + (announceErr (Q₁ + zkAttempts * plantCost) Q₂ +
            invErr (Q₁ + zkAttempts * plantCost + Q₂ + openCost) 1 +
            openErr (Q₁ + zkAttempts * plantCost + Q₂ + openCost + 1)) +
          (plantErr Q₁ + 32 / 2 ^ 128 * plantErr (Q₁ + plantCost)) ≤
        freshError Q - tail + (Q₂ : ℝ) / 2 ^ 192) ∧
      ENNReal.ofReal tail =
        ENNReal.ofReal ((Q : ℝ) / 2 ^ 192 + (Q : ℝ) * (2 * Q + 3) / 2 ^ 512) := by
  refine ⟨(Q : ℝ) / 2 ^ 192 + (Q : ℝ) * (2 * Q + 3) / 2 ^ 512, by positivity, ?_,
    fun Q₁ Q₂ hQ ↦ ?_, rfl⟩
  · have h := fresh_terms_le (Q := Q) (Q₁ := 0) (Q₂ := 0) (Nat.zero_le _) hsmall
    have h1 := hitErr_nonneg 0 0
    have h2 := announceErr_nonneg (0 + zkAttempts * plantCost) 0
    have h3 := invErr_nonneg (0 + zkAttempts * plantCost + 0 + openCost) 1
    have h4 := openErr_nonneg (0 + zkAttempts * plantCost + 0 + openCost + 1)
    have h5 := plantErr_nonneg 0
    have h6 : 0 ≤ (32 : ℝ) / 2 ^ 128 * plantErr (0 + plantCost) :=
      mul_nonneg (by positivity) (plantErr_nonneg _)
    have h7 : ((0 : ℕ) : ℝ) / 2 ^ 192 = 0 := by simp
    linarith
  · have h := fresh_terms_le hQ hsmall
    linarith

/-! ## The run and the ideal opening -/

/-- **The run against the ideal opening.** Let `B` be a set of challenges, for each layout, that
the ideal opening meets with probability at most `δ`, whatever the rule that chooses the point,
which hides the data, and the batching challenge from the out-of-domain point, and whatever the
law of the opened positions, of which there are at most `2^9 - 3`. Then in the Merkle-lazy run on
the honest table, after the choice of a distinguisher of at most `Q` calls, the history has a
mismatch, or an opening all of whose completions are in `B`, or a proof of work of the opening
finds no nonce, with probability at most `δ` plus the freshness term and the term of the proofs
of work. -/
theorem run_le_ideal {distinguisher : ZeroKnowledgeDistinguisher} {Q : Nat}
    (hD : distinguisher.CallsAtMost Q)
    (B : (n : Nat) → Nat → Vector E n → List E → Level0Coins → Prop) (δ : ℝ≥0∞)
    (hB : ∀ (n logInvRate : Nat), ZkValid n logInvRate →
      ∀ choose : List E → Vector E n × E, (∀ z, Zk.hides (choose z).1 = true) →
      ∀ queries : ProbComp (List Nat),
        (∀ positions ∈ support queries, positions.length + 3 ≤ 2 ^ 9) →
        Pr{let b ← idealOpening (B n logInvRate) choose queries}[b] ≤ δ) :
    Pr{let b ← choiceRun plainBase distinguisher (Common.SimState.init Common.KState320.zero, ∅) >>=
        runHas realPick fun choice τ g ↦
          Mismatch choice.data τ ∨ Opened (B choice.n choice.logInvRate) τ ∨
            g.driver.failed = true}[b] ≤
      δ + ENNReal.ofReal (freshError Q) + ENNReal.ofReal grindError := by
  by_cases hsmall : Q + 2 ^ 40 ≤ 2 ^ 191
  swap
  · -- the freshness term is at least one
    have h1 : (1 : ℝ) ≤ freshError Q := by
      have hbig : (2 : ℝ) ^ 191 ≤ (Q : ℝ) + 2 ^ 40 := by exact_mod_cast (not_le.mp hsmall).le
      unfold freshError
      have := (one_le_div (by positivity : (0 : ℝ) < 2 ^ 191)).mpr hbig
      have h20 : (0 : ℝ) ≤ 20 / 2 ^ 128 := by positivity
      linarith
    calc _ ≤ (1 : ℝ≥0∞) := prEvent_le_one _
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (freshError Q) := ENNReal.ofReal_le_ofReal h1
      _ ≤ δ + ENNReal.ofReal (freshError Q) + ENNReal.ofReal grindError :=
        le_add_right le_add_self
  · obtain ⟨tail, htail0, hβ0, hterms, htail⟩ := fresh_tail hsmall
    refine (choice_step hD _ (δ + ENNReal.ofReal grindError + ENNReal.ofReal (freshError Q - tail))
      fun c Q₁ Q₂ hQ hs hinv hcalls ↦ ?_).trans (le_of_eq ?_)
    · by_cases hvalid : ZkValid c.1.n c.1.logInvRate
      swap
      · rw [runHas, ite_eq_right hvalid]
        exact (prEvent_pure_of_not id).le.trans zero_le
      · -- the best point and batching challenge for each out-of-domain point
        obtain ⟨G, hmax, hJ⟩ : ∃ G : List E → ProbComp Prop,
            (∀ (z : List E) (p : Vector E c.1.n) (ε : E), Zk.hides p = true →
              Pr{let b ← idealCoins c.1.logInvRate (B c.1.n c.1.logInvRate) p z ε}[b] ≤
                Pr{let b ← G z}[b]) ∧
            Pr{let b ← idealPoint (c.1.n + 2) (zkAttempts - 1) >>= fun w ↦ G (List.ofFn w)}[b] ≤
              δ := by
          by_cases hex : ∃ p₀ : Vector E c.1.n, Zk.hides p₀ = true
          · have : Finite (Vector E c.1.n) :=
              Finite.of_injective (fun v : Vector E c.1.n ↦ fun i : Fin c.1.n ↦ v[i])
                fun a b h ↦ Vector.ext fun i hi ↦ congrFun h ⟨i, hi⟩
            have hch : ∀ z : List E, ∃ pe : Vector E c.1.n × E, Zk.hides pe.1 = true ∧
                ∀ (p : Vector E c.1.n) (ε : E), Zk.hides p = true →
                  prEvent (idealCoins c.1.logInvRate (B c.1.n c.1.logInvRate) p z ε) ≤
                    prEvent (idealCoins c.1.logInvRate (B c.1.n c.1.logInvRate) pe.1 z pe.2) := by
              intro z
              obtain ⟨p₀, hp₀⟩ := hex
              have : Nonempty {pe : Vector E c.1.n × E // Zk.hides pe.1 = true} :=
                ⟨⟨(p₀, 0), hp₀⟩⟩
              obtain ⟨pe, hpe⟩ := Finite.exists_max
                fun pe : {pe : Vector E c.1.n × E // Zk.hides pe.1 = true} ↦
                  prEvent (idealCoins c.1.logInvRate (B c.1.n c.1.logInvRate) pe.1.1 z pe.1.2)
              exact ⟨pe.1, pe.2, fun p ε hp ↦ hpe ⟨(p, ε), hp⟩⟩
            choose ch hch1 hch2 using hch
            refine ⟨fun z ↦ idealCoins c.1.logInvRate (B c.1.n c.1.logInvRate) (ch z).1 z
              (ch z).2, fun z p ε hp ↦ hch2 z p ε hp, ?_⟩
            have h := hB c.1.n c.1.logInvRate hvalid ch hch1 (zkQueries c.1.n c.1.logInvRate)
              (zkQueries_length hvalid)
            rw [idealOpening_eq] at h
            exact h
          · exact ⟨fun _ ↦ pure False, fun z p ε hp ↦ absurd ⟨p, hp⟩ hex,
              (prEvent_bind_le _ _ fun w _ ↦ (prEvent_pure_of_not id).le).trans zero_le⟩
        refine (runHas_le B c hvalid G hcalls hmax hs hinv).trans ?_
        -- the terms
        have ha := announceErr_nonneg (Q₁ + zkAttempts * plantCost) Q₂
        have hb := invErr_nonneg (Q₁ + zkAttempts * plantCost + Q₂ + openCost) 1
        have hc := openErr_nonneg (Q₁ + zkAttempts * plantCost + Q₂ + openCost + 1)
        have hd := plantErr_nonneg Q₁
        have he := plantErr_nonneg (Q₁ + plantCost)
        have hh := hitErr_nonneg Q₁ Q₂
        have e1 : attErr (Q₁ + zkAttempts * plantCost) Q₂ =
            ENNReal.ofReal (announceErr (Q₁ + zkAttempts * plantCost) Q₂ +
              invErr (Q₁ + zkAttempts * plantCost + Q₂ + openCost) 1 +
              openErr (Q₁ + zkAttempts * plantCost + Q₂ + openCost + 1)) +
            ENNReal.ofReal grindError := by
          rw [attErr, ENNReal.ofReal_add (add_nonneg ha hb) hc, ENNReal.ofReal_add ha hb]
          ring
        have e2 : pErr c.1.n zkAttempts Q₁ ≤
            ENNReal.ofReal (plantErr Q₁ + 32 / 2 ^ 128 * plantErr (Q₁ + plantCost)) := by
          show ENNReal.ofReal (plantErr Q₁) + _ * (ENNReal.ofReal (plantErr (Q₁ + plantCost)) +
            _ * 0) ≤ _
          rw [mul_zero, add_zero, ENNReal.ofReal_add hd (mul_nonneg (by positivity) he),
            ENNReal.ofReal_mul (by positivity)]
          exact add_le_add le_rfl (mul_le_mul' (prEvent_refused_le hvalid) le_rfl)
        have hterms := hterms Q₁ Q₂ hQ
        calc _ ≤ δ + (ENNReal.ofReal (announceErr (Q₁ + zkAttempts * plantCost) Q₂ +
                invErr (Q₁ + zkAttempts * plantCost + Q₂ + openCost) 1 +
                openErr (Q₁ + zkAttempts * plantCost + Q₂ + openCost + 1)) +
              ENNReal.ofReal grindError) +
              ENNReal.ofReal (plantErr Q₁ + 32 / 2 ^ 128 * plantErr (Q₁ + plantCost)) +
              ENNReal.ofReal (hitErr Q₁ Q₂) := by
              rw [e1]
              exact add_le_add (add_le_add (add_le_add hJ le_rfl) e2) le_rfl
          _ = δ + ENNReal.ofReal grindError + ENNReal.ofReal (hitErr Q₁ Q₂ +
                (announceErr (Q₁ + zkAttempts * plantCost) Q₂ +
                  invErr (Q₁ + zkAttempts * plantCost + Q₂ + openCost) 1 +
                  openErr (Q₁ + zkAttempts * plantCost + Q₂ + openCost + 1)) +
                (plantErr Q₁ + 32 / 2 ^ 128 * plantErr (Q₁ + plantCost))) := by
              rw [ENNReal.ofReal_add (add_nonneg hh (add_nonneg (add_nonneg ha hb) hc))
                  (add_nonneg hd (mul_nonneg (by positivity) he)),
                ENNReal.ofReal_add hh (add_nonneg (add_nonneg ha hb) hc)]
              ring
          _ ≤ δ + ENNReal.ofReal grindError +
                ENNReal.ofReal (freshError Q - tail + (Q₂ : ℝ) / 2 ^ 192) :=
              add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
          _ = δ + ENNReal.ofReal grindError + ENNReal.ofReal (freshError Q - tail) +
                ENNReal.ofReal ((Q₂ : ℝ) / 2 ^ 192) := by
              rw [ENNReal.ofReal_add hβ0 (by positivity)]
              ring
    · rw [← htail, add_assoc, ← ENNReal.ofReal_add hβ0 htail0, sub_add_cancel]
      ring

end LeanPcs.Zk

end
