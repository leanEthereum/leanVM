module

public import LeanVM.Pcs.Zk.Step.RunIdealSteps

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
            ((opening_step hvalid st2 _ _ p _ z' seed state ε _ R hR hz.1 hd2 hs2 hfresh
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
      · refine (add_le_add (sample_step st' _ _ p _ z' seed hdrv hseed hs' hinv') le_rfl).trans
          (le_of_eq ?_)
        ring
  · refine (add_le_add (announce_step hvalid st z _ hs hinv hz hcalls) le_rfl).trans (le_of_eq ?_)
    rw [attErr]
    ring

end Attempt

end LeanPcs.Zk

end
