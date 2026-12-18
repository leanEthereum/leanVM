module

public import LeanVM.Pcs.Zk.Step.LazyCloseFake
public import LeanVM.Pcs.Zk.Step.IdealOpening

/-!
# The history turns bad rarely

`everBad_le : EverBadLe`: in the run of the honest table's strategy in the environment, after the
choice of a distinguisher of at most `Q` calls, the history turns bad with probability at most
`wordsError Q`; and `lazy_close_fake`, the tables' step, from it.

A history that turns bad has a mismatch or an opening that no good challenges complete
(`everBad_gBad`). The run is compared with the ideal opening (`run_le_ideal`): but for a
freshness term (`freshError`) and a failed proof of work (`grindError`), an opening all of whose
completions are in a set `B` is as likely as the challenges of the ideal opening being in `B`.
The ideal opening has challenges that are not good with probability at most `goodError`
(`idealOpening_not_good_le`).

Two bounds are stated on their own, in the Merkle-lazy run on the honest table: a fold challenge
of level `0` of the opening is in `K` (`foldInK_le`), and a proof of work of the opening finds no
nonce (`grindFails_le`); `foldInK_or_grindFails_le` bounds both with one freshness term.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Events of the run -/

/-- **Whether the strategy's run has an event**, after the distinguisher's choice and the state
it leaves: on an admitted layout the masks are drawn and the strategy on the table that `pick`
gives runs in the environment; the event is of the choice, the history of the run and the game's
own last state. Never on another layout. -/
noncomputable def runHas (pick : (n : Nat) → Vector K (2 ^ n) → Pick n)
    (event : (choice : ZeroKnowledgeChoice) → GHistory choice.n → GameState choice.n → Prop)
    (c : ZeroKnowledgeChoice × (RomSim × RomCache)) : ProbComp Prop :=
  if ZkValid c.1.n c.1.logInvRate then
    masksLaw (c.1.n + 2) >>= fun masks ↦
      (fun y ↦ event c.1 y.1.transcript
          (Rpm.Free.Trace.finalState (GameState.start c.1.n, c.2) y.1).1) <$>
        (gameStrategy (pick c.1.n c.1.data) c.1.logInvRate masks).runTrace
          (gameEnv plainBase c.1) (GameState.start c.1.n, c.2)
  else pure False

/-- Whether the history turns bad is an event of the run. -/
theorem turnsBad_eq_runHas (pick : (n : Nat) → Vector K (2 ^ n) → Pick n) :
    turnsBad pick = runHas pick fun choice τ _ ↦
      Rpm.Free.EverBad (GBad choice.logInvRate choice.data) τ :=
  rfl

/-- An event that implies another on the possible values of a draw is at most as likely. -/
theorem prEvent_mono_of_support {α : Type} (mx : ProbComp α) (p q : α → Prop)
    (h : ∀ x ∈ support mx, p x → q x) : Pr{let x ← mx}[p x] ≤ Pr{let x ← mx}[q x] := by
  classical
  have h0 : Pr{let x ← mx}[p x ∧ ¬q x] = 0 :=
    prEvent_eq_zero_of_forall_mem_support mx (fun x ↦ p x ∧ ¬q x) fun x hx hpq ↦
      hpq.2 (h x hx hpq.1)
  calc Pr{let x ← mx}[p x] ≤ Pr{let x ← mx}[q x ∨ (p x ∧ ¬q x)] :=
        prEvent_mono _ _ _ fun x hx ↦ by tauto
    _ ≤ Pr{let x ← mx}[q x] + Pr{let x ← mx}[p x ∧ ¬q x] := prEvent_or_le _ _ _
    _ = Pr{let x ← mx}[q x] := by rw [h0, add_zero]

/-- An event of the run that implies another on the histories the strategy follows is at most
as likely, after any draw of the distinguisher's choice. -/
theorem prEvent_runHas_mono (pick : (n : Nat) → Vector K (2 ^ n) → Pick n)
    {event₁ event₂ : (choice : ZeroKnowledgeChoice) → GHistory choice.n → GameState choice.n →
      Prop}
    (h : ∀ (choice : ZeroKnowledgeChoice) (masks : List (Vector K (2 ^ (choice.n + 2))))
      (τ : GHistory choice.n) (g : GameState choice.n),
      (gameStrategy (pick choice.n choice.data) choice.logInvRate masks).Follows τ () →
        event₁ choice τ g → event₂ choice τ g)
    (mx : ProbComp (ZeroKnowledgeChoice × (RomSim × RomCache))) :
    Pr{let b ← mx >>= runHas pick event₁}[b] ≤ Pr{let b ← mx >>= runHas pick event₂}[b] := by
  refine prEvent_bind_mono _ _ _ fun c ↦ ?_
  unfold runHas
  split_ifs
  · refine prEvent_bind_mono _ _ _ fun masks ↦ ?_
    exact prEvent_mono_of_support _ _ _ fun y hy hev ↦
      h _ masks _ _ (follows_of_mem_support_runTrace _ _ _ y hy) hev
  · exact le_rfl

/-! ## The error terms -/

/-- **The freshness term**, for a distinguisher of at most `Q` calls. Its first part pays two
events, each of probability at most the calls of the permutation before the opening's first
round message over `2^192`: the batching challenge is zero, the answer of a call that the
distinguisher may have made; and the first duplex input that holds a prover message was asked
before, its first scalar being uniform given the committed value. Its second part pays the
coincidences of fresh answers: the root of a planted tree, of 320 bits, in an input asked before
(the calls so far over `2^320`, for each attempt, at most `2^-128` together where the first part
is below one); an answer of 576 capacity bits, or an inverse answer, that meets an earlier
input. -/
noncomputable def freshError (Q : Nat) : ℝ := ((Q : ℝ) + 2 ^ 40) / 2 ^ 191 + 16 / 2 ^ 128

/-- **A proof of work of the opening finds no nonce**: each of the `proverFuel = 2^25` nonces of
a search gives a fresh answer, which passes a proof of work of at most 17 bits with probability
at least `2^-17`; a search fails with probability at most `(1 - 2^-17)^(2^25) ≤ 2^-369`, and an
opening makes fewer than `2^6` searches. -/
noncomputable def grindError : ℝ := 1 / 2 ^ 200

/-! ## The run and the ideal opening -/

set_option warningAsError false in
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
    Pr{let b ← choiceRun plainBase distinguisher (Common.SimState.init Common.SState.zero, ∅) >>=
        runHas realPick fun choice τ g ↦
          Mismatch choice.data τ ∨ Opened (B choice.n choice.logInvRate) τ ∨
            g.driver.failed = true}[b] ≤
      δ + ENNReal.ofReal (freshError Q) + ENNReal.ofReal grindError := by
  -- TODO(ZK, WP-F): the freshness of the opening's challenges. The run is the environment's
  -- steps in order (`Rpm.Free.runTrace_query`): `plant` for each attempt, `announce`, then the
  -- script's moves. The steps of the proof, each a lemma of its own; S1, S2, S3, S4a and S5 do
  -- not depend on one another.
  -- S1 (`plant`, with `Fresh.lean`, `FreshOod.lean`, `FreshRoot.lean`, as
  --   `attempt_refused_le_exact` for the event of a coordinate in `K`): from states of size `N`
  --   the two points of the answer are equal, of `n + 2` coordinates (`simStep_hit`), and any
  --   event of the point is at most as likely as at a uniform point, plus the root's term
  --   (`plantRun_root_le`) and `(n + 2) (N + 1) / 2^320`; after it the point's inputs are edges.
  -- S2 (`announce`): the point is computed again alike unless an inverse answer of the
  --   distinguisher, uniform (`simStep_inverse_new`), is one of its `n + 2` inputs; the value is
  --   the data's by definition; the size grows by the calls (`sized_of_mem_support_runS`).
  -- S3 (the batching challenge): no answer of `F` drawn before the opening's first challenge
  --   has a zero challenge, but with probability the calls so far over `2^192`.
  -- S4a (algebra, no oracle): for a history of `plant`s and an `announce` answered by
  --   `(p, v, z)`, `z` accepted, and `ε ≠ 0`, given that the strategy reaches the first
  --   challenge the first round message's constant coefficient takes each value with
  --   probability `2^-192` (`exists_masks_firstMessage`, `firstMessage_add`,
  --   `masksLaw_modify_evalDistEq`).
  -- S4 (from S4a, by `Common.Interactive.secret_unpredictable`, the guesses the edges of the
  --   state at the step of the first challenge): no edge holds the first round message in its
  --   first lanes, but with probability the edges so far over `2^192`.
  -- S5 (the opening, with `simStep_fresh`, `proveWhir_weakFollows`): from a state where no edge
  --   holds the first round message, every duplex input of the opening is new, but for an
  --   answer whose 576 capacity bits meet an earlier input; so the six fold challenges are
  --   uniform (also after a passed proof of work: `challengeOf` is uniform given lane `3`), the
  --   positions of level `0` have a law of their own, a search of `proverFuel` nonces fails
  --   with probability at most `(1 - 2^-17)^(2^25)`, and a run that does not fail is within its
  --   own challenges of level `0` (one query of commitment `0`, `ladder_zkValid`).
  -- S6 (the assembly): `choose` takes, for each out-of-domain point, the point and the batching
  --   challenge that make `B` likeliest; S1 gives `idealPoint`, S5 the six challenges and
  --   `queries`, and S2, S3, S4 and the terms of S1 and S5 are within `freshError Q`.
  sorry

/-! ## Two bounds of their own -/

/-- **A fold challenge of level `0` in `K`, or a failed proof of work.** In the Merkle-lazy run
on the honest table, after the choice of a distinguisher of at most `Q` calls, an opening has a
fold challenge of level `0` in `K`, or a proof of work of the opening finds no nonce, with
probability at most `foldError`, the freshness term and the term of the proofs of work. A
stopped opening answers a challenge with one, in `K`: the failed proofs of work are counted
once. -/
theorem foldInK_or_grindFails_le {distinguisher : ZeroKnowledgeDistinguisher} {Q : Nat}
    (hD : distinguisher.CallsAtMost Q) :
    Pr{let b ← choiceRun plainBase distinguisher (Common.SimState.init Common.SState.zero, ∅) >>=
        runHas realPick fun _ τ g ↦ FoldInK (iopPart τ) ∨ g.driver.failed = true}[b] ≤
      ENNReal.ofReal foldError + ENNReal.ofReal (freshError Q) + ENNReal.ofReal grindError := by
  refine (prEvent_runHas_mono realPick (fun choice masks τ g hf h ↦ ?_) _).trans
    (run_le_ideal hD (fun _ _ _ _ coins ↦ ∃ x ∈ coins.alphas, inK x = true) _
      fun n logInvRate _ choose _ queries _ ↦ idealOpening_foldInK_le choose queries)
  rcases h with hfold | h
  · obtain ⟨o, p, v, z', hmem⟩ := announce_mem_of_follows _ _ masks τ () hf hfold.ne_nil
    exact .inr (.inl (opened_of_foldInK hmem hfold))
  · exact .inr (.inr h)

/-- **A fold challenge of level `0` of the opening is in `K`** with probability at most
`foldError`, the freshness term and the term of the proofs of work, in the Merkle-lazy run on the
honest table, after the choice of a distinguisher of at most `Q` calls. -/
theorem foldInK_le {distinguisher : ZeroKnowledgeDistinguisher} {Q : Nat}
    (hD : distinguisher.CallsAtMost Q) :
    Pr{let b ← choiceRun plainBase distinguisher (Common.SimState.init Common.SState.zero, ∅) >>=
        runHas realPick fun _ τ _ ↦ FoldInK (iopPart τ)}[b] ≤
      ENNReal.ofReal foldError + ENNReal.ofReal (freshError Q) + ENNReal.ofReal grindError :=
  (prEvent_runHas_mono realPick (fun _ _ _ _ _ h ↦ .inl h) _).trans (foldInK_or_grindFails_le hD)

/-- **A proof of work of the opening finds no nonce** with probability at most the freshness
term and the term of the proofs of work, in the Merkle-lazy run on the honest table, after the
choice of a distinguisher of at most `Q` calls. -/
theorem grindFails_le {distinguisher : ZeroKnowledgeDistinguisher} {Q : Nat}
    (hD : distinguisher.CallsAtMost Q) :
    Pr{let b ← choiceRun plainBase distinguisher (Common.SimState.init Common.SState.zero, ∅) >>=
        runHas realPick fun _ _ g ↦ g.driver.failed = true}[b] ≤
      ENNReal.ofReal (freshError Q) + ENNReal.ofReal grindError := by
  refine (prEvent_runHas_mono realPick (fun choice masks τ g _ h ↦ ?_) _).trans
    ((run_le_ideal hD (fun _ _ _ _ _ ↦ False) 0 fun n logInvRate _ choose _ queries _ ↦ ?_).trans
      (by rw [zero_add]))
  · exact .inr (.inr h)
  · rw [idealOpening]
    exact (prEvent_eq_zero_of_forall_not _ _ fun _ h ↦ h).le

/-! ## The bound -/

/-- The terms of the bound are within `wordsError Q`. -/
theorem goodError_add_le (Q : Nat) :
    goodError + freshError Q + grindError ≤ ((wordsError Q : ℚ) : ℝ) := by
  have h : (70 / 2 ^ 128 + 51 / 2 ^ 192 + 2 ^ 40 / 2 ^ 191 + 16 / 2 ^ 128 + 1 / 2 ^ 200 : ℝ) ≤
      2 ^ 82 / 2 ^ 191 := by norm_num
  have e : ((wordsError Q : ℚ) : ℝ) = (Q : ℝ) / 2 ^ 191 + 2 ^ 82 / 2 ^ 191 := by
    simp only [wordsError]
    push_cast
    ring
  have e' : freshError Q = (Q : ℝ) / 2 ^ 191 + 2 ^ 40 / 2 ^ 191 + 16 / 2 ^ 128 := by
    simp only [freshError]
    ring
  rw [e, e', goodError, grindError]
  linarith

/-- **The history turns bad rarely** (`EverBadLe`). -/
theorem everBad_le : EverBadLe := by
  intro distinguisher Q hD
  rw [turnsBad_eq_runHas]
  refine (prEvent_runHas_mono realPick (fun choice masks τ g _ h ↦ ?_) _).trans
    ((run_le_ideal hD (fun n logInvRate p z' coins ↦ ¬good n logInvRate p z' coins)
      (ENNReal.ofReal goodError) fun n logInvRate hvalid choose hchoose queries hqueries ↦
        idealOpening_not_good_le hvalid choose hchoose queries hqueries).trans ?_)
  · rcases everBad_gBad h with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · have h0 : (0 : ℝ) ≤ goodError := by unfold goodError; positivity
    have h1 : (0 : ℝ) ≤ freshError Q := by unfold freshError; positivity
    have h2 : (0 : ℝ) ≤ grindError := by unfold grindError; positivity
    rw [← ENNReal.ofReal_add h0 h1, ← ENNReal.ofReal_add (add_nonneg h0 h1) h2]
    exact ENNReal.ofReal_le_ofReal (goodError_add_le Q)

/-- The Merkle-lazy worlds on the honest table and on the simulator's are close
(`LazyCloseFake`). -/
theorem lazy_close_fake : LazyCloseFake := lazy_close_fake_of everBad_le

end LeanPcs.Zk

end
