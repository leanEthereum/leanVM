module

public import LeanVM.Pcs.Zk.Step.LazyCloseFake
public import LeanVM.Pcs.Zk.Step.RunIdeal

/-!
# The history turns bad rarely

`everBad_le : EverBadLe`: in the run of the honest table's strategy in the environment, after the
choice of a distinguisher of at most `Q` calls, the history turns bad with probability at most
`wordsError Q`; and `lazy_close_fake`, the tables' step, from it.

A history that turns bad has a mismatch or an opening that no good challenges complete
(`everBad_gBad`). The run is compared with the ideal opening (`run_le_ideal`, `RunIdeal.lean`,
from the steps of `RunIdealSteps.lean`): but for a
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

/-! ## Two bounds of their own -/

/-- **A fold challenge of level `0` in `K`, or a failed proof of work.** In the Merkle-lazy run
on the honest table, after the choice of a distinguisher of at most `Q` calls, an opening has a
fold challenge of level `0` in `K`, or a proof of work of the opening finds no nonce, with
probability at most `foldError`, the freshness term and the term of the proofs of work. A
stopped opening answers a challenge with one, in `K`: the failed proofs of work are counted
once. -/
theorem foldInK_or_grindFails_le {distinguisher : ZeroKnowledgeDistinguisher} {Q : Nat}
    (hD : distinguisher.CallsAtMost Q) :
    Pr{let b ← choiceRun plainBase distinguisher (Common.SimState.init Common.KState320.zero, ∅) >>=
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
    Pr{let b ← choiceRun plainBase distinguisher (Common.SimState.init Common.KState320.zero, ∅) >>=
        runHas realPick fun _ τ _ ↦ FoldInK (iopPart τ)}[b] ≤
      ENNReal.ofReal foldError + ENNReal.ofReal (freshError Q) + ENNReal.ofReal grindError :=
  (prEvent_runHas_mono realPick (fun _ _ _ _ _ h ↦ .inl h) _).trans (foldInK_or_grindFails_le hD)

/-- **A proof of work of the opening finds no nonce** with probability at most the freshness
term and the term of the proofs of work, in the Merkle-lazy run on the honest table, after the
choice of a distinguisher of at most `Q` calls. -/
theorem grindFails_le {distinguisher : ZeroKnowledgeDistinguisher} {Q : Nat}
    (hD : distinguisher.CallsAtMost Q) :
    Pr{let b ← choiceRun plainBase distinguisher (Common.SimState.init Common.KState320.zero, ∅) >>=
        runHas realPick fun _ _ g ↦ g.driver.failed = true}[b] ≤
      ENNReal.ofReal (freshError Q) + ENNReal.ofReal grindError := by
  refine (prEvent_runHas_mono realPick (fun choice masks τ g _ h ↦ ?_) _).trans
    ((run_le_ideal hD (fun _ _ _ _ _ ↦ False) 0 fun n logInvRate _ choose _ queries _ ↦ ?_).trans
      (by rw [zero_add]))
  · exact .inr (.inr h)
  · rw [idealOpening]
    exact (prEvent_eq_zero_of_forall_not _ _ fun _ h ↦ h).le

/-! ## The bound -/

set_option exponentiation.threshold 400 in
/-- The terms of the bound are within `wordsError Q`. -/
theorem goodError_add_le (Q : Nat) :
    goodError + freshError Q + grindError ≤ ((wordsError Q : ℚ) : ℝ) := by
  have e : ((wordsError Q : ℚ) : ℝ) = 6 / 2 ^ 128 + ((Q : ℝ) + 2 ^ 37) / 2 ^ 191 +
      ((Q : ℝ) + 2 ^ 37) / 2 ^ 309 := by
    simp only [wordsError, foldInKError]
    push_cast
    ring
  rw [e]
  unfold goodError freshError grindError
  linarith [show (51 : ℝ) / 2 ^ 192 + 1024 / 2 ^ 256 + 1 / 2 ^ 200 + 2 ^ 36 / 2 ^ 191 +
    2 ^ 36 / 2 ^ 309 ≤ 2 ^ 37 / 2 ^ 191 + 2 ^ 37 / 2 ^ 309 by norm_num]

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
