module

public import LeanSphincs.Proof.Transfer.OnPaths
public import LeanSphincs.Proof.Transfer.AdvBudget

@[expose] public section

/-!
# The game without counts is a game with a winning condition

The SUF-CMA game without counts (`Proof/Transfer/OnPaths.lean`) says itself when a forgery wins; the
game of the proofs takes the winning condition
from its scheme (`Proof/Transfer/WithWin.lean`). For an adversary that makes at most `limit` signing
requests on every path, the game without counts is the proofs' game of the same scheme with the
condition: at most `limit` requests, and a forgery that the signer did not return
(`plainForgeryGame_eq_withWin`). The two games are the same computation.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Model

open Transfer

variable {Seed PK SK Req Resp F F' : Type}

/-! ## The signing phase of a game -/

/-- The signing phase: the adversary's queries answered by the model's oracles and by the signer,
each request and answer logged. -/
abbrev phase {α : Type} (sign : Req → OracleComp RandomPermutationOracles Resp)
    (oa : OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α) :
    OracleComp RandomPermutationOracles (α × QueryLog (Req →ₒ Resp)) :=
  (simulateQ
    (QueryImpl.ofLift RandomPermutationOracles
      (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) +
    QueryImpl.withLogging (spec := Req →ₒ Resp) sign) oa).run

theorem phase_pure {α : Type} (sign : Req → OracleComp RandomPermutationOracles Resp) (a : α) :
    phase sign (pure a) = pure (a, []) := by
  simp [phase]

theorem phase_query_bind_inl {α : Type} (sign : Req → OracleComp RandomPermutationOracles Resp)
    (t : RandomPermutationOracles.Domain)
    (k : RandomPermutationOracles.Range t → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α) :
    phase sign (liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inl t)) >>= k) =
      liftM (RandomPermutationOracles.query t) >>= fun u ↦ phase sign (k u) := by
  have h : (liftM (RandomPermutationOracles.query t) :
      WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles) _).run =
      (fun u ↦ (u, [])) <$> (liftM (RandomPermutationOracles.query t) :
        OracleComp RandomPermutationOracles _) := rfl
  simp [phase, h]

theorem phase_query_bind_inr {α : Type} (sign : Req → OracleComp RandomPermutationOracles Resp)
    (r : Req) (k : Resp → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α) :
    phase sign (liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inr r)) >>= k) =
      sign r >>= fun u ↦ (fun z ↦ (z.1, (⟨r, u⟩ : (_ : Req) × Resp) :: z.2)) <$> phase sign (k u) := by
  simp [phase]

theorem phase_map {α β : Type} (sign : Req → OracleComp RandomPermutationOracles Resp) (f : α → β)
    (oa : OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α) :
    phase sign (f <$> oa) = (fun z ↦ (f z.1, z.2)) <$> phase sign oa := by
  simp [phase]

/-- After an adversary that makes at most `n` signing requests on every path, two continuations of
the signing phase that agree on the transcripts of at most `n` requests are one computation. -/
theorem phase_bind_congr {α β : Type} (sign : Req → OracleComp RandomPermutationOracles Resp)
    (oa : OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α) :
    ∀ n : ℕ, QueryCostAtMost oa signingRequests n →
      ∀ f g : α × QueryLog (Req →ₒ Resp) → OracleComp RandomPermutationOracles β,
        (∀ a (L : QueryLog (Req →ₒ Resp)), L.length ≤ n → f (a, L) = g (a, L)) →
          phase sign oa >>= f = phase sign oa >>= g := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _ f g h
    rw [phase_pure, pure_bind, pure_bind]
    exact h a [] (Nat.zero_le n)
  | query_bind t k ih =>
    intro n hn f g h
    rw [isWeightBound_query_bind_iff] at hn
    rcases t with t | r
    · rw [phase_query_bind_inl, bind_assoc, bind_assoc]
      exact bind_congr fun u ↦ ih u n (hn.2 u) f g h
    · have h1 : 1 ≤ n := hn.1
      rw [phase_query_bind_inr, bind_assoc, bind_assoc]
      refine bind_congr fun u ↦ ?_
      rw [bind_map_left, bind_map_left]
      exact ih u (n - 1) (hn.2 u) _ _ fun a L hL ↦
        h a ((⟨r, u⟩ : (_ : Req) × Resp) :: L) (by rw [List.length_cons]; omega)

end leanSphincs.Model

namespace leanSphincs.Transfer

open Model

variable {Seed PK SK Req Resp F F' M Sig : Type}

/-! ## Forgeries read through a map -/

/-- A scheme with a winning condition, its forgeries read through `pack`. -/
def SchemeWithWin.comap (scheme : SchemeWithWin Seed PK SK Req Resp F) (pack : F' → F) :
    SchemeWithWin Seed PK SK Req Resp F' where
  sampleSeed := scheme.sampleSeed
  generateKeys := scheme.generateKeys
  sign := scheme.sign
  verify pk forgery := scheme.verify pk (pack forgery)
  winningCondition log forgery := scheme.winningCondition log (pack forgery)

/-- Reading the forgeries through `pack` is the adversary applying `pack` to its forgery. -/
theorem forgeryGameWithWin_comap (scheme : SchemeWithWin Seed PK SK Req Resp F) (pack : F' → F)
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F') :
    forgeryGameWithWin (scheme.comap pack) main =
      forgeryGameWithWin scheme fun pk ↦ pack <$> main pk := by
  unfold forgeryGameWithWin
  refine bind_congr fun seed ↦ bind_congr fun keys ↦ ?_
  obtain ⟨pk, sk⟩ := keys
  change phase (scheme.sign sk) (main pk) >>= _ = phase (scheme.sign sk) (pack <$> main pk) >>= _
  rw [phase_map, bind_map_left]
  rfl

/-! ## The game without counts -/

variable [DecidableEq M] [DecidableEq Sig]

/-- A scheme of the statement as a scheme with a winning condition: a forgery is a message with a
signature, and it wins when the signer was asked at most `limit` times and never answered the
message with the signature. -/
def _root_.leanSphincs.Model.SignatureScheme.withWin (scheme : SignatureScheme Seed PK SK M Sig)
    (limit : ℕ) : SchemeWithWin Seed PK SK M (Option Sig) (M × Sig) where
  sampleSeed := scheme.sampleSeed
  generateKeys := scheme.generateKeys
  sign := scheme.sign
  verify pk forgery := scheme.verify pk forgery.1 forgery.2
  winningCondition log forgery :=
    decide (log.length ≤ limit ∧ ¬∃ entry ∈ log, entry.1 = forgery.1 ∧ entry.2 = some forgery.2)

/-- The game without counts, played by an adversary that makes at most `limit` signing requests on every
path, is the game with the winning condition of `withWin`: the transcript has at most `limit`
requests, so the limit in the condition holds on every path. -/
theorem plainForgeryGame_eq_withWin (scheme : SignatureScheme Seed PK SK M Sig) (limit : ℕ)
    (adversary : PK → OracleComp (RandomPermutationOracles + (M →ₒ Option Sig)) (M × Sig))
    (hn : ∀ pk, QueryCostAtMost (adversary pk) signingRequests limit) :
    plainForgeryGame scheme adversary = forgeryGameWithWin (scheme.withWin limit) adversary := by
  unfold plainForgeryGame forgeryGameWithWin
  refine bind_congr fun seed ↦ bind_congr fun keys ↦ ?_
  obtain ⟨pk, sk⟩ := keys
  refine phase_bind_congr (scheme.sign sk) (adversary pk) limit (hn pk) _ _ fun forgery L hL ↦ ?_
  obtain ⟨message, signature⟩ := forgery
  refine bind_congr fun verified ↦ ?_
  simp [SignatureScheme.withWin, hL, Bool.and_comm]

end leanSphincs.Transfer

end
