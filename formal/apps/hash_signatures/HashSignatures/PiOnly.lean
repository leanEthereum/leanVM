module

public import Common.PiOnly
public import HashSignatures.HashOracle
public import HashSignatures.Signature

@[expose] public section

/-!
# The SUF-CMA game: `π` and `π⁻¹`, nothing else

The SUF-CMA game of a hash-query scheme in the model with a Keccak-256 oracle (`SufCma.rpmGameH`,
`HashSignatures.HashOracle`) is the statement's game with each hash call expanded into its permutation
calls (`rpmGame_eq_expand`, by `Common.PiOnly`'s expansion).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Common

namespace SufCma

variable {Seed PK SK Req Resp F : Type}

/-- The adversary's oracles with the hash oracle: its queries of the model embedded, its signing
requests as they are. -/
def embedS : QueryImpl (RandomPermutationOracles + (Req →ₒ Resp)) (OracleComp (KSpecH + (Req →ₒ Resp)))
  | .inl t => simulateQ (fun u ↦ liftM ((KSpecH + (Req →ₒ Resp)).query (.inl u)) :
      QueryImpl KSpecH (OracleComp (KSpecH + (Req →ₒ Resp)))) (embed t)
  | .inr r => liftM ((KSpecH + (Req →ₒ Resp)).query (.inr r))

/-- The adversary's oracles expanded: its hash calls into permutation calls, its signing requests
as they are. -/
def expandS : QueryImpl (KSpecH + (Req →ₒ Resp)) (OracleComp (RandomPermutationOracles + (Req →ₒ Resp)))
  | .inl t => simulateQ (fun u ↦ liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inl u)) :
      QueryImpl RandomPermutationOracles (OracleComp (RandomPermutationOracles + (Req →ₒ Resp)))) (expand t)
  | .inr r => liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inr r))

theorem simulateQ_expandS_embedS {α : Type} (A : OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α) :
    simulateQ expandS (simulateQ embedS A) = A := by
  rw [← QueryImpl.simulateQ_compose]
  conv_rhs => rw [← simulateQ_id' A]
  congr 1
  funext t
  rcases t with (n | q) | r
  · simp [embedS, expandS, embed, expand]
  · simp [embedS, expandS, embed, expand]
  · simp [embedS, expandS]

/-- The hash with the hash oracle, expanded, is the statement's hash. -/
theorem simulateQ_expand_hashKH {β : Type} (X : OracleComp SchemeHashSpec β) :
    simulateQ expand (simulateQ hashKH X) = simulateQ schemeHashOverPermutation X := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext m
  simp [QueryImpl.apply_compose, hashKH, schemeHashOverPermutation, expand]

/-- **The statement's RPM game is the game with the hash oracle, expanded**, against the
adversary embedded. -/
theorem rpmGame_eq_expand (S : SchemeWithHash Seed PK SK Req Resp F)
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) :
    forgeryGameWithHash S main = simulateQ expand (rpmGameH S fun pk ↦ simulateQ embedS (main pk)) := by
  have hmid : ∀ (sk : SK) {α : Type} (oa : OracleComp (KSpecH + (Req →ₒ Resp)) α),
      simulateQ expand ((simulateQ (QueryImpl.ofLift KSpecH
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecH)) + signingOracleKH S sk) oa).run) =
      (simulateQ (QueryImpl.ofLift RandomPermutationOracles
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) + loggedSigningOracleWithHash S sk)
          (simulateQ expandS oa)).run := by
    intro sk α oa
    refine simulateQ_writer_run_comm _ _ _ _ (fun t ↦ ?_) oa
    rcases t with t | r
    · have h2 : ((QueryImpl.ofLift KSpecH (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecH)) +
          signingOracleKH S sk) (.inl t)).run =
            (·, ∅) <$> (liftM (KSpecH.query t) : OracleComp KSpecH _) := rfl
      have h5 : (QueryImpl.ofLift RandomPermutationOracles (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) +
          loggedSigningOracleWithHash S sk) ∘ₛ (fun u ↦ liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inl u)) :
            QueryImpl RandomPermutationOracles (OracleComp (RandomPermutationOracles + (Req →ₒ Resp)))) =
          QueryImpl.ofLift RandomPermutationOracles (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) := by
        funext u
        simp only [QueryImpl.apply_compose, simulateQ_spec_query]
        rfl
      rw [h2, simulateQ_map, simulateQ_spec_query, expandS, ← QueryImpl.simulateQ_compose, h5,
        run_simulateQ_ofLift_writer]
      rfl
    · have h3 : ((QueryImpl.ofLift KSpecH (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecH)) +
          signingOracleKH S sk) (.inr r)).run = (fun u ↦ (u, [⟨r, u⟩])) <$>
            simulateQ hashKH (S.sign sk r) := by
        simp [signingOracleKH]
      have h3' : ((QueryImpl.ofLift RandomPermutationOracles (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) +
          loggedSigningOracleWithHash S sk) (.inr r)).run = (fun u ↦ (u, [⟨r, u⟩])) <$>
            simulateQ schemeHashOverPermutation (S.sign sk r) := by
        simp [loggedSigningOracleWithHash]
      rw [h3, simulateQ_map, simulateQ_expand_hashKH, expandS, simulateQ_spec_query, h3']
  simp only [forgeryGameWithHash, rpmGameH, simulateQ_bind, simulateQ_pure, simulateQ_expand_hashKH, hmid,
    simulateQ_expandS_embedS]
  rw [simulateQ_liftM_of_coins _ (fun n ↦ rfl)]

end SufCma

end Common
