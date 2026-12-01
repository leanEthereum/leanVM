/-
  Guest.EndRpm

  The aggregation guest's theorems that involve an adversary, in the random-permutation model:
  `MemoryAggregateSound` (`AggregateSound` of `Guest/Statement/Corollaries.lean` for a decoder of
  memories) for the deployed bytecode and the decoder
  `decode`, and the guest's completeness composed with the protocol's.
-/

module

public import Guest.EndFinal
public import Guest.Complete
public import Zkvm.EndToEnd.LeanVMRpm
public import Zkvm.EndToEnd.KnowledgeSoundness
public import Zkvm.Prover.Complete
public import Guest.Statement.LeanVmGuest
public import Guest.Statement.Corollaries
public import Common.Transfer
public import LeanXmss.Scheme
public import Sphincs.Statement.LeanSphincs
public import LeanDa.Scheme
public import Common.Statement.Fast.Keccak
public import FastFields.QuadExt
public import FastFields.FieldWords
public import Zkvm.Facts.Verifier
public import Zkvm.Facts.Limits
public import Zkvm.FiatShamir.WithHash
public import Guest.AcceptableChild
public import Guest.Facts.BytecodeShape

open Snark

@[expose] public section

/-!
# The guest in the random-permutation model

The guest's own theorems involve no oracle: `guest_knowledge` (every valid execution decodes),
`decode_binds` and `guest_complete` are about executions and the deployed Keccak. Here they are
composed with the protocol's theorems in the random-permutation model (`Zkvm/Statement/LeanVm.lean`,
`Zkvm/EndToEnd/LeanVMRpm.lean`):

* `aggregate_knowledge`: in the random-permutation experiment, the verifier accepts a proof of the
  guest from which no execution is extracted (`transcriptExtractor`, on the adversary's transcript), or
  the extracted one does not decode (`ExplainsPublicInput`), with probability at most
  `knowledgeSoundnessBound Q` for `Q` queries: `KnowledgeSoundness`
  (`knowledgeSoundness_holds`) and `guest_knowledge`.
* `aggregate_sound_outer : MemoryAggregateSound decode`: with `decode_binds`, an accepted
  aggregate's statement `s`, under the deployed seed and of the guest's shape, is the one the extracted execution decodes, with a witness holding it, or that
  execution's decoding and `s` give an explicit Keccak-256 collision, except with the same
  probability.
* `aggregate_complete_of`: a node within the budget has an execution of the guest whose honest
  proof the verifier rejects, in the random-permutation model, with probability at most
  `completenessError fuel + rpmError (completenessPermCalls fuel)` (`Prover.honestComp_complete`).
-/

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open scoped ENNReal

open OracleComp OracleSpec in
/-- **The outer verifier's acceptance explained, for a decoder of memories**: `AggregateSound`
(`Guest/Statement/Corollaries.lean`) with the decoding of the extracted execution read off its memory by
`decode` instead of output by a decoder program; `Guest/Cost/End/Decoder.lean` relates the two. -/
def MemoryAggregateSound (decode : MemoryDecoder)
    (extractor : StraightLineExtractor) : Prop :=
  ∀ (A : Snark.Adversary leanVmArgument.Statement) (Q : ℕ),
    Common.QueryCostAtMost A Common.permutationCallCost Q →
    Pr{let z ← leanVmArgument.knowledgeExperiment A}[∃ s : NodeStatement, z.accepted ∧ z.statement.1 = Guest.guestProgram ∧
      publicInputDigest z.statement.2 = statementDigest (deployedSeed Guest.guestProgram) s ∧
      s.deferredClaim.HasBytecodeShape (bytecodeWords Guest.guestProgram) ∧
      ¬ ∃ t, extractor z.statement z.transcript z.proof = some t ∧
        ExplainsStatement s (decode t.memory)] ≤
      knowledgeSoundnessBound Q

end LeanVM.Node

namespace LeanVM.Guest.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Check LeanVM.Node
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Functions LeanVM.Guest.Functions.Digest
open LeanVM.Guest.Binding
open scoped ENNReal

variable {W : Val → Reader → FrameMap → NodeWitness}

/-- **The aggregate's soundness, its witness named**, for any decoder `dec` of which
`MemoryGuestKnowledge` holds: in the random-permutation experiment, the verifier accepts a proof of
the guest from which no execution is extracted, or the extracted one does not decode by `dec`
(`ExplainsPublicInput`), with probability at most the bound of `KnowledgeSoundness`. -/
theorem aggregate_knowledge_dec {dec : MemoryDecoder} (h : MemoryGuestKnowledge dec)
    (A : Snark.Adversary leanVmArgument.Statement) (Q : ℕ)
    (hA : Common.QueryCostAtMost A Common.permutationCallCost Q) :
    Pr{let z ← leanVmArgument.knowledgeExperiment A}[z.accepted ∧ z.statement.1 = guestProgram ∧
      ¬ ∃ t, transcriptExtractor z.statement z.transcript z.proof = some t ∧
        ExplainsPublicInput z.statement.2 (dec t.memory)] ≤
      knowledgeSoundnessBound Q := by
  refine le_trans (prEvent_mono _ _ _ ?_) (knowledgeSoundness_holds A Q hA)
  rintro ⟨⟨prog, input⟩, π, b, T⟩ ⟨hb, hprog, hno⟩
  dsimp only at hprog
  subst hprog
  refine ⟨hb, ?_⟩
  rintro ⟨t, hx, hv, hl⟩
  exact hno ⟨t, hx, h input t hv hl⟩

/-- **The aggregate's soundness, its witness named**, for `main`'s witness function `W`. -/
theorem aggregate_knowledge_of (h : SoundHyps W) (A : Snark.Adversary leanVmArgument.Statement) (Q : ℕ)
    (hA : Common.QueryCostAtMost A Common.permutationCallCost Q) :
    Pr{let z ← leanVmArgument.knowledgeExperiment A}[z.accepted ∧ z.statement.1 = guestProgram ∧
      ¬ ∃ t, transcriptExtractor z.statement z.transcript z.proof = some t ∧
        ExplainsPublicInput z.statement.2 (decodeWith W t.memory)] ≤
      knowledgeSoundnessBound Q :=
  aggregate_knowledge_dec (guest_knowledge_of h) A Q hA

/-- **What the outer verifier's acceptance establishes** (`MemoryAggregateSound`), in the
random-permutation model, for any decoder `dec` of which `MemoryGuestKnowledge` holds: except with
probability the bound of `KnowledgeSoundness`, an accepted aggregate's statement `s`, under the
deployed seed and of the guest's shape, is the one the execution the extractor reads off the proof
and the transcript decodes, with a witness holding it, or that execution's decoding and `s` give an
explicit Keccak-256 collision. -/
theorem aggregate_sound_outer_dec {dec : MemoryDecoder} (h : MemoryGuestKnowledge dec) :
    MemoryAggregateSound dec transcriptExtractor := by
  intro A Q hA
  refine le_trans (prEvent_mono _ _ _ ?_) (aggregate_knowledge_dec h A Q hA)
  rintro z ⟨s, hb, hprog, hpub, hs, hno⟩
  refine ⟨hb, hprog, ?_⟩
  rintro ⟨t, hx, hd, hrel⟩
  refine hno ⟨t, hx, ?_⟩
  rcases decoded_binds hs hrel.hasBytecodeShape hpub hd with ⟨h1, h2⟩ | hc
  · exact Or.inl ⟨h1, h2, h1 ▸ h2 ▸ hrel⟩
  · exact Or.inr hc

/-- **What the outer verifier's acceptance establishes** (`MemoryAggregateSound`), for `main`'s
witness function `W`. -/
theorem aggregate_sound_outer_of (h : SoundHyps W) :
    MemoryAggregateSound (decodeWith W) transcriptExtractor :=
  aggregate_sound_outer_dec (guest_knowledge_of h)

/-- **What the outer verifier's acceptance establishes**, from the bytecode level and `verify_sub`'s
statement. -/
theorem aggregate_sound_outer_V {piOf : Reader → Val → FrameMap → Iop.Proof} (hb2 : BytecodeSoundL)
    (hv : Functions.Main.SubSoundW bytecode piOf) :
    MemoryAggregateSound (decodeV piOf) transcriptExtractor :=
  aggregate_sound_outer_of (soundHyps_of_sub hb2 hv)

/-- **The aggregate's soundness, its witness named**, for the deployed guest and its decoder: in
the random-permutation experiment, the verifier accepts a proof of the guest from which no
execution is extracted, or the extracted one does not decode (`ExplainsPublicInput`), with probability at
most `knowledgeSoundnessBound Q`. -/
theorem aggregate_knowledge (A : Snark.Adversary leanVmArgument.Statement) (Q : ℕ)
    (hA : Common.QueryCostAtMost A Common.permutationCallCost Q) :
    Pr{let z ← leanVmArgument.knowledgeExperiment A}[z.accepted ∧ z.statement.1 = guestProgram ∧
      ¬ ∃ t, transcriptExtractor z.statement z.transcript z.proof = some t ∧
        ExplainsPublicInput z.statement.2 (decode t.memory)] ≤
      knowledgeSoundnessBound Q :=
  aggregate_knowledge_dec guest_knowledge A Q hA

/-- **What the outer verifier's acceptance establishes** (`MemoryAggregateSound`), for the deployed
guest and its decoder, in the random-permutation model: except with probability
`knowledgeSoundnessBound Q`, an accepted aggregate's statement `s`, under
the deployed seed and of the guest's shape, is the one the execution the
extractor reads off the proof and the adversary's transcript (one is extracted) decodes, with a
witness holding it, or that execution's decoding and `s` give an explicit Keccak-256 collision. -/
theorem aggregate_sound_outer :
    MemoryAggregateSound decode transcriptExtractor :=
  aggregate_sound_outer_dec guest_knowledge

/-- **The guest's completeness in the random-permutation model**: under the hypotheses, there is
an execution of the guest on the statement's digest whose honest proof, at an inverse rate `2^ρ`,
`1 ≤ ρ ≤ 4`, and a fuel of at most `2^64` nonces, the verifier rejects with probability at most
`completenessError fuel + rpmError (completenessPermCalls fuel)` (`Prover.honestComp_complete`). -/
theorem aggregate_complete_of {budget : NodeStatement → NodeWitness → ℕ}
    (h : GuestComplete budget) {seed : Digest256} {s : NodeStatement} {w : NodeWitness}
    (hrel : NodeRelation bytecode seed s w) (hlim : GuestLimits s w)
    (hok : ChildrenOk bytecode seed w) (hbudget : budget s w ≤ 2 ^ 30) :
    ∃ t : Execution guestProgram, ValidExecution guestProgram (publicInputOf (statementDigest seed s)) t ∧
      ∀ ρ fuel, 1 ≤ ρ ∧ ρ ≤ 4 → fuel ≤ 2 ^ 64 →
        Pr{let v ← verifierCompletenessExperimentWithHash
            (fun prog input t ρ fuel ↦
              some <$> LeanVM.Protocol.EndToEnd.Complete.honestComp prog input t ρ fuel)
            guestProgram (publicInputOf (statementDigest seed s)) t ρ fuel}[v = false] ≤
          completenessError fuel + rpmError (completenessPermCalls fuel) := by
  obtain ⟨t, hv, hsz⟩ := h seed s w hrel hlim hok hbudget
  exact ⟨t, hv, fun _ _ hρ hfuel ↦
    Prover.honestComp_complete hv (withinLimits_of_committedSize hv.1 hsz) (by omega) hρ hfuel⟩

end LeanVM.Guest.End

end
