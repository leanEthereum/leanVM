module

public import LeanSphincs.Proof.LazyRun.Expose
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic

@[expose] public section

/-! Events of the refined classification for small budgets. A cached hit is a first-order event unless
its input is a FORS leaf, or a chain step that is not at or above the prepared word of a retained
key: hits of those inputs are forgery events only in pairs. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.HiddenBridge

variable [Params]

open Concrete HiddenGraph

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable


section Events

variable (parameter : PublicParameter) (results : OtsKey → Option (Counter × Encoding))
  (table : HiddenGraph.Table) (cache : QueryCache HashSpec)

def chainInput (key : OtsKey) (chain : ChainIndex) (step : ChainStep) (payload : Digest) : HashInput :=
  tweakableHashInput parameter (.chain key.1 key.2.1 key.2.2 chain step) (bytesLE hashBytes payload)

def fleafInput (index : Index) (κ : FTree) (leaf : FLeaf) (payload : Digest) : HashInput :=
  tweakableHashInput parameter (.forsLeaf index κ leaf) (bytesLE hashBytes payload)

/-- Inputs whose single hit is no forgery event: a FORS leaf, and a chain step other than a step of
a retained key at or above its prepared word. -/
def SecondOrderInput (input : HashInput) : Prop :=
  (∃ (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex) (step : ChainStep) (payload : Digest),
    input = tweakableHashInput parameter (.chain lay tree leaf chain step) (bytesLE hashBytes payload) ∧
    ¬(PrunedGraph.KeyActive lay tree leaf ∧
      (preparedWord results (lay, tree, leaf) chain).val ≤ step.val)) ∨
  ∃ index κ leaf payload, input = fleafInput parameter index κ leaf payload

/-- First-order targets. -/
noncomputable def targetsA (tab : TargetAssignment.Table) (input : HashInput) : Finset Digest :=
  if SecondOrderInput parameter results input then ∅ else TargetAssignment.targets parameter tab input

def chainValue (key : OtsKey) (chain : ChainIndex) (position : Digit) : Digest :=
  table (.chain key.1 key.2.1 key.2.2 chain position)

/-- The table value at the prepared word: the frontier. -/
noncomputable def frontierValue (key : OtsKey) (chain : ChainIndex) : Digest :=
  chainValue table key chain (preparedWord results key chain)

/-- A cached step just below the word, from a non-canonical payload, reaches the frontier. -/
def ContactAt (key : OtsKey) (chain : ChainIndex) : Prop :=
  ∃ (step : ChainStep) (payload : Digest) (answer : HashOutput),
    step.val + 1 = (preparedWord results key chain).val ∧
    payload ≠ chainValue table key chain ⟨step.val, by have := step.isLt; omega⟩ ∧
    cache (chainInput parameter key chain step payload) = some answer ∧
    truncateHash answer = frontierValue results table key chain

/-- Two cached consecutive steps below the word reach the frontier. -/
def TwoEdgeAt (key : OtsKey) (chain : ChainIndex) : Prop :=
  ∃ (first second : ChainStep) (payload : Digest) (answer answer' : HashOutput),
    first.val + 1 = second.val ∧ second.val + 1 = (preparedWord results key chain).val ∧
    cache (chainInput parameter key chain first payload) = some answer ∧
    cache (chainInput parameter key chain second (truncateHash answer)) = some answer' ∧
    truncateHash answer' = frontierValue results table key chain

/-- A cached encoding answer of the key decodes to a unit neighbor lowering the chain. -/
def MarkerAt (key : OtsKey) (chain : ChainIndex) : Prop :=
  ∃ (message : HashInput) (counter : Counter) (answer : HashOutput) (candidate : Encoding),
    message.length = hashBytes ∧ cache (Wots.encodingInput parameter key.1 key.2.1 key.2.2 message counter) = some answer ∧
    TargetSum.decodeOutput answer = some candidate ∧
    EncodingCode.UnitNeighborAt (preparedWord results key) candidate chain

def WotsEventAt (key : OtsKey) : Prop :=
  (∃ chain, TwoEdgeAt parameter results table cache key chain) ∨
  (∃ chain, ContactAt parameter results table cache key chain ∧ MarkerAt parameter results cache key chain) ∨
  ∃ chain chain', chain ≠ chain' ∧ ContactAt parameter results table cache key chain ∧
    ContactAt parameter results table cache key chain'

def WotsEvent : Prop :=
  ∃ key : OtsKey, PrunedGraph.KeyActive key.1 key.2.1 key.2.2 ∧
    WotsEventAt parameter results table cache key

/-- A cached FORS leaf answer from a non-canonical secret equals the canonical leaf value. -/
def FContactAt (index : Index) (κ : FTree) (leaf : FLeaf) : Prop :=
  ∃ (payload : Digest) (answer : HashOutput), payload ≠ table (.fors index κ leaf 0) ∧
    cache (fleafInput parameter index κ leaf payload) = some answer ∧
    truncateHash answer = table (.fors index κ leaf 1)

def RevealedContact (reveals : List Coordinate) : Prop :=
  ∃ index κ leaf, Coordinate.fors index κ leaf 0 ∈ reveals ∧ FContactAt parameter table cache index κ leaf

def TwoForsContacts : Prop :=
  ∃ index κ leaf κ' leaf', (κ, leaf) ≠ (κ', leaf') ∧
    FContactAt parameter table cache index κ leaf ∧ FContactAt parameter table cache index κ' leaf'

/-- A cached, landed, unsigned forgery digest covered at every tree but one, which is contacted at a leaf whose
sibling's secret was revealed. -/
def ForsNear (root : Digest) (outcome : Outcome) (reveals : List Coordinate) : Prop :=
  SigningTranscript.Valid outcome.2.1 ∧
  ∃ digest, cachedDigest cache parameter root outcome.1.message outcome.1.signature.randomness = some digest ∧
    Landed (digestIndex digest) ∧
    (∀ entry ∈ outcome.2.1, ∀ signature, entry.2 = some signature →
      ¬(entry.1 = outcome.1.message ∧ signature.randomness = outcome.1.signature.randomness)) ∧
    ∃ κ, FContactAt parameter table cache (digestIndex digest) κ (digestLeaves digest κ) ∧
      sib (digestLeaves digest κ) ∈ revealedSet reveals (digestIndex digest) κ ∧
      ∀ κ' ≠ κ, TreeCov (revealedSet reveals) (fullDigestView digest) κ'

end Events

/-- The refined bad event of one table. -/
def badA (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (results : OtsKey → Option (Counter × Encoding)) (table : Coordinate → Digest)
    (v : ((Option HiddenBridge.Outcome × List Coordinate) × List (HiddenCost.Entry HashInput)) × QueryCache HashSpec) :
    Prop :=
  CacheMatch.Bad (targetsA (truncateHash keyOutput) results
      (compTable keyOutput fixed highs remaining table results)) v.2 ∨
    WotsEvent (truncateHash keyOutput) results table v.2 ∨
    RevealedContact (truncateHash keyOutput) table v.2 v.1.1.2 ∨
    TwoForsContacts (truncateHash keyOutput) table v.2 ∨
    ∃ outcome, v.1.1.1 = some outcome ∧
      (ForsNear (truncateHash keyOutput) table v.2 (sampleData keyOutput fixed highs remaining).root
          outcome v.1.1.2 ∨
        ForsCover (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining).root
          outcome v.1.1.2 v.2)

end leanSphincs.Security.HiddenBridge
