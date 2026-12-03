module

public import FORS.Scheme.RandomOracle
public import FORS.GraphView.Position
public import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable
public import VCVio.OracleComp.QueryTracking.QueryBound
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.QueryTracking.RandomOracle.DeferredSampling

-- FORS/GraphView/Secrets.lean
section

@[expose] public section

section

/-!
A hash output as its low 128 bits (the digest the scheme keeps) and its unused high bits
(`combine`, `split_combine`, `combine_split`), so a sampled output can be split without losing the
part the adversary sees. Adapted from leanVM's OtsPrefixOracle.
-/

open OracleComp OracleSpec

namespace FORS.Security.Prefix

variable [Params]
open Concrete

abbrev High := BitVec (hashOutputBits - digestBits)

noncomputable def combine (low : Digest) (high : High) : HashOutput :=
  (splitHashOutputEquiv digestBits (by decide)).symm (low, high)

theorem split_combine (low : Digest) (high : High) :
    splitHashOutput digestBits (combine low high) = (low, high) :=
  (splitHashOutputEquiv digestBits (by decide)).apply_symm_apply (low, high)

theorem truncate_combine (low : Digest) (high : High) : truncateHash (combine low high) = low :=
  congrArg Prod.fst (split_combine low high)

theorem combine_split (output : HashOutput) :
    combine (truncateHash output) (splitHashOutput digestBits output).2 = output :=
  (splitHashOutputEquiv digestBits (by decide)).symm_apply_apply output

end FORS.Security.Prefix

end

section

/-!
Chain addresses, secret tables indexed by them, the address of a selected prefix segment, and
secret tables whose selected coordinate is erased. Adapted from leanVM's OtsPrefixSecretSampling.
-/

open OracleComp OracleSpec

namespace FORS.Security.Prefix

variable [Params]

attribute [local instance] Classical.propDecidable

abbrev ChainAddress := Layer × TreeIndex × LeafIndex × ChainIndex
abbrev Secrets := ChainAddress → Digest

end FORS.Security.Prefix

end

section

/-!
The predicate that counts source hash calls and the fixed-function source world (`fixedHashWorld`:
fresh private draws and a supplied hash function).
-/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.Prefix

variable [Params]

/-- Source-side hash calls, excluding private uniform samples. -/
def SourceHash : OracleWorld.Domain → Prop
  | .inl _ => False
  | .inr _ => True

instance (input : OracleWorld.Domain) : Decidable (SourceHash input) := by
  cases input <;> unfold SourceHash <;> infer_instance

/-- Fresh private uniform sampling together with a supplied fixed hash function. -/
noncomputable def fixedHashWorld (outside : QueryImpl HashSpec Id) : QueryImpl OracleWorld PMF
  | .inl _sample => Cslib.Probability.PMF.uniformOfFintype _
  | .inr bytes => PMF.pure (outside bytes)

end FORS.Security.Prefix

end

section

/-! The chain secrets derived from the seed, as a table indexed by chain addresses. -/

open OracleComp OracleSpec

namespace FORS.Security.Prefix

variable [Params]
open Concrete

def derivedSecrets (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (seed : MasterSeed) : Secrets :=
  fun (lay, tree, leaf, chain) =>
    evalWithAnswerFn f (Seeded.otsStart parameter lay tree leaf chain seed : OracleComp HashSpec Digest)

end FORS.Security.Prefix

end

section

/-! The first successful encoding of a counter search (`firstEncoding`), which is what the honest
one-time signer computes. -/

open OracleComp OracleSpec

namespace FORS.Security.Prefix

variable [Params]
open Concrete

attribute [local instance] Classical.propDecidable
attribute [local irreducible] encodingAttemptLimit Seeded.treePath Seeded.forsNode chainWalk

/-- The actual least successful encoding search; its counter remains a 32-bit value. -/
noncomputable def firstEncoding (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput) :
    Nat → Nat → Option (Counter × Encoding)
  | 0, _ => none
  | attempts + 1, counter =>
      match evalWithAnswerFn f (encode parameter lay tree leaf message (BitVec.ofNat counterBits counter) :
          OracleComp HashSpec (Option Encoding)) with
      | some word => some (BitVec.ofNat counterBits counter, word)
      | none => firstEncoding f parameter lay tree leaf message attempts (counter + 1)

theorem otsSignFrom_eq_firstEncoding (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (seed : MasterSeed) (message : HashInput)
    (attempts start : Nat) :
    evalWithAnswerFn f (Seeded.otsSignFrom parameter lay tree leaf seed message attempts start :
      OracleComp HashSpec (Option (Counter × (ChainIndex → Digest)))) =
    (firstEncoding f parameter lay tree leaf message attempts start).map (fun pair =>
      (pair.1, fun chain => evalWithAnswerFn f (chainWalk parameter lay tree leaf chain 0
        (pair.2 chain).val (derivedSecrets f parameter seed (lay, tree, leaf, chain)) :
        OracleComp HashSpec Digest))) := by
  induction attempts generalizing start with
  | zero => rfl
  | succ attempts ih =>
      cases hencode : evalWithAnswerFn f
          (encode parameter lay tree leaf message (BitVec.ofNat counterBits start) :
            OracleComp HashSpec (Option Encoding)) with
      | none =>
          simp only [Seeded.otsSignFrom, evalWithAnswerFn_bind, firstEncoding, hencode]
          exact ih (start + 1)
      | some word =>
          simp only [Seeded.otsSignFrom, evalWithAnswerFn_bind, firstEncoding, hencode,
            Completeness.eval_sequenceFin, Completeness.eval_otsSecrets, Completeness.otsSecret,
            evalWithAnswerFn_pure, Option.map_some, derivedSecrets]

end FORS.Security.Prefix

end

section

/-! Hash-only evaluation inside the private-sampling interpreter is deterministic. -/

open OracleComp OracleSpec

namespace FORS.Security.Prefix

variable [Params]
open Concrete

attribute [local irreducible] encodingAttemptLimit digestAttemptLimit Seeded.signLayer
  Seeded.forsOpen Seeded.forsKey sequenceFin chainWalk

/-- Hash-only evaluation inside the private-sampling interpreter is deterministic. -/
theorem fixedHashWorld_lift_hash (f : QueryImpl HashSpec Id) {α : Type}
    (computation : OracleComp HashSpec α) :
    simulateQ (fixedHashWorld f) (liftM computation : OracleComp OracleWorld α) =
      PMF.pure (evalWithAnswerFn f computation) := by
  have hlift : simulateQ (fixedHashWorld f) (liftM computation : OracleComp OracleWorld α) =
      simulateQ (fun bytes => PMF.pure (f bytes) : QueryImpl HashSpec PMF) computation :=
    QueryImpl.simulateQ_liftComp_right_eq_of_apply (fixedHashWorld f)
      (fun bytes => PMF.pure (f bytes)) (fun _ => rfl) computation
  rw [hlift]
  clear hlift
  induction computation using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure, evalWithAnswerFn_pure]; rfl
  | query_bind input next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, evalWithAnswerFn_bind,
        show evalWithAnswerFn f (liftM (HashSpec.query input)) = f input from simulateQ_spec_query f input,
        ← PMF.monad_pure_eq_pure, pure_bind]
      exact ih (f input)

end FORS.Security.Prefix

end
end

end

-- FORS/GraphView/Targets.lean
section

@[expose] public section

section

/-!
Cached matches against fixed input-indexed target sets: a cache is bad when some cached answer
truncates into the target set of its input. Canonical inputs can be excluded by assigning them the
empty target set.
-/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.CacheMatch

variable [Params]

open Completeness

attribute [local instance] Classical.propDecidable

def Bad (targets : HashInput → Finset Digest) (cache : QueryCache HashSpec) : Prop :=
  ∃ input answer, cache input = some answer ∧ truncateHash answer ∈ targets input

end FORS.Security.CacheMatch

end

section

/-!
One structural target per exact serialized tweak. A canonical input is excluded from its own
target set; a surrogate target has no canonical input at the off-path node address. The table is
an explicit fixed reference: coupling a complete candidate graph to this table is separate.
-/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.TargetAssignment

variable [Params]

open Concrete Completeness

attribute [local instance] Classical.propDecidable

def atFields (parameter : PublicParameter) (input : HashInput) (fields : TweakFields) : Prop :=
  ∃ payload, input = bytesLE 16 parameter ++ fieldBytes fields ++ payload

theorem atFields_unique (parameter : PublicParameter) (input : HashInput)
    {left right : TweakFields} (hl : atFields parameter input left)
    (hr : atFields parameter input right) : left = right := by
  obtain ⟨l, hl⟩ := hl
  obtain ⟨r, hr⟩ := hr
  exact (fieldInput_injective (hl.symm.trans hr)).1

noncomputable def parseFields (parameter : PublicParameter) (input : HashInput) : Option TweakFields :=
  if h : ∃ fields, atFields parameter input fields then some h.choose else none

theorem parseFields_some_iff (parameter : PublicParameter) (input : HashInput) (fields : TweakFields) :
    parseFields parameter input = some fields ↔ atFields parameter input fields := by
  rw [parseFields]
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · rintro rfl; exact h.choose_spec
    · intro hf; exact atFields_unique parameter input h.choose_spec hf
  · rename_i h
    constructor
    · intro heq; cases heq
    · intro hf; exact False.elim (h ⟨fields, hf⟩)

theorem parseFields_tweakable (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    parseFields parameter (tweakableHashInput parameter domain payload) =
      some (hashDomainFields domain) :=
  (parseFields_some_iff _ _ _).2 ⟨payload, rfl⟩

structure Entry where
  canonicalInput : Option HashInput
  value : Digest

abbrev Table := TweakFields → Option Entry

noncomputable def targets (parameter : PublicParameter) (table : Table) (input : HashInput) : Finset Digest :=
  match parseFields parameter input with
  | none => ∅
  | some fields => match table fields with
    | none => ∅
    | some entry => if entry.canonicalInput = some input then ∅ else {entry.value}

theorem targets_at_entry (parameter : PublicParameter) (table : Table) (domain : HashDomain)
    (payload : HashInput) (entry : Entry) (hentry : table (hashDomainFields domain) = some entry) :
    targets parameter table (tweakableHashInput parameter domain payload) =
      if entry.canonicalInput = some (tweakableHashInput parameter domain payload) then ∅ else {entry.value} := by
  simp only [targets, parseFields_tweakable, hentry]

theorem canonical_input_excluded (parameter : PublicParameter) (table : Table) (input : HashInput)
    (fields : TweakFields) (entry : Entry) (hfields : atFields parameter input fields)
    (hentry : table fields = some entry) (hcanonical : entry.canonicalInput = some input) :
    targets parameter table input = ∅ := by
  simp only [targets, (parseFields_some_iff parameter input fields).2 hfields, hentry,
    hcanonical, ↓reduceIte]

end FORS.Security.TargetAssignment

end
end

end

-- FORS/GraphView/Graph.lean
section

@[expose] public section

/-! Canonical structural graph preparation. The retained positions can be any subset;
positions omitted by pruning retain their initial labels (in particular surrogate values).
Graph edges carry the scheme's exact inputs. -/

open OracleComp OracleSpec

namespace FORS.Security.Graph

variable [Params]

open Concrete Completeness

abbrev CanonicalGraphLabels := Position → HashOutput

def canonicalGraphSlots
    (otsSecret : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
    (ftsSecret : ForsSecrets)
    (labels : CanonicalGraphLabels) : Position → List Digest
  | .chain lay tree leaf chain step =>
      if step.val = 0 then [otsSecret lay tree leaf chain]
      else (Position.chain lay tree leaf chain step).children.map (fun child => truncateHash (labels child))
  | .fleaf index κ lf => [ftsSecret index κ lf]
  | position => position.children.map (fun child => truncateHash (labels child))

def canonicalGraphInput (parameter : PublicParameter)
    (otsSecret : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
    (ftsSecret : ForsSecrets)
    (position : Position) (labels : CanonicalGraphLabels) : HashInput :=
  tweakableHashInput parameter position.domain
    ((canonicalGraphSlots otsSecret ftsSecret labels position).flatMap (bytesLE 16))

variable (parameter : PublicParameter)
  (otsSecret : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
  (ftsSecret : ForsSecrets)

theorem canonicalGraphInput_separated :
    ∀ left right : Position, left ≠ right → ∀ before after,
      canonicalGraphInput parameter otsSecret ftsSecret left before ≠
        canonicalGraphInput parameter otsSecret ftsSecret right after := by
  intro left right hne before after heq
  exact Position.input_separated parameter hne _ _ heq

theorem canonicalGraphInput_congr (position : Position) (left right : CanonicalGraphLabels)
    (hchildren : ∀ child ∈ position.children, truncateHash (left child) = truncateHash (right child)) :
    canonicalGraphInput parameter otsSecret ftsSecret position left =
      canonicalGraphInput parameter otsSecret ftsSecret position right := by
  have hmap := List.map_congr_left hchildren
  apply congrArg (fun values : List Digest =>
    tweakableHashInput parameter position.domain (values.flatMap (bytesLE 16)))
  cases position <;> simp only [canonicalGraphSlots] <;>
    first | exact hmap | (split_ifs <;> first | rfl | exact hmap)

noncomputable def graphOrder (active : Position → Prop) : List Position := by
  classical
  exact ((Finset.univ : Finset Position).filter active).toList.mergeSort
    (fun left right => decide (left.depth ≤ right.depth))

theorem graphOrder_nodup (active : Position → Prop) : (graphOrder active).Nodup := by
  classical
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

theorem mem_graphOrder (active : Position → Prop) (position : Position) :
    position ∈ graphOrder active ↔ active position := by
  classical
  rw [graphOrder, List.mem_mergeSort]
  simp

theorem graphOrder_sorted (active : Position → Prop) :
    (graphOrder active).Pairwise (fun left right => left.depth ≤ right.depth) := by
  classical
  have h := List.pairwise_mergeSort
    (le := fun left right : Position => decide (left.depth ≤ right.depth))
    (by intro a b c hab hbc; simp only [decide_eq_true_eq] at *; omega)
    (by intro a b; simp [Bool.or_eq_true]; omega)
    ((Finset.univ : Finset Position).filter active).toList
  simpa only [graphOrder, decide_eq_true_eq] using h

def prepare : List Position → CanonicalGraphLabels → OracleComp HashSpec CanonicalGraphLabels
  | [], labels => pure labels
  | position :: rest, labels => do
      let answer ← liftM (HashSpec.query (canonicalGraphInput parameter otsSecret ftsSecret position labels))
      prepare rest (Function.update labels position answer)

end FORS.Security.Graph
end

end

-- FORS/Classification/Reference.lean
section

@[expose] public section

section

/-! A valid WOTS reference exists even when the canonical encoding search fails.
The failure branch uses a fixed valid dummy word and has no exempt encoding input. -/

open OracleComp OracleSpec

namespace FORS.Security.ReferenceChoice

variable [Params]
open Concrete Completeness Prefix

attribute [local irreducible] firstEncoding encodingAttemptLimit Seeded.forsKey

def dummyWord : Encoding := fun _ => ⟨2, by decide⟩

theorem dummyWord_valid : TargetSum.Valid dummyWord := by decide

variable (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
  (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (referenceMessage : HashInput)

theorem firstEncoding_sound (attempts start : Nat) (counter : Counter) (word : Encoding)
    (h : firstEncoding f parameter lay tree leaf referenceMessage attempts start = some (counter, word)) :
    evalWithAnswerFn f (encode parameter lay tree leaf referenceMessage counter :
      OracleComp HashSpec (Option Encoding)) = some word := by
  induction attempts generalizing start with
  | zero => simp only [firstEncoding, reduceCtorEq] at h
  | succ attempts ih =>
      cases he : evalWithAnswerFn f
        (encode parameter lay tree leaf referenceMessage (BitVec.ofNat counterBits start) :
          OracleComp HashSpec (Option Encoding)) with
      | none =>
          simp only [firstEncoding, he] at h
          exact ih _ h
      | some found =>
          simp only [firstEncoding, he, Option.some.injEq, Prod.mk.injEq] at h
          simpa only [h.1, h.2] using he

noncomputable def selection : Option (Counter × Encoding) :=
  firstEncoding f parameter lay tree leaf referenceMessage encodingAttemptLimit 0

noncomputable def word : Encoding :=
  ((selection f parameter lay tree leaf referenceMessage).map Prod.snd).getD dummyWord

theorem word_of_some (counter : Counter) (chosen : Encoding)
    (h : selection f parameter lay tree leaf referenceMessage = some (counter, chosen)) :
    word f parameter lay tree leaf referenceMessage = chosen := by
  simp only [word, h, Option.map_some, Option.getD_some]

theorem word_of_none (h : selection f parameter lay tree leaf referenceMessage = none) :
    word f parameter lay tree leaf referenceMessage = dummyWord := by
  simp only [word, h, Option.map_none, Option.getD_none]

theorem word_valid : TargetSum.Valid (word f parameter lay tree leaf referenceMessage) := by
  cases h : selection f parameter lay tree leaf referenceMessage with
  | none => rw [word_of_none _ _ _ _ _ _ h]; exact dummyWord_valid
  | some pair =>
      rw [word_of_some _ _ _ _ _ _ pair.1 pair.2 h]
      exact EncodingCode.decode_valid (Wots.decode_of_encode f parameter lay tree leaf referenceMessage
        pair.1 pair.2 (firstEncoding_sound f parameter lay tree leaf referenceMessage
          encodingAttemptLimit 0 pair.1 pair.2 h))

noncomputable def exemptInput : Option HashInput :=
  (selection f parameter lay tree leaf referenceMessage).map fun pair =>
    Wots.encodingInput parameter lay tree leaf referenceMessage pair.1

noncomputable def target : Digest := pack (word f parameter lay tree leaf referenceMessage)

theorem target_decodes : TargetSum.decodeDigest (target f parameter lay tree leaf referenceMessage) =
    some (word f parameter lay tree leaf referenceMessage) :=
  decodeDigest_pack _ (word_valid f parameter lay tree leaf referenceMessage)

theorem same_word_target (message : HashInput) (counter : Counter)
    (h : evalWithAnswerFn f (encode parameter lay tree leaf message counter :
      OracleComp HashSpec (Option Encoding)) = some (word f parameter lay tree leaf referenceMessage)) :
    truncateHash (f (Wots.encodingInput parameter lay tree leaf message counter)) =
      target f parameter lay tree leaf referenceMessage :=
  EncodingCode.decode_some_injective
    (Wots.decode_of_encode f parameter lay tree leaf message counter _ h)
    (target_decodes f parameter lay tree leaf referenceMessage)

/-- One target per encoding tweak; the canonical successful input is its only exemption. The
message has 16 bytes, as every verifier's: this keeps the input away from the message-digest
inputs, which only a 32-byte message could spell. -/
def EncodingMatch (trace : List HashInput) : Prop :=
  ∃ message counter, message.length = 16 ∧
    exemptInput f parameter lay tree leaf referenceMessage ≠
      some (Wots.encodingInput parameter lay tree leaf message counter) ∧
    Wots.encodingInput parameter lay tree leaf message counter ∈ trace ∧
    truncateHash (f (Wots.encodingInput parameter lay tree leaf message counter)) =
      target f parameter lay tree leaf referenceMessage

/-- This classification needs no successful honest signature or counter at the leaf. If
canonical encoding exhausts, recovering the dummy word instead supplies an encoding match. -/
theorem otsLeaf_classification (secret : ChainIndex → Digest) (message : HashInput)
    (hmessage : message.length = 16) (counter : Counter) (values : ChainIndex → Digest) (candidate : Encoding) (trace : List HashInput)
    (hencode : evalWithAnswerFn f (encode parameter lay tree leaf message counter :
      OracleComp HashSpec (Option Encoding)) = some candidate)
    (hrun : ContainsRun f trace (otsLeaf parameter lay tree leaf message counter values))
    (hleaf : evalWithAnswerFn f (otsLeaf parameter lay tree leaf message counter values :
      OracleComp HashSpec (Option Digest)) = some (Wots.canonicalLeaf f parameter lay tree leaf secret)) :
    (∃ chosenCounter,
      selection f parameter lay tree leaf referenceMessage =
        some (chosenCounter, word f parameter lay tree leaf referenceMessage) ∧
      message = referenceMessage ∧ counter = chosenCounter ∧
      ∀ index, values index = Wots.frontier f parameter lay tree leaf
        (word f parameter lay tree leaf referenceMessage) secret index) ∨
    EncodingMatch f parameter lay tree leaf referenceMessage trace ∨
    Wots.LeafOutputMatch f parameter lay tree leaf secret trace ∨
    Wots.ChainException f parameter lay tree leaf
      (word f parameter lay tree leaf referenceMessage) secret trace := by
  rcases Wots.otsLeaf_classification f parameter lay tree leaf
      (word f parameter lay tree leaf referenceMessage) secret message hmessage counter values candidate trace
      (word_valid f parameter lay tree leaf referenceMessage) hencode hrun hleaf with
    ⟨hword, hvalues⟩ | hmatch | hchain
  · have ht := same_word_target f parameter lay tree leaf referenceMessage message counter
      (hword ▸ hencode)
    by_cases he : exemptInput f parameter lay tree leaf referenceMessage =
        some (Wots.encodingInput parameter lay tree leaf message counter)
    · cases hs : selection f parameter lay tree leaf referenceMessage with
      | none => simp only [exemptInput, hs, Option.map_none, reduceCtorEq] at he
      | some pair =>
          have hi : Wots.encodingInput parameter lay tree leaf referenceMessage pair.1 =
              Wots.encodingInput parameter lay tree leaf message counter := by
            simpa only [exemptInput, hs, Option.map_some, Option.some.injEq] using he
          obtain ⟨hm, hc⟩ := Wots.encodingInput_injective parameter lay tree leaf hi
          refine Or.inl ⟨pair.1, ?_, hm.symm, hc.symm, hvalues⟩
          rw [word_of_some f parameter lay tree leaf referenceMessage pair.1 pair.2 hs]
    · exact Or.inr (Or.inl ⟨message, counter, hmessage, he,
        hrun.bind_left _ (Wots.encode_query_mem f parameter lay tree leaf message counter), ht⟩)
  · exact Or.inr (Or.inr (Or.inl hmatch))
  · exact Or.inr (Or.inr (Or.inr hchain))

end FORS.Security.ReferenceChoice

end

section

/-! The reference WOTS word and counter chosen by the actual canonical encoding search at each key
of an index's path, defined also for unsigned keys and exhausted searches. -/

open OracleComp OracleSpec

namespace FORS.Security.SignatureWitness

variable [Params]
open Concrete

attribute [local irreducible] messageDigest forsRecover otsLeaf treeFold
  Seeded.forsKey Seeded.treeRoot Seeded.treePath chainWalk encode

/-- The reference word of the key of layer `lay` on the path of `leaf`. -/
noncomputable def chosenWord (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (leaf : Index) (lay : Layer) : Encoding :=
  ReferenceChoice.word f parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
    (canonicalMessage f parameter seed leaf lay)

/-- The reference counter of the key of layer `lay` on the path of `leaf`. -/
noncomputable def chosenCounter (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (leaf : Index) (lay : Layer) : Option Counter :=
  (ReferenceChoice.selection f parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
    (canonicalMessage f parameter seed leaf lay)).map Prod.fst

end FORS.Security.SignatureWitness

end
end

end

-- FORS/LazyRun/Reveal.lean
section

@[expose] public section

/-! Reveal/guess experiments on independently sampled candidate digest coordinates. The exposed
coordinates form a knowledge cache and `completion` samples the others uniformly; revealing a
coordinate commutes with that sampling, and one guessed value at an unexposed coordinate has exact
probability `2^-128`. This is exact uniform completion of the exposed cache, rather than an
assumption that a coordinate stays uniform after conditioning on earlier failed guesses. -/

open OracleComp OracleSpec ENNReal
namespace FORS.Security.HiddenReveal

variable [Params]
attribute [local instance] Classical.propDecidable

variable {ι : Type} [Fintype ι]
noncomputable local instance : DecidableEq ι := Classical.decEq ι
noncomputable local instance tableSampleable : SampleableType (ι → Digest) := SampleableType.ofFintype _

abbrev Knowledge (ι : Type) := QueryCache (ι →ₒ Digest)
noncomputable def completion (known : Knowledge ι) : ProbComp (ι → Digest) :=
  tableExtending known <$> ($ᵗ (ι → Digest) : ProbComp (ι → Digest))

omit [Fintype ι] in
theorem completion_known (known : Knowledge ι) (coordinate : ι) (value : Digest)
    (hknown : known coordinate = some value) (table : ι → Digest) :
    tableExtending known table coordinate = value := by simp [tableExtending, hknown]

/-- Revealing any selected coordinate commutes with sampling the remaining uniform table.
This includes the full residual table, so arbitrary adaptive continuations may follow. -/
theorem completion_reveal {α : Type} (known : Knowledge ι) (coordinate : ι)
    (next : Digest → (ι → Digest) → ProbComp α) :
    (completion known >>= fun table => next (table coordinate) table) =ᵈ (do
        let (value, known') ← (randomOracle (spec := ι →ₒ Digest) coordinate).run known
        completion known' >>= next value) := by
  cases hc : known coordinate with
  | some value =>
      rw [QueryImpl.withCaching_run_some _ hc, pure_bind]
      simp only [completion, bind_map_left, completion_known known coordinate value hc, EvalDistEq.refl]
  | none =>
      rw [QueryImpl.withCaching_run_none _ hc]
      simp only [completion, bind_map_left]
      let continuation := fun table : ι → Digest =>
        next (tableExtending known table coordinate) (tableExtending known table)
      change ($ᵗ (ι → Digest)) >>= continuation =ᵈ _
      refine (((uniformSample_bind_update_evalDistEq (D := ι) (R := Digest) coordinate).bind_left
        continuation).symm).trans ?_
      simp only [bind_assoc, pure_bind]
      refine EvalDistEq.bind_right _ fun value => EvalDistEq.bind_right _ fun table => ?_
      have heq : tableExtending known (Function.update table coordinate value) =
          tableExtending (known.cacheQuery coordinate value) table := by
        rw [tableExtending_cacheQuery, tableExtending_update_of_none known table hc]
      simp only [continuation, heq, tableExtending, hc, Function.update_self, Option.getD_none,
        EvalDistEq.refl]

/-- One guessed value at an unexposed coordinate has exact probability 2^-128. -/
theorem completion_guess (known : Knowledge ι) (coordinate : ι) (value : Digest)
    (hunknown : known coordinate = none) :
    Pr{let table ← completion known}[table coordinate = value] = 1 / (2 : ℝ≥0∞) ^ 128 := by
  rw [completion, prEvent_map]
  change Pr{let table ← ($ᵗ (ι → Digest) : ProbComp (ι → Digest))}[(known coordinate).getD (table coordinate) = value] = _
  simp only [hunknown, Option.getD_none]
  have h := uniformSample_bind_update_evalDistEq (D := ι) (R := Digest) coordinate
  have hmap := EvalDistEq.map h (fun table : ι → Digest => table coordinate)
  simp only [map_bind, map_pure, Function.update_self] at hmap
  have hdist : ((fun table : ι → Digest => table coordinate) <$> ($ᵗ (ι → Digest))) =ᵈ ($ᵗ Digest : ProbComp Digest) := by
    refine hmap.symm.trans ?_
    refine (EvalDistEq.bind_right _ fun u =>
      OracleComp.EvalDistEq.bind_const ($ᵗ (ι → Digest)) (pure u)).trans ?_
    rw [bind_pure]
  have h2 := hdist.prEvent_eq (· = value)
  simp only [prEvent_map] at h2
  rw [h2, SampleableType.prEvent_uniformSample_eq_singleton]
  rw [show Fintype.card Digest = 2 ^ 128 by simp [digestBits], Nat.cast_pow, Nat.cast_ofNat]
  simp only [one_div]

end FORS.Security.HiddenReveal
end

end

-- FORS/LazyRun/Rows.lean
section

@[expose] public section

/-! The generic stopped execution of an oracle whose canonical rows read one hidden digest
coordinate and expose one successor. Instantiating the parser later keeps all byte layouts
explicit without making the kernel unfold concrete cryptographic types here. -/
open OracleComp OracleSpec ENNReal
namespace FORS.Security.HiddenRows

variable [Params]
attribute [local instance] Classical.propDecidable

structure Model (D R A ι : Type) where
  parse : D → Option (A × Digest)
  incoming : A → ι
  outgoing : A → ι
  combine : A → Digest → R

variable {D R A ι : Type} [Fintype ι]
noncomputable local instance : DecidableEq ι := Classical.decEq _

/-- The high half of every canonical answer remains explicit and adversary visible. -/
noncomputable def answer (model : Model D R A ι) (table : (ι → Digest)) (outside : D → R) : D → R :=
  fun bytes => (model.parse bytes).elim (outside bytes) fun query =>
    if query.2 = table (model.incoming query.1) then
      model.combine query.1 (table (model.outgoing query.1))
    else outside bytes

def KnownAgrees (table : (ι → Digest)) (known : (HiddenReveal.Knowledge ι)) : Prop :=
  ∀ coordinate value, known coordinate = some value → table coordinate = value

omit [Fintype ι] in
theorem knownAgrees_completion (known : (HiddenReveal.Knowledge ι)) (table : (ι → Digest)) :
    KnownAgrees (tableExtending known table) known :=
  fun coordinate value hvalue => HiddenReveal.completion_known known coordinate value hvalue table

omit [Fintype ι] in
theorem KnownAgrees.reveal {table : (ι → Digest)} {known : (HiddenReveal.Knowledge ι)} (h : KnownAgrees table known)
    (coordinate : ι) :
    KnownAgrees table (known.cacheQuery coordinate (table coordinate)) := by
  intro other value hvalue
  by_cases heq : other = coordinate
  · subst other
    simpa only [QueryCache.cacheQuery_self, Option.some.injEq] using hvalue
  · rw [QueryCache.cacheQuery_of_ne _ _ heq] at hvalue
    exact h other value hvalue

/-- Privileged disclosures are explicit operations, so honest calls can reveal a signature's
frontier or FORS secret without being mistaken for an adversarial equality guess. -/
abbrev SourceSpec (D R ι : Type) := unifSpec + ((D →ₒ R) + (ι →ₒ Digest))

/-- Execute the actual programmed oracle, stopping immediately before an ordinary query
guesses any still-hidden canonical input. This is a concrete experiment, not an independence
assumption about the transcript. -/
noncomputable def stoppedStep {α : Type} (model : Model D R A ι)
    (table : (ι → Digest)) (outside : D → R)
    (source : (SourceSpec D R ι).Domain) (next : (SourceSpec D R ι).Range source → (HiddenReveal.Knowledge ι) → ProbComp (Option α))
    (known : (HiddenReveal.Knowledge ι)) : ProbComp (Option α) :=
  match source with
      | .inl draw => do
          let value ← liftM (unifSpec.query draw)
          next value known
      | .inr (.inr coordinate) =>
          next (table coordinate) (known.cacheQuery coordinate (table coordinate))
      | .inr (.inl bytes) =>
          match model.parse bytes with
          | none => next (answer model table outside bytes) known
          | some query =>
              let address := query.1
              let value := query.2
              if known (model.incoming address) = none ∧ value = table (model.incoming address) then
                pure none
              else if value = table (model.incoming address) then
                next (answer model table outside bytes)
                  (known.cacheQuery (model.outgoing address) (table (model.outgoing address)))
              else next (answer model table outside bytes) known

noncomputable def stopped {α : Type} (model : Model D R A ι) (table : (ι → Digest)) (outside : D → R)
    (computation : OracleComp (SourceSpec D R ι) α) : (HiddenReveal.Knowledge ι) → ProbComp (Option α) :=
  OracleComp.construct (fun value _ => pure (some value))
    (fun source _ next => stoppedStep model table outside source next) computation

section Equations
variable {α : Type} (model : Model D R A ι)
  (table : (ι → Digest)) (outside : D → R)
  (known : (HiddenReveal.Knowledge ι))

omit [Fintype ι] in
theorem stopped_private (draw : unifSpec.Domain)
    (next : unifSpec.Range draw → OracleComp (SourceSpec D R ι) α) :
    stopped model table outside (liftM ((SourceSpec D R ι).query (.inl draw)) >>= next) known =
      (liftM (unifSpec.query draw) >>= fun value =>
        stopped model table outside (next value) known) := rfl

omit [Fintype ι] in
theorem stopped_reveal (coordinate : ι) (next : Digest → OracleComp (SourceSpec D R ι) α) :
    stopped model table outside
      (liftM ((SourceSpec D R ι).query (.inr (.inr coordinate))) >>= next) known =
      stopped model table outside (next (table coordinate))
        (known.cacheQuery coordinate (table coordinate)) := rfl

omit [Fintype ι] in
theorem stopped_hash (bytes : D) (next : R → OracleComp (SourceSpec D R ι) α) :
    stopped model table outside (liftM ((SourceSpec D R ι).query (.inr (.inl bytes))) >>= next) known =
      match model.parse bytes with
      | none => stopped model table outside
          (next (answer model table outside bytes)) known
      | some query =>
          if known (model.incoming query.1) = none ∧ query.2 = table (model.incoming query.1) then
            pure none
          else if query.2 = table (model.incoming query.1) then
            stopped model table outside
              (next (answer model table outside bytes))
              (known.cacheQuery (model.outgoing query.1) (table (model.outgoing query.1)))
          else stopped model table outside
            (next (answer model table outside bytes)) known := by
  unfold stopped
  rw [OracleComp.construct_query_bind]
  rfl

end Equations

noncomputable def stoppedExperiment {α : Type} (model : Model D R A ι) (outside : D → R)
    (computation : OracleComp (SourceSpec D R ι) α) (known : (HiddenReveal.Knowledge ι)) : ProbComp (Option α) :=
  HiddenReveal.completion known >>= fun table => stopped model table outside computation known

end FORS.Security.HiddenRows
end

end

-- FORS/LazyRun/Cost.lean
section

@[expose] public section

/-! Original-cost instrumentation for the common hidden-coordinate comparison. Virtual
honest work has an explicit natural-number cost; ordinary raw queries each cost one, while
private draws and privileged disclosures are free. Every monitor can inspect this same trace.

An honest read (the third summand, inputs in `H`, read as the raw input `HonestInputs.toInput h`)
is a raw query the honest parties make: the comparison answers it like the raw query, but it costs
nothing and is not recorded, so a budget bounds the other parties' queries only. `H` defaults to
`Empty`: a computation without honest reads. -/

open OracleComp OracleSpec
namespace FORS.Security.HiddenCost

variable [Params]
attribute [local instance] Classical.propDecidable

/-- The raw input an honest read stands for. -/
class HonestInputs (H D : Type) where
  toInput : H → D

instance (D : Type) : HonestInputs Empty D := ⟨Empty.elim⟩

/-- An honest read of the raw input itself. -/
instance (D : Type) : HonestInputs D D := ⟨id⟩

abbrev SourceCostSpec (D R ι : Type) (H : Type := Empty) :=
  HiddenRows.SourceSpec D R ι + ((Nat →ₒ Unit) + (H →ₒ R))

/-! The lifts into `SourceCostSpec`, found once here: a search for them otherwise tries the
chains of `MonadLift`s through the sum's sub-specs at every lift. -/

omit [Params] in
instance liftProbCost {D R ι H : Type} : MonadLiftT ProbComp (OracleComp (SourceCostSpec D R ι H)) :=
  inferInstance

omit [Params] in
instance liftHashCost {D R ι H : Type} :
    MonadLiftT (OracleComp (D →ₒ R)) (OracleComp (SourceCostSpec D R ι H)) :=
  inferInstance

abbrev Entry (D : Type) := D ⊕ Nat

def sourceCost {D R ι H : Type} : (SourceCostSpec D R ι H).Domain → Nat
  | .inl (.inr (.inl _)) => 1
  | .inr (.inl amount) => amount
  | _ => 0

def recorded {D R ι H : Type} : (SourceCostSpec D R ι H).Domain → List (Entry D)
  | .inl (.inr (.inl input)) => [.inl input]
  | .inr (.inl amount) => [.inr amount]
  | _ => []

def entryCost {D : Type} : Entry D → Nat
  | .inl _ => 1
  | .inr amount => amount

def traceCost {D : Type} (entries : List (Entry D)) : Nat := (entries.map entryCost).sum

theorem traceCost_append {D : Type} (left right : List (Entry D)) :
    traceCost (left ++ right) = traceCost left + traceCost right := by simp [traceCost]

theorem recorded_cost {D R ι H : Type} (input : (SourceCostSpec D R ι H).Domain) :
    traceCost (recorded input) = sourceCost input := by
  cases input with
  | inl input => cases input with
    | inl draw => rfl
    | inr input => cases input <;> rfl
  | inr input => cases input with
    | inl amount => simp [traceCost, recorded, entryCost, sourceCost]
    | inr honest => rfl

def tick {D R ι H : Type} (amount : Nat) : OracleComp (SourceCostSpec D R ι H) Unit :=
  liftM ((SourceCostSpec D R ι H).query (.inr (.inl amount)))

def reveal {D R ι H : Type} (coordinate : ι) : OracleComp (SourceCostSpec D R ι H) Digest :=
  liftM ((SourceCostSpec D R ι H).query (.inl (.inr (.inr coordinate))))

/-- An honest read of `honest`: answered as the raw query `HonestInputs.toInput honest`, free. -/
def honestRead {D R ι H : Type} (honest : H) : OracleComp (SourceCostSpec D R ι H) R :=
  liftM ((SourceCostSpec D R ι H).query (.inr (.inr honest)))

def eraseQuery {D R ι H : Type} [HonestInputs H D] :
    QueryImpl (SourceCostSpec D R ι H) (OracleComp (HiddenRows.SourceSpec D R ι))
  | .inl input => liftM ((HiddenRows.SourceSpec D R ι).query input)
  | .inr (.inl _) => pure ()
  | .inr (.inr honest) =>
      liftM ((HiddenRows.SourceSpec D R ι).query (.inr (.inl (HonestInputs.toInput honest))))

def erase {D R ι H α : Type} [HonestInputs H D] (computation : OracleComp (SourceCostSpec D R ι H) α) :
    OracleComp (HiddenRows.SourceSpec D R ι) α := simulateQ eraseQuery computation

def trace {D R ι H α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α) :
    OracleComp (SourceCostSpec D R ι H) (α × List (Entry D)) :=
  OracleComp.construct (fun value => pure (value, []))
    (fun input _ next => do
      let value ← liftM ((SourceCostSpec D R ι H).query input)
      let result ← next value
      return (result.1, recorded input ++ result.2)) computation

theorem trace_pure {D R ι H α : Type} (value : α) :
    trace (pure value : OracleComp (SourceCostSpec D R ι H) α) = pure (value, []) := rfl

theorem trace_query_bind {D R ι H α : Type} (input : (SourceCostSpec D R ι H).Domain)
    (next : (SourceCostSpec D R ι H).Range input → OracleComp (SourceCostSpec D R ι H) α) :
    trace (liftM ((SourceCostSpec D R ι H).query input) >>= next) =
      (liftM ((SourceCostSpec D R ι H).query input) >>= fun value =>
        (fun result => (result.1, recorded input ++ result.2)) <$> trace (next value)) := by
  rw [trace, OracleComp.construct_query_bind]
  simp only [map_eq_bind_pure_comp]
  rfl

/-- A weighted cap stops before any query or compressed honest-work tick exceeds the
remaining original budget. This is used on the common comparison execution. -/
def cap {D R ι H α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α) :
    Nat → OracleComp (SourceCostSpec D R ι H) (Option α) :=
  OracleComp.construct (fun value _ => pure (some value))
    (fun input _ next budget =>
      if sourceCost input ≤ budget then do
        let value ← liftM ((SourceCostSpec D R ι H).query input)
        next value (budget - sourceCost input)
      else pure none) computation

end FORS.Security.HiddenCost
end

end

-- FORS/Reduction/ShortInputs.lean
section

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Every hash input of the honest algorithms and of the verifier has at most 2084 bytes (the largest,
`T_k` of 64 FORS roots, has 1072). Longer adversarial inputs never meet honest work, which lets them
be simulated privately. -/

open OracleComp OracleSpec

namespace FORS.Security.Short

variable [Params]

open Concrete

attribute [local irreducible] digestAttemptLimit encodingAttemptLimit

/-- A bound on the honest inputs: 16 parameter bytes, 32 address bytes and a payload of at most 2036
bytes. -/
def bound : Nat := 2084

def IsShort (input : HashInput) : Prop := input.length ≤ bound

instance : DecidablePred IsShort := fun input => inferInstanceAs (Decidable (input.length ≤ bound))

/-- Every hash query of the computation is short. -/
def Only {α : Type} (oa : OracleComp HashSpec α) : Prop :=
  oa.IsQueryBoundP (fun input => ¬IsShort input) 0

theorem Only.pure' {α : Type} (value : α) : Only (pure value : OracleComp HashSpec α) := trivial

theorem Only.bind {α β : Type} {oa : OracleComp HashSpec α} {next : α → OracleComp HashSpec β}
    (h : Only oa) (hnext : ∀ value, Only (next value)) : Only (oa >>= next) := by
  have := isQueryBoundP_bind (n := 0) (m := 0) h (fun value _ => hnext value)
  simpa [Only] using this

theorem Only.ite {α : Type} (condition : Prop) [Decidable condition]
    {left right : OracleComp HashSpec α} (hleft : Only left) (hright : Only right) :
    Only (if condition then left else right) := by
  split
  · exact hleft
  · exact hright

theorem Only.query {input : HashInput} (h : IsShort input) :
    Only (oracleHash input : OracleComp HashSpec HashOutput) := by
  simp only [Only, oracleHash, HasQuery.query]
  rw [isQueryBoundP_query_iff]
  intro hlong
  exact absurd h hlong

theorem Only.tweakableHash (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) (h : payload.length ≤ 2036) :
    Only (Concrete.tweakableHash parameter domain payload : OracleComp HashSpec Digest) := by
  unfold Concrete.tweakableHash
  refine Only.bind (Only.query ?_) (fun _ => Only.pure' _)
  simp only [IsShort, bound, tweakableHashInput_length]
  omega

theorem Only.derivePublicSeed (seed : MasterSeed) :
    Only (FORS.derivePublicSeed seed : OracleComp HashSpec PublicParameter) := by
  unfold FORS.derivePublicSeed
  refine Only.bind (Only.query ?_) (fun _ => Only.pure' _)
  simp [IsShort, bound, keySeedInput_length]

theorem Only.derivePrf (seed : MasterSeed) :
    Only (FORS.derivePrf seed : OracleComp HashSpec HashOutput) := by
  refine Only.query ?_
  simp [IsShort, bound, keySeedInput_length]

theorem Only.deriveKey (parameter : PublicParameter) (domain : KeygenDomain) (seed : MasterSeed) :
    Only (FORS.deriveKey parameter domain seed : OracleComp HashSpec Digest) := by
  unfold FORS.deriveKey
  refine Only.bind (Only.query ?_) (fun _ => Only.pure' _)
  simp [IsShort, bound, keygenHashInput_length]

theorem Only.sequenceFin {α : Type} {n : Nat} (computation : Fin n → OracleComp HashSpec α)
    (h : ∀ i, Only (computation i)) : Only (Concrete.sequenceFin computation) := by
  induction n with
  | zero => exact Only.pure' _
  | succ n ih =>
      rw [Concrete.sequenceFin]
      exact Only.bind (h 0) (fun _ => Only.bind (ih _ (fun i => h i.succ)) (fun _ => Only.pure' _))

theorem Only.chainWalk (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chainIdx : ChainIndex) (start : Nat) :
    ∀ steps value, Only (Concrete.chainWalk parameter lay tree leaf chainIdx start steps value :
      OracleComp HashSpec Digest)
  | 0, value => Only.pure' _
  | steps + 1, value => by
      rw [Concrete.chainWalk]
      refine Only.bind (Only.chainWalk parameter lay tree leaf chainIdx start steps value) ?_
      intro previous
      split
      · exact Only.tweakableHash _ _ _ (by rw [bytesLE_length]; omega)
      · exact Only.pure' _

theorem Only.leafHash (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (endpoints : ChainIndex → Digest) :
    Only (Concrete.leafHash parameter lay tree leaf endpoints : OracleComp HashSpec Digest) :=
  Only.tweakableHash _ _ _ (by rw [leafPayload_length]; omega)

/-- A layer's message is at most 1024 bytes (it is a 16-byte root). -/
def ShortMessage (message : HashInput) : Prop := message.length ≤ 1024

theorem shortMessage_root (root : Digest) : ShortMessage (rootPayload root) := by
  unfold ShortMessage rootPayload; rw [bytesLE_length]; omega

theorem Only.encode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) (hmsg : ShortMessage message) (counter : Counter) :
    Only (Concrete.encode parameter lay tree leaf message counter :
      OracleComp HashSpec (Option Encoding)) := by
  unfold Concrete.encode
  unfold ShortMessage at hmsg
  exact Only.bind (Only.tweakableHash _ _ _ (by simp [bytesBE_length]; omega))
    (fun _ => Only.pure' _)

theorem Only.otsLeaf (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) (hmsg : ShortMessage message) (counter : Counter)
    (values : ChainIndex → Digest) :
    Only (Concrete.otsLeaf parameter lay tree leaf message counter values :
      OracleComp HashSpec (Option Digest)) := by
  unfold Concrete.otsLeaf
  refine Only.bind (Only.encode _ _ _ _ _ hmsg _) ?_
  intro encoding
  cases encoding with
  | none => exact Only.pure' _
  | some encoding =>
      exact Only.bind (Only.sequenceFin _ fun chainIdx => Only.chainWalk _ _ _ _ _ _ _ _)
        (fun _ => Only.bind (Only.leafHash _ _ _ _ _) (fun _ => Only.pure' _))

theorem Only.treeFold (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (path : Nat → Digest) :
    ∀ levels value, Only (Concrete.treeFold parameter lay tree leaf path levels value :
      OracleComp HashSpec Digest)
  | 0, value => Only.pure' _
  | levels + 1, value => by
      rw [Concrete.treeFold]
      refine Only.bind (Only.treeFold parameter lay tree leaf path levels value) ?_
      intro current
      split <;> exact Only.tweakableHash _ _ _ (by rw [nodePayload_length]; omega)

theorem Only.forsLeafHash (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (secret : Digest) :
    Only (Concrete.forsLeafHash parameter index κ leaf secret : OracleComp HashSpec Digest) :=
  Only.tweakableHash _ _ _ (by rw [bytesLE_length]; omega)

theorem Only.forsFold (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (path : Fin forsHeight → Digest) :
    ∀ levels value, Only (Concrete.forsFold parameter index κ leaf path levels value :
      OracleComp HashSpec Digest)
  | 0, value => Only.pure' _
  | levels + 1, value => by
      rw [Concrete.forsFold]
      refine Only.bind (Only.forsFold parameter index κ leaf path levels value) ?_
      intro current
      dsimp only
      split_ifs
      · exact Only.tweakableHash _ _ _ (by rw [nodePayload_length]; omega)
      · exact Only.tweakableHash _ _ _ (by rw [nodePayload_length]; omega)
      · exact Only.pure' _

theorem Only.forsRecover (parameter : PublicParameter) (index : Index)
    (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) :
    Only (Concrete.forsRecover parameter index leaves opening : OracleComp HashSpec ForsKey) := by
  unfold Concrete.forsRecover Concrete.treeRecover
  exact Only.sequenceFin _ fun κ => Only.bind (Only.forsLeafHash _ _ _ _ _) (fun _ =>
    Only.forsFold _ _ _ _ _ _ _)

theorem Only.forsPublicKey (parameter : PublicParameter) (index : Index) (roots : ForsKey) :
    Only (Concrete.forsPublicKey parameter index roots : OracleComp HashSpec Digest) :=
  Only.tweakableHash _ _ _ (by rw [rootsPayload_length]; have := Params.forsTrees_le; omega)

theorem Only.messageDigestCall (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) (call : DigestCall) :
    Only (Concrete.messageDigestCall parameter root message randomness call :
      OracleComp HashSpec HashOutput) := by
  unfold Concrete.messageDigestCall
  apply Only.query
  simp only [IsShort, bound, messageDigestInput_length]
  omega

theorem Only.messageDigest (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) :
    Only (Concrete.messageDigest parameter root message randomness :
      OracleComp HashSpec MessageDigest) := by
  unfold Concrete.messageDigest
  exact Only.bind (Only.sequenceFin _ fun _ => Only.messageDigestCall _ _ _ _ _) (fun _ => Only.pure' _)

attribute [local irreducible] Concrete.treeFold Concrete.chainWalk
  Concrete.otsLeaf Concrete.forsRecover Concrete.messageDigest

theorem Only.verifyLayers (parameter : PublicParameter) (index : Index) (signature : Signature) :
    ∀ (n : Nat) (message : HashInput), ShortMessage message →
      Only (Concrete.verifyLayers parameter index signature n message :
        OracleComp HashSpec (Option Digest))
  | 0, _, _ => Only.pure' _
  | n + 1, message, hmsg => by
      rw [Concrete.verifyLayers]
      split
      · refine Only.bind (Only.otsLeaf _ _ _ _ _ hmsg _ _) ?_
        intro value
        cases value with
        | none => exact Only.pure' _
        | some value =>
            refine Only.bind (Only.treeFold _ _ _ _ _ _ value) (fun root => ?_)
            split
            · exact Only.pure' _
            · exact Only.verifyLayers parameter index signature n _ (shortMessage_root root)
      · exact Only.pure' _

theorem Only.verify (publicKey : PublicKey) (message : Message) (signature : Signature) :
    Only (Concrete.verify publicKey message signature : OracleComp HashSpec Bool) := by
  rw [verify_eq_layers]
  refine Only.bind (Only.messageDigest _ _ _ _) ?_
  intro digest
  refine Only.bind (Only.forsRecover _ _ _ _) ?_
  intro roots
  refine Only.bind (Only.forsPublicKey _ _ _) ?_
  intro key
  refine Only.bind (Only.verifyLayers _ _ _ _ _ (shortMessage_root key)) ?_
  intro value
  cases value <;> exact Only.pure' _

namespace Seeded
open FORS.Seeded

theorem Only.otsSecrets (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) :
    Only (otsSecrets parameter lay tree leaf seed :
      OracleComp HashSpec (ChainIndex → Digest)) :=
  Short.Only.sequenceFin _ fun _ => Short.Only.deriveKey _ _ _

theorem Only.oneTimePublicKey (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) :
    Only (oneTimePublicKey parameter lay tree leaf seed :
      OracleComp HashSpec (ChainIndex → Digest)) :=
  Short.Only.bind (Only.otsSecrets _ _ _ _ _) (fun _ =>
    Short.Only.sequenceFin _ fun _ => Short.Only.chainWalk _ _ _ _ _ _ _ _)

theorem Only.otsSignFrom (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) (message : HashInput) (hmsg : ShortMessage message) :
    ∀ attempts counter, Short.Only (otsSignFrom parameter lay tree leaf seed message attempts counter :
      OracleComp HashSpec (Option (Counter × (ChainIndex → Digest))))
  | 0, _ => Short.Only.pure' _
  | attempts + 1, counter => by
      rw [FORS.Seeded.otsSignFrom]
      refine Short.Only.bind (Short.Only.encode _ _ _ _ _ hmsg _) ?_
      intro encoding
      cases encoding with
      | none => exact Only.otsSignFrom parameter lay tree leaf seed message hmsg attempts (counter + 1)
      | some encoding =>
          exact Short.Only.bind (Only.otsSecrets _ _ _ _ _) (fun _ =>
            Short.Only.bind (Short.Only.sequenceFin _ fun _ => Short.Only.chainWalk _ _ _ _ _ _ _ _)
              (fun _ => Short.Only.pure' _))

theorem Only.treeNode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : ∀ level nodeIdx, Short.Only (treeNode parameter lay tree seed level nodeIdx :
      OracleComp HashSpec Digest)
  | 0, nodeIdx => by
      rw [FORS.Seeded.treeNode]
      exact Short.Only.bind (Only.oneTimePublicKey _ _ _ _ _) (fun _ => Short.Only.leafHash _ _ _ _ _)
  | level + 1, nodeIdx => by
      rw [FORS.Seeded.treeNode]
      exact Short.Only.bind (Only.treeNode parameter lay tree seed level _) (fun _ =>
        Short.Only.bind (Only.treeNode parameter lay tree seed level _) (fun _ =>
          Short.Only.tweakableHash _ _ _ (by rw [nodePayload_length]; omega)))

theorem Only.forsSecret (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (seed : MasterSeed) :
    Short.Only (forsSecret parameter index κ leaf seed : OracleComp HashSpec Digest) :=
  Short.Only.deriveKey _ _ _

theorem Only.forsNode (parameter : PublicParameter) (index : Index) (κ : FTree) (seed : MasterSeed) :
    ∀ level node, Short.Only (forsNode parameter index κ seed level node : OracleComp HashSpec Digest)
  | 0, node => by
      rw [FORS.Seeded.forsNode]
      exact Short.Only.bind (Only.forsSecret _ _ _ _ _) (fun _ => Short.Only.forsLeafHash _ _ _ _ _)
  | level + 1, node => by
      rw [FORS.Seeded.forsNode]
      refine Short.Only.bind (Only.forsNode parameter index κ seed level _) (fun _ =>
        Short.Only.bind (Only.forsNode parameter index κ seed level _) (fun _ => ?_))
      split
      · exact Short.Only.tweakableHash _ _ _ (by rw [nodePayload_length]; omega)
      · exact Short.Only.pure' _

theorem Only.forsOpen (parameter : PublicParameter) (index : Index) (leaves : FTree → FLeaf)
    (seed : MasterSeed) :
    Short.Only (forsOpen parameter index leaves seed : OracleComp HashSpec (FTree → TreeOpening)) := by
  unfold FORS.Seeded.forsOpen FORS.Seeded.treeOpen
  exact Short.Only.sequenceFin _ fun _ =>
    Short.Only.bind (Only.forsSecret _ _ _ _ _) (fun _ =>
      Short.Only.bind (Short.Only.sequenceFin _ fun _ => Only.forsNode _ _ _ _ _ _)
        (fun _ => Short.Only.pure' _))

theorem Only.surrogate (parameter : PublicParameter) (seed : MasterSeed) (level : Nat) :
    Short.Only (surrogate parameter seed level : OracleComp HashSpec Digest) := by
  unfold FORS.Seeded.surrogate
  split
  · exact Short.Only.deriveKey _ _ _
  · exact Short.Only.pure' _

theorem Only.spineNode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : ∀ steps, Short.Only (spineNode parameter lay tree seed steps :
      OracleComp HashSpec Digest)
  | 0 => by
      rw [FORS.Seeded.spineNode]
      exact Only.treeNode _ _ _ _ _ _
  | steps + 1 => by
      rw [FORS.Seeded.spineNode]
      refine Short.Only.bind (Only.spineNode parameter lay tree seed steps) (fun _ =>
        Short.Only.bind (Only.surrogate _ _ _) (fun _ => ?_))
      dsimp only
      exact Short.Only.ite _ (Short.Only.tweakableHash _ _ _ (by rw [nodePayload_length]; omega))
        (Short.Only.tweakableHash _ _ _ (by rw [nodePayload_length]; omega))

theorem Only.treeRoot (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : Short.Only (treeRoot parameter lay tree seed : OracleComp HashSpec Digest) :=
  Only.spineNode _ _ _ _ _

theorem Only.treePath (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) (leaf : LeafIndex) :
    Short.Only (treePath parameter lay tree seed leaf :
      OracleComp HashSpec (Fin (layerHeight lay) → Digest)) :=
  Short.Only.sequenceFin _ fun level => by
    split
    · exact Only.treeNode _ _ _ _ _ _
    · exact Only.surrogate _ _ _

theorem Only.keygenFromSeed (seed : MasterSeed) :
    Short.Only (keygenFromSeed seed : OracleComp HashSpec (PublicKey × SecretKey)) := by
  unfold FORS.Seeded.keygenFromSeed
  exact Short.Only.bind (Short.Only.derivePublicSeed _) (fun _ =>
    Short.Only.bind (Short.Only.derivePrf _) (fun _ =>
      Short.Only.bind (Only.treeRoot _ _ _ _) (fun _ => Short.Only.pure' _)))

theorem Only.keygen (seed : MasterSeed) :
    Short.Only (keygen seed : OracleComp HashSpec (PublicKey × SecretKey)) := by
  unfold FORS.Seeded.keygen
  exact Only.keygenFromSeed _

theorem Only.signAttempt (secretKey : SecretKey) (message : Message) (randomness : Randomness) :
    Short.Only (signAttempt secretKey message randomness : OracleComp HashSpec (Option Index)) := by
  unfold FORS.Seeded.signAttempt
  exact Short.Only.bind (Short.Only.messageDigestCall _ _ _ _ _) (fun _ =>
    Short.Only.ite _ (Short.Only.pure' _) (Short.Only.pure' _))

attribute [local irreducible] FORS.Seeded.treeNode FORS.Seeded.forsNode
  FORS.Seeded.otsSignFrom FORS.Seeded.forsKey
  FORS.Seeded.treePath

theorem Only.signLayerWith (secretKey : SecretKey) (index : Index) (lay : Layer)
    (message : HashInput) (hmsg : ShortMessage message) :
    Short.Only (signLayerWith secretKey index lay message :
      OracleComp HashSpec (Option (LayerSignature lay))) := by
  unfold FORS.Seeded.signLayerWith FORS.Seeded.otsSign
  refine Short.Only.bind (Only.otsSignFrom _ _ _ _ _ _ hmsg _ _) (fun result => ?_)
  rcases result with _ | ⟨counter, values⟩
  · exact Short.Only.pure' _
  · exact Short.Only.bind (Only.treePath _ _ _ _ _) (fun _ => Short.Only.pure' _)

theorem Only.layerRecover (parameter : PublicParameter) (index : Index) (lay : Layer)
    (message : HashInput) (hmsg : ShortMessage message) (part : LayerSignature lay) :
    Short.Only (layerRecover parameter index lay message part : OracleComp HashSpec (Option Digest)) := by
  unfold Concrete.layerRecover
  refine Short.Only.bind (Short.Only.otsLeaf _ _ _ _ _ hmsg _ _) (fun value => ?_)
  rcases value with _ | value
  · exact Short.Only.pure' _
  · exact Short.Only.bind (Short.Only.treeFold _ _ _ _ _ _ _) (fun _ => Short.Only.pure' _)

theorem Only.layerStep (secretKey : SecretKey) (index : Index) (lay : Layer) (below : Digest) :
    Short.Only (layerStep secretKey index lay below :
      OracleComp HashSpec (Option (LayerSignature lay × Digest))) := by
  unfold FORS.Seeded.layerStep
  refine Short.Only.bind (Only.signLayerWith _ _ _ _ (shortMessage_root below)) (fun part => ?_)
  rcases part with _ | part
  · exact Short.Only.pure' _
  · refine Short.Only.ite _ (Short.Only.pure' _) ?_
    refine Short.Only.bind (Only.layerRecover _ _ _ _ (shortMessage_root below) _) (fun root => ?_)
    rcases root with _ | root <;> exact Short.Only.pure' _

end Seeded

attribute [local irreducible] FORS.Seeded.signLayer FORS.Seeded.layerStep FORS.Seeded.forsOpen

theorem Only.sequenceThread {σ : Type} : ∀ {n : Nat} {α : Fin n → Type}
    {computation : (i : Fin n) → σ → OracleComp HashSpec (Option (α i × σ))},
    (∀ i state, Only (computation i state)) → ∀ state, Only (sequenceThread computation state)
  | 0, _, _, _, _ => Only.pure' _
  | _ + 1, α, computation, h, state => by
      unfold FORS.Concrete.sequenceThread
      refine Only.bind (h (Fin.last _) state) (fun last => ?_)
      rcases last with _ | ⟨last, next⟩
      · exact Only.pure' _
      · refine Only.bind (Only.sequenceThread (α := fun i => α i.castSucc)
          (fun i => h i.castSucc) next) (fun init => ?_)
        rcases init with _ | init <;> exact Only.pure' _

theorem Only.finishSign (secretKey : FORS.Seeded.SecretKey) (message : Message)
    (randomness : Randomness) :
    Only (Seeded.finishSign secretKey message randomness :
      OracleComp HashSpec (Option Signature)) := by
  unfold Seeded.finishSign
  refine Only.bind (Only.messageDigest _ _ _ _) (fun digest => ?_)
  dsimp only
  generalize digestIndex digest = index
  generalize digestLeaves digest = leaves
  refine Only.bind (Seeded.Only.forsOpen _ _ _ _) (fun opening => ?_)
  refine Only.bind (Only.forsRecover _ _ _ _) (fun roots => ?_)
  refine Only.bind (Only.forsPublicKey _ _ _) (fun forsKey => ?_)
  refine Only.bind (Only.sequenceThread (fun lay below => Seeded.Only.layerStep secretKey index lay below)
    forsKey) (fun layers => ?_)
  rcases layers with _ | layers <;> exact Only.pure' _

end FORS.Security.Short
end

end

-- FORS/Seed/Guess.lean
section

@[expose] public section

/-!
Exact seed-input parsing and hidden-seed guessing. An input names at most one seed, so it
names a uniform seed with probability at most `2^-256`. In the adaptive guessing experiment the
seed is sampled independently of the strategy's initial state and private randomness, and the
strategy learns only whether each selected input names that seed.
-/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.SeedGuess

variable [Params]

attribute [local instance] Classical.propDecidable

/-- This complete byte input names the given master seed: a derivation of it, or a hash of
`leanSPHINCS || seed || d` (`PK.seed` at `d = 0`, `SK.prf` at `d = 1`). -/
def SeedHit (input : HashInput) (seed : MasterSeed) : Prop :=
  (∃ parameter domain, keygenHashInput parameter domain seed = input) ∨ ∃ domain, keySeedInput seed domain = input

/-- An input names at most one 256-bit seed. -/
theorem seedHit_unique {input : HashInput} {seed seed' : MasterSeed}
    (h : SeedHit input seed) (h' : SeedHit input seed') : seed = seed' := by
  rcases h with ⟨parameter, domain, rfl⟩ | ⟨domain, rfl⟩ <;>
    rcases h' with ⟨parameter', domain', heq⟩ | ⟨domain', heq⟩
  · exact (keygenInput_injective heq.symm).2.2
  · exact absurd heq (keySeedInput_ne_keygenHashInput _ _ _ _ _)
  · exact absurd heq.symm (keySeedInput_ne_keygenHashInput _ _ _ _ _)
  · exact (bytesLE_injective (List.append_cancel_left (List.append_inj' heq rfl).1)).symm

/-- Exact logical parser for seed inputs. Invalid inputs produce `none`; valid inputs produce the
unique seed whose 32-byte little-endian serialization they carry. -/
noncomputable def parseSeed (input : HashInput) : Option MasterSeed :=
  if h : ∃ seed, SeedHit input seed then some (Classical.choose h) else none

theorem parseSeed_eq_some_iff (input : HashInput) (seed : MasterSeed) :
    parseSeed input = some seed ↔ SeedHit input seed := by
  classical
  unfold parseSeed
  split
  next h =>
    constructor
    · intro heq
      cases Option.some.inj heq
      exact Classical.choose_spec h
    · intro hseed
      exact congrArg some (seedHit_unique (Classical.choose_spec h) hseed)
  next h =>
    constructor
    · simp
    · intro hseed
      exact False.elim (h ⟨seed, hseed⟩)

/-- Each fixed byte input contributes at most one equality guess against a uniform hidden seed. -/
theorem seedHit_probability_le (input : HashInput) :
    Pr{let x ← sampleMasterSeed}[(SeedHit input) x] ≤ 1 / (2 : ℝ≥0∞) ^ 256 := by
  classical
  let := SampleableType.ofFintype MasterSeed
  rw [show sampleMasterSeed = ($ᵗ MasterSeed : ProbComp MasterSeed) from rfl,
    SampleableType.prEvent_uniformSample]
  have hcard : (Finset.univ.filter (SeedHit input)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro seed hseed seed' hseed'
    exact seedHit_unique (Finset.mem_filter.mp hseed).2 (Finset.mem_filter.mp hseed').2
  rw [show Fintype.card MasterSeed = 2 ^ 256 by simp, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.div_le_div_right (by exact_mod_cast hcard) _

end FORS.Security.SeedGuess
end

end

-- FORS/Seed/Model.lean
section

@[expose] public section

/-!
Seed-independent prepared key material and its exact full-output oracle programming interface.

A *secret* is the start of one WOTS+C chain, the secret of one FORS leaf or a surrogate; each is one
derivation, the first 16 bytes (`truncateHash`) of one hash of `SK.seed` at `PK.seed`. Besides the
secrets the seed gives two unaddressed hashes of `leanSPHINCS || SK.seed || d`: `PK.seed`, the first
16 bytes at `d = 0`, and `SK.prf`, the whole output at `d = 1`, which keys the randomizers.

The material holds the two key-seed outputs and one 256-bit value per secret: the full answers of
the programmed entries, including the high 128 bits that honest derivation discards. Only the
secrets' entries depend on the public parameter, the truncated parameter output. This module
defines and verifies the programming operation. It does not assume that an existing honest-game
cache is independent of the master seed or already has the prepared distribution.
-/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.SeedModel

variable [Params]

abbrev OtsPosition := Layer × TreeIndex × LeafIndex × ChainIndex
abbrev ForsPosition := Index × FTree × FLeaf
abbrev SecretPosition := OtsPosition ⊕ (ForsPosition ⊕ Fin maxLayerHeight)
abbrev SecretOutputs := SecretPosition → HashOutput

instance forsPositionDecEq : DecidableEq ForsPosition := inferInstance
instance otsPositionDecEq : DecidableEq OtsPosition := inferInstance
instance secretPositionDecEq : DecidableEq SecretPosition :=
  @instDecidableEqSum _ _ otsPositionDecEq (@instDecidableEqSum _ _ forsPositionDecEq inferInstance)
instance secretPositionFintype : Fintype SecretPosition := inferInstance
noncomputable instance secretOutputsFintype : Fintype SecretOutputs := Pi.instFintype

attribute [local instance] Classical.propDecidable

/-- The outputs at `keySeedInput seed 0` and `keySeedInput seed 1`, then one per secret. -/
abbrev Material := (HashOutput × HashOutput) × SecretOutputs

/-- The output whose first half is `PK.seed`. -/
def parameterOutput (material : Material) : HashOutput := material.1.1

def parameter (material : Material) : PublicParameter := truncateHash (parameterOutput material)

/-- `SK.prf`. -/
def prf (material : Material) : HashOutput := material.1.2

noncomputable opaque secretOutputsSampleableType : SampleableType SecretOutputs :=
  SampleableType.ofFintype SecretOutputs

noncomputable local instance : SampleableType SecretOutputs := secretOutputsSampleableType

/-- This sampling procedure has no master seed as an input. `SK.prf` is drawn last. -/
noncomputable def sampleMaterial : ProbComp Material := do
  let parameterOutput ← $ᵗ HashOutput
  let outputs ← $ᵗ SecretOutputs
  let prf ← $ᵗ HashOutput
  return ((parameterOutput, prf), outputs)

/-! ### The derivation of each secret -/

/-- The hash domain of the derivation that gives a secret. -/
def secretDomain : SecretPosition → KeygenDomain
  | .inl (lay, tree, leaf, chain) => .ots lay tree leaf chain
  | .inr (.inl (index, κ, leaf)) => .fors index κ leaf
  | .inr (.inr level) => .surrogate level

theorem secretDomain_injective : Function.Injective secretDomain := by
  intro left right h
  rcases left with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | _ <;> rcases right with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | _ <;>
    simp_all [secretDomain]

/-! ### Programming the cache -/

/-- The input whose output gives `PK.seed`. -/
def parameterInput (seed : MasterSeed) : HashInput := keySeedInput seed 0

/-- The input whose output is `SK.prf`. -/
def prfInput (seed : MasterSeed) : HashInput := keySeedInput seed 1

/-- The input of the derivation that gives a secret, at the public parameter of the material. -/
def secretInput (seed : MasterSeed) (material : Material) (position : SecretPosition) : HashInput :=
  keygenHashInput (parameter material) (secretDomain position) seed

theorem secretInput_injective (seed : MasterSeed) (material : Material) :
    Function.Injective (secretInput seed material) := by
  intro left right h
  exact secretDomain_injective (keygenInput_injective h).2.1

theorem prfInput_ne_parameterInput (seed : MasterSeed) : prfInput seed ≠ parameterInput seed := fun h =>
  absurd (keySeedInput_injective (by decide) (by decide) h).2 (by decide)

theorem secretInput_ne_parameterInput (seed : MasterSeed) (material : Material)
    (position : SecretPosition) : secretInput seed material position ≠ parameterInput seed := fun h =>
  keySeedInput_ne_keygenHashInput seed seed 0 _ _ h.symm

theorem secretInput_ne_prfInput (seed : MasterSeed) (material : Material)
    (position : SecretPosition) : secretInput seed material position ≠ prfInput seed := fun h =>
  keySeedInput_ne_keygenHashInput seed seed 1 _ _ h.symm

/-- Program the two key-seed outputs and every secret over a base cache. This definition overwrites
its specified entries; a later lemma explicitly requires those entries fresh to preserve the base. -/
noncomputable def programCache (base : QueryCache HashSpec) (seed : MasterSeed)
    (material : Material) : QueryCache HashSpec := QueryCache.ofFn fun input =>
  if input = parameterInput seed then some (parameterOutput material)
  else if input = prfInput seed then some (prf material)
  else if h : ∃ position, input = secretInput seed material position then
    some (material.2 (Classical.choose h))
  else base input

theorem programCache_parameter (base : QueryCache HashSpec) (seed : MasterSeed) (material : Material) :
    programCache base seed material (parameterInput seed) = some (parameterOutput material) := by
  rw [programCache, QueryCache.ofFn_apply, ite_eq_left rfl]

theorem programCache_prf (base : QueryCache HashSpec) (seed : MasterSeed) (material : Material) :
    programCache base seed material (prfInput seed) = some (prf material) := by
  rw [programCache, QueryCache.ofFn_apply, ite_eq_right (prfInput_ne_parameterInput seed),
    ite_eq_left rfl]

theorem programCache_secret (base : QueryCache HashSpec) (seed : MasterSeed)
    (material : Material) (position : SecretPosition) :
    programCache base seed material (secretInput seed material position) =
      some (material.2 position) := by
  rw [programCache, QueryCache.ofFn_apply,
    ite_eq_right (secretInput_ne_parameterInput seed material position),
    ite_eq_right (secretInput_ne_prfInput seed material position)]
  have h : ∃ other, secretInput seed material position = secretInput seed material other :=
    ⟨position, rfl⟩
  rw [dite_eq_left h]
  exact congrArg (fun p => some (material.2 p))
    (secretInput_injective seed material (Classical.choose_spec h).symm)

/-- Precisely the key-seed and secret entries are programmed; other seed-bearing inputs are left
alone, including derivations under any other public parameter. -/
theorem programCache_other (base : QueryCache HashSpec) (seed : MasterSeed) (material : Material)
    (input : HashInput) (hparameter : input ≠ parameterInput seed) (hprf : input ≠ prfInput seed)
    (hsecret : ∀ position, input ≠ secretInput seed material position) :
    programCache base seed material input = base input := by
  simp only [programCache, QueryCache.ofFn_apply, hparameter, hprf, ↓reduceIte]
  refine dite_eq_right ?_
  rintro ⟨position, hd⟩
  exact hsecret position hd

/-! ### The inputs that name the seed -/

/-- This input names the master seed: a derivation of it, or a hash of `leanSPHINCS || seed || d`. -/
abbrev SeedNamed (input : HashInput) (seed : MasterSeed) : Prop := SeedGuess.SeedHit input seed

def AgreeOutsideSeed (seed : MasterSeed) (left right : QueryCache HashSpec) : Prop :=
  ∀ input, ¬SeedNamed input seed → left input = right input

/-- Programming cannot affect an input that does not name the hidden seed. -/
theorem programCache_agreeOutside (base : QueryCache HashSpec) (seed : MasterSeed) (material : Material) :
    AgreeOutsideSeed seed (programCache base seed material) base := by
  intro input hnot
  apply programCache_other
  · intro heq
    exact hnot (.inr ⟨0, heq.symm⟩)
  · intro heq
    exact hnot (.inr ⟨1, heq.symm⟩)
  · intro position heq
    exact hnot (.inl ⟨parameter material, secretDomain position, heq.symm⟩)

/-- The concrete verifier never touches a programmed entry. -/
theorem programCache_verifier (base : QueryCache HashSpec) (seed : MasterSeed) (material : Material)
    (p : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    programCache base seed material (tweakableHashInput p domain payload) =
      base (tweakableHashInput p domain payload) := by
  apply programCache_agreeOutside
  rintro (⟨p', domain', heq⟩ | ⟨index, heq⟩)
  · exact keygenInput_ne_hashInput p' p domain' domain seed payload heq
  · exact keySeedInput_ne_tweakableHashInput seed index p domain payload heq

/-- An answer function extends the complete prepared table. -/
def PreparedAgreement (f : QueryImpl HashSpec Id) (seed : MasterSeed) (material : Material) : Prop :=
  f (parameterInput seed) = parameterOutput material ∧ f (prfInput seed) = prf material ∧
    ∀ position, f (secretInput seed material position) = material.2 position

/-- **Every secret reads the sampled table at the actual public parameter**: the signer's secret is
the first half of the material's value at that secret. -/
theorem secret_prepared (f : QueryImpl HashSpec Id) (seed : MasterSeed) (material : Material)
    (h : PreparedAgreement f seed material) (position : SecretPosition) :
    truncateHash (f (secretInput seed material position)) = truncateHash (material.2 position) := by
  rw [h.2.2]

/-- `PK.seed` reads the sampled table. -/
theorem eval_parameter_prepared (f : QueryImpl HashSpec Id) (seed : MasterSeed) (material : Material)
    (h : PreparedAgreement f seed material) :
    evalWithAnswerFn f (derivePublicSeed seed : OracleComp HashSpec PublicParameter) = parameter material := by
  simp only [derivePublicSeed]
  exact congrArg truncateHash h.1

/-- `SK.prf` reads the sampled table. -/
theorem eval_prf_prepared (f : QueryImpl HashSpec Id) (seed : MasterSeed) (material : Material)
    (h : PreparedAgreement f seed material) :
    evalWithAnswerFn f (derivePrf seed : OracleComp HashSpec HashOutput) = prf material := by
  simp only [derivePrf, Completeness.eval_oracleHash]
  exact h.2.1

/-- The start of a WOTS+C chain reads the sampled table. -/
theorem eval_ots_prepared (f : QueryImpl HashSpec Id) (seed : MasterSeed) (material : Material)
    (h : PreparedAgreement f seed material) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chain : ChainIndex) :
    evalWithAnswerFn f (Seeded.otsStart (parameter material) lay tree leaf chain seed :
      OracleComp HashSpec Digest) = truncateHash (material.2 (.inl (lay, tree, leaf, chain))) := by
  rw [← secret_prepared f seed material h (.inl (lay, tree, leaf, chain))]
  exact Completeness.otsSecret_eq f _ lay tree leaf seed chain

/-- The secret of a FORS leaf reads the sampled table. -/
theorem eval_fors_prepared (f : QueryImpl HashSpec Id) (seed : MasterSeed) (material : Material)
    (h : PreparedAgreement f seed material) (index : Index) (κ : FTree) (leaf : FLeaf) :
    evalWithAnswerFn f (Seeded.forsSecret (parameter material) index κ leaf seed :
      OracleComp HashSpec Digest) = truncateHash (material.2 (.inr (.inl (index, κ, leaf)))) := by
  rw [← secret_prepared f seed material h (.inr (.inl (index, κ, leaf)))]
  exact Completeness.forsSecretValue_eq f _ index κ seed leaf

/-- A surrogate reads the sampled table. -/
theorem eval_surrogate_prepared (f : QueryImpl HashSpec Id) (seed : MasterSeed) (material : Material)
    (h : PreparedAgreement f seed material) (level : Fin maxLayerHeight) :
    evalWithAnswerFn f (deriveKey (parameter material) (.surrogate level) seed :
      OracleComp HashSpec Digest) = truncateHash (material.2 (.inr (.inr level))) := by
  rw [← secret_prepared f seed material h (.inr (.inr level)), Completeness.eval_deriveKey]
  rfl

end FORS.Security.SeedModel
end

end

-- FORS/Seed/Coupling.lean
section

@[expose] public section

/-! Finite fresh-table preparation: `PK.seed`, the secrets' parameter-dependent derivations and
`SK.prf`. Preparation explicitly performs oracle queries; later theorems relate it to independent
full-output material and its programmed cache. Preparation is not silently counted as part of an
adversary's existing query budget. -/

open OracleComp OracleSpec

namespace FORS.Security.SeedCoupling

variable [Params]

def finHeadTailEquiv (α : Type) (count : Nat) :
    (α × (Fin count → α)) ≃ (Fin (count + 1) → α) where
  toFun pair := Fin.cases pair.1 pair.2
  invFun values := (values 0, fun index => values index.succ)
  left_inv pair := by
    apply Prod.ext
    · simp
    · funext index
      simp
  right_inv values := by
    funext index
    cases index using Fin.cases <;> simp

theorem evalDist_independent_uniform_pair
    {α β : Type} [Fintype α] [Fintype β]
    [SampleableType α] [SampleableType β] [SampleableType (α × β)] :
    (do
      let left ← $ᵗ α
      let right ← $ᵗ β
      pure (left, right)) =ᵈ ($ᵗ (α × β)) := by
  refine EvalDistEq.of_forall_prEvent_eq fun p => ?_
  rw [SampleableType.prEvent_uniformSample_inst_irrel _ (instSampleableTypeProd α β) p,
    SampleableType.prEvent_uniformSample_prod]
  simp only [prEvent_norm]

variable {D R : Type} [DecidableEq D]

def cacheFin : {n : Nat} → QueryCache (D →ₒ R) → (Fin n → D) → (Fin n → R) →
    QueryCache (D →ₒ R)
  | 0, cache, _, _ => cache
  | _ + 1, cache, inputs, outputs =>
      cacheFin (cache.cacheQuery (inputs 0) (outputs 0))
        (fun i => inputs i.succ) (fun i => outputs i.succ)

theorem cacheFin_apply_of_not_mem {n : Nat} (cache : QueryCache (D →ₒ R))
    (inputs : Fin n → D) (outputs : Fin n → R) (input : D)
    (hinput : ∀ i, input ≠ inputs i) : cacheFin cache inputs outputs input = cache input := by
  induction n generalizing cache with
  | zero => rfl
  | succ n ih =>
      rw [cacheFin, ih _ _ _ (fun i => hinput i.succ)]
      exact QueryCache.cacheQuery_of_ne cache (outputs 0) (hinput 0)

theorem cacheFin_apply {n : Nat} (cache : QueryCache (D →ₒ R))
    (inputs : Fin n → D) (hinj : Function.Injective inputs) (outputs : Fin n → R) (i : Fin n) :
    cacheFin cache inputs outputs (inputs i) = some (outputs i) := by
  induction n generalizing cache with
  | zero => exact i.elim0
  | succ n ih =>
      cases i using Fin.cases with
      | zero =>
          rw [cacheFin, cacheFin_apply_of_not_mem]
          · exact QueryCache.cacheQuery_self _ _ _
          · intro j h
            have := hinj h
            exact Fin.succ_ne_zero j this.symm
      | succ i =>
          exact ih _ _ (fun _ _ h => Fin.succ_injective _ (hinj h)) _ i

variable [SampleableType R]

/-- Distinct fresh inputs give independent full outputs and the cache that records them. -/
theorem run_sequenceFin_fresh {n : Nat} (inputs : Fin n → D)
    (hinj : Function.Injective inputs) (cache : QueryCache (D →ₒ R))
    (hfresh : ∀ i, cache (inputs i) = none) :
    (simulateQ randomOracle (Concrete.sequenceFin fun i =>
      (liftM ((D →ₒ R).query (inputs i)) : OracleComp (D →ₒ R) R))).run cache =
      (do
        let outputs ← Concrete.sequenceFin fun _ : Fin n => ($ᵗ R : ProbComp R)
        pure (outputs, cacheFin cache inputs outputs)) := by
  induction n generalizing cache with
  | zero => simp only [Concrete.sequenceFin, simulateQ_pure, StateT.run_pure, pure_bind, cacheFin]
  | succ n ih =>
      simp only [Concrete.sequenceFin, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      rw [QueryImpl.withCaching_run_none _ (hfresh 0)]
      simp only [bind_map_left, simulateQ_pure, StateT.run_pure, bind_pure_comp, map_bind]
      change (($ᵗ R) >>= _) = (($ᵗ R) >>= _)
      apply bind_congr
      intro head
      have htail : ∀ i : Fin n, (cache.cacheQuery (inputs 0) head) (inputs i.succ) = none := by
        intro i
        rw [QueryCache.cacheQuery_of_ne]
        · exact hfresh i.succ
        · intro h
          exact Fin.succ_ne_zero i (hinj h)
      rw [ih (fun i => inputs i.succ) (fun _ _ h => Fin.succ_injective _ (hinj h)) _ htail]
      simp only [bind_pure_comp, Functor.map_map, cacheFin]
      rfl

theorem evalDist_sequenceFin_uniform [Fintype R] (n : Nat) :
    (Concrete.sequenceFin fun _ : Fin n => ($ᵗ R : ProbComp R)) =ᵈ ($ᵗ (Fin n → R)) := by
  classical
  induction n with
  | zero =>
      refine OracleComp.evalDistEq_of_forall_prEvent_eq_output fun values => ?_
      have heq : values = Fin.elim0 := funext fun i => i.elim0
      simp [Concrete.sequenceFin, heq, Subsingleton.elim (default : Fin 0 → R) Fin.elim0, Finset.filter_eq']
  | succ n ih =>
      refine EvalDistEq.trans (my := finHeadTailEquiv R n <$> (do
          let head ← $ᵗ R
          let tail ← $ᵗ (Fin n → R)
          pure (head, tail))) ?_ ?_
      · simp only [Concrete.sequenceFin, map_bind, finHeadTailEquiv,
          Equiv.coe_fn_mk, bind_pure_comp]
        refine EvalDistEq.bind_right _ fun head => ?_
        simpa only [Functor.map_map] using ih.map (fun tail => (Fin.cases head tail : Fin (n + 1) → R))
      refine (evalDist_independent_uniform_pair.map _).trans ?_
      exact SampleableType.map_uniformSample_evalDistEq_of_bijective
        (α := R × (Fin n → R)) (β := Fin (n + 1) → R) (finHeadTailEquiv R n).bijective

end FORS.Security.SeedCoupling

namespace FORS.Security.SeedCoupling

variable [Params]

variable (J R : Type) [Fintype J]

noncomputable def finTableEquiv : (Fin (Fintype.card J) → R) ≃ (J → R) where
  toFun values j := values (Fintype.equivFin J j)
  invFun values i := values ((Fintype.equivFin J).symm i)
  left_inv values := by funext i; simp
  right_inv values := by funext j; simp

variable {J R} {D : Type} [DecidableEq D]

noncomputable def cacheTable (cache : QueryCache (D →ₒ R)) (inputs : J → D) (outputs : J → R) :
    QueryCache (D →ₒ R) :=
  cacheFin cache (fun i => inputs ((Fintype.equivFin J).symm i))
    ((finTableEquiv J R).symm outputs)

theorem cacheTable_apply (cache : QueryCache (D →ₒ R)) (inputs : J → D)
    (hinj : Function.Injective inputs) (outputs : J → R) (j : J) :
    cacheTable cache inputs outputs (inputs j) = some (outputs j) := by
  have h := cacheFin_apply cache (fun i => inputs ((Fintype.equivFin J).symm i))
    (hinj.comp (Fintype.equivFin J).symm.injective) ((finTableEquiv J R).symm outputs)
    (Fintype.equivFin J j)
  rw [(Fintype.equivFin J).symm_apply_apply] at h
  simpa only [cacheTable, finTableEquiv, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply] using h

theorem cacheTable_apply_of_not_mem (cache : QueryCache (D →ₒ R)) (inputs : J → D)
    (outputs : J → R) (input : D) (hinput : ∀ j, input ≠ inputs j) :
    cacheTable cache inputs outputs input = cache input :=
  cacheFin_apply_of_not_mem _ _ _ _ (fun _ => hinput _)

noncomputable def queryTable (inputs : J → D) : OracleComp (D →ₒ R) (J → R) :=
  finTableEquiv J R <$> Concrete.sequenceFin fun i =>
    (liftM ((D →ₒ R).query (inputs ((Fintype.equivFin J).symm i))) : OracleComp (D →ₒ R) R)

variable [SampleableType R] [Fintype R] [SampleableType (J → R)]

theorem evalDist_queryTable_fresh (inputs : J → D) (hinj : Function.Injective inputs)
    (cache : QueryCache (D →ₒ R)) (hfresh : ∀ j, cache (inputs j) = none) :
    ((simulateQ randomOracle (queryTable inputs)).run cache) =ᵈ ((fun outputs => (outputs, cacheTable cache inputs outputs)) <$> ($ᵗ (J → R))) := by
  classical
  rw [queryTable, simulateQ_map, StateT.run_map,
    run_sequenceFin_fresh (fun i => inputs ((Fintype.equivFin J).symm i))
      (fun _ _ h => (Fintype.equivFin J).symm.injective (hinj h)) cache (fun _ => hfresh _)]
  simp only [bind_pure_comp, Functor.map_map]
  refine ((evalDist_sequenceFin_uniform _).map _).trans ?_
  have htable := SampleableType.map_uniformSample_evalDistEq_of_bijective
    (α := Fin (Fintype.card J) → R) (β := J → R) (finTableEquiv J R).bijective
  refine EvalDistEq.trans ?_ (htable.map _)
  rw [Functor.map_map]
  convert EvalDistEq.refl (_ <$> ($ᵗ (Fin (Fintype.card J) → R))) using 2
  funext outputs
  simp only [cacheTable, Equiv.symm_apply_apply]

end FORS.Security.SeedCoupling

namespace FORS.Security.SeedCoupling

variable [Params]
open SeedModel Completeness

noncomputable local instance : SampleableType SecretOutputs := secretOutputsSampleableType

/-- After the parameter response, the secrets' addresses are fixed independently of their own
answers: one derivation per secret. The complete 256-bit responses are stored. -/
def derivationInputs (seed : MasterSeed) (parameterOutput : HashOutput)
    (position : SecretPosition) : HashInput :=
  keygenHashInput (truncateHash parameterOutput) (secretDomain position) seed

theorem derivationInputs_injective (seed : MasterSeed) (parameterOutput : HashOutput) :
    Function.Injective (derivationInputs seed parameterOutput) := by
  intro left right h
  exact secretDomain_injective (keygenInput_injective h).2.1

theorem derivationInputs_ne_parameter (seed : MasterSeed) (parameterOutput : HashOutput)
    (position : SecretPosition) : derivationInputs seed parameterOutput position ≠ parameterInput seed :=
  fun h => keySeedInput_ne_keygenHashInput seed seed 0 _ _ h.symm

theorem derivationInputs_ne_prf (seed : MasterSeed) (parameterOutput : HashOutput)
    (position : SecretPosition) : derivationInputs seed parameterOutput position ≠ prfInput seed :=
  fun h => keySeedInput_ne_keygenHashInput seed seed 1 _ _ h.symm

/-- The sequential finite-cache construction implements exactly the candidate programming map. -/
theorem cacheTable_eq_programCache (base : QueryCache HashSpec) (seed : MasterSeed)
    (material : Material) :
    (cacheTable (base.cacheQuery (parameterInput seed) (parameterOutput material))
      (derivationInputs seed (parameterOutput material)) material.2).cacheQuery (prfInput seed) (prf material) =
      programCache base seed material := by
  classical
  refine QueryCache.ext fun input => ?_
  by_cases hprf : input = prfInput seed
  · subst input
    rw [QueryCache.cacheQuery_self, programCache_prf]
  rw [QueryCache.cacheQuery_of_ne _ _ hprf]
  by_cases hp : input = parameterInput seed
  · subst input
    rw [cacheTable_apply_of_not_mem _ _ _ _
      (fun position => (derivationInputs_ne_parameter seed (parameterOutput material) position).symm)]
    rw [QueryCache.cacheQuery_self, programCache_parameter]
  · by_cases hs : ∃ position, input = derivationInputs seed (parameterOutput material) position
    · obtain ⟨position, rfl⟩ := hs
      rw [cacheTable_apply _ _ (derivationInputs_injective seed (parameterOutput material))]
      exact (programCache_secret base seed material position).symm
    · rw [cacheTable_apply_of_not_mem _ _ _ _ (by simpa only [not_exists] using hs),
        QueryCache.cacheQuery_of_ne _ _ hp, programCache_other _ _ _ _ hp hprf]
      intro position heq
      exact hs ⟨position, heq⟩

/-- Explicitly query `PK.seed`'s input, then every secret's derivation at that parameter, then
`SK.prf`'s input: the order of `sampleMaterial`. -/
noncomputable def prepareTable (seed : MasterSeed) : OracleComp HashSpec Material := do
  let parameterOutput ← liftM (HashSpec.query (parameterInput seed))
  let outputs ← queryTable (derivationInputs seed parameterOutput)
  let prf ← liftM (HashSpec.query (prfInput seed))
  return ((parameterOutput, prf), outputs)

attribute [local irreducible] cacheTable cacheFin programCache

/-- Exact joint distribution of the queried table and the cache: independently sampled material
and its full programmed cache.
No assertion about an arbitrary preexisting honest cache is needed: preparation starts empty. -/
theorem evalDist_prepareTable (seed : MasterSeed) :
    ((simulateQ randomOracle (prepareTable seed)).run ∅) =ᵈ
      ((fun material => (material, programCache ∅ seed material)) <$> sampleMaterial) := by
  unfold prepareTable
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  rw [QueryImpl.withCaching_run_none _ (by rfl)]
  simp only [bind_map_left, simulateQ_pure, StateT.run_pure, bind_pure_comp,
    sampleMaterial, map_bind]
  refine EvalDistEq.bind_right _ fun parameterOutput => ?_
  have hfresh : ∀ position, ((∅ : QueryCache HashSpec).cacheQuery
      (parameterInput seed) parameterOutput) (derivationInputs seed parameterOutput position) = none := by
    intro position
    rw [QueryCache.cacheQuery_of_ne _ _ (derivationInputs_ne_parameter seed parameterOutput position)]
    rfl
  have htable := evalDist_queryTable_fresh (R := HashOutput)
    (derivationInputs seed parameterOutput) (derivationInputs_injective seed parameterOutput)
    ((∅ : QueryCache HashSpec).cacheQuery (parameterInput seed) parameterOutput) hfresh
  refine (htable.bind_left _).trans ?_
  rw [bind_map_left]
  refine EvalDistEq.bind_right _ fun outputs => ?_
  have hprf : (cacheTable ((∅ : QueryCache HashSpec).cacheQuery (parameterInput seed) parameterOutput)
      (derivationInputs seed parameterOutput) outputs) (prfInput seed) = none := by
    rw [cacheTable_apply_of_not_mem _ _ _ _
      (fun position => (derivationInputs_ne_prf seed parameterOutput position).symm),
      QueryCache.cacheQuery_of_ne _ _ (prfInput_ne_parameterInput seed)]
    rfl
  dsimp only
  rw [QueryImpl.withCaching_run_none _ hprf]
  simp only [Functor.map_map]
  convert EvalDistEq.refl (_ <$> ($ᵗ HashOutput)) using 2
  all_goals first
    | rfl
    | (funext prf
       exact congrArg (fun cache : QueryCache HashSpec => (((parameterOutput, prf), outputs), cache))
         (cacheTable_eq_programCache (∅ : QueryCache HashSpec) seed ((parameterOutput, prf), outputs)).symm)

theorem run'_query_bind {α : Type} (input : OracleWorld.Domain)
    (next : OracleWorld.Range input → OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) :
    (simulateQ romImpl (liftM (OracleWorld.query input) >>= next)).run' cache =
      ((romImpl input).run cache >>= fun result =>
        (simulateQ romImpl (next result.1)).run' result.2) := by
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]

theorem cacheQuery_comm (cache : QueryCache HashSpec) (left right : HashInput)
    (h : left ≠ right) (a b : HashOutput) :
    (cache.cacheQuery left a).cacheQuery right b = (cache.cacheQuery right b).cacheQuery left a := by
  refine QueryCache.ext fun input => ?_
  by_cases hl : input = left
  · subst input
    simp [QueryCache.cacheQuery_of_ne, h]
  · by_cases hr : input = right
    · subst input
      simp [QueryCache.cacheQuery_of_ne, hl]
    · simp [QueryCache.cacheQuery_of_ne, hl, hr]

/-- An unobserved query may be sampled early, whether or not the computation later uses it. -/
theorem evalDist_presample_fresh {α : Type} (computation : OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) (target : HashInput) (hfresh : cache target = none) :
    ((simulateQ romImpl computation).run' cache) =ᵈ (do
      let output ← $ᵗ HashOutput
      (simulateQ romImpl computation).run' (cache.cacheQuery target output)) := by
  induction computation using OracleComp.inductionOn generalizing cache with
  | pure value =>
      simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
      exact (OracleComp.EvalDistEq.bind_const _ _).symm
  | query_bind input next ih =>
      cases input with
      | inl input =>
          dsimp only [OracleWorld] at next ih ⊢
          have hrun (cache : QueryCache HashSpec) :
              (simulateQ romImpl (liftM (OracleWorld.query (.inl input)) >>= next)).run' cache =
                ((liftM (unifSpec.query input) : ProbComp _) >>= fun answer =>
                  (simulateQ romImpl (next answer)).run' cache) := by
            rw [run'_query_bind]
            change (((fun answer => (answer, cache)) <$> (liftM (unifSpec.query input) : ProbComp _)) >>= _) = _
            exact bind_map_left (m := ProbComp) (fun answer => (answer, cache))
              (liftM (unifSpec.query input) : ProbComp _)
              (fun result => (simulateQ romImpl (next result.1)).run' result.2)
          rw [hrun]
          refine EvalDistEq.trans (my := do
            let answer ← (liftM (unifSpec.query input) : ProbComp _)
            let output ← $ᵗ HashOutput
            (simulateQ romImpl (next answer)).run' (cache.cacheQuery target output)) ?_ ?_
          · exact EvalDistEq.bind_right _ (fun answer => ih answer cache hfresh)
          · refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans
              (EvalDistEq.bind_right _ fun output => ?_)
            rw [hrun]
      | inr input =>
          dsimp only [OracleWorld] at next ih ⊢
          have hrun (cache : QueryCache HashSpec) :
              (simulateQ romImpl (liftM (OracleWorld.query (.inr input)) >>= next)).run' cache =
                ((randomOracle (spec := HashSpec) input).run cache >>= fun result =>
                  (simulateQ romImpl (next result.1)).run' result.2) := run'_query_bind _ _ _
          by_cases heq : input = target
          · subst target
            rw [hrun, QueryImpl.withCaching_run_none _ hfresh, bind_map_left]
            refine EvalDistEq.bind_right _ fun output => ?_
            rw [hrun, QueryImpl.withCaching_run_some _ (QueryCache.cacheQuery_self _ _ _), pure_bind]
          · have hfresh' (output : HashOutput) : (cache.cacheQuery input output) target = none := by
              rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm heq), hfresh]
            cases hinput : cache input with
            | some answer =>
                rw [hrun, QueryImpl.withCaching_run_some _ hinput, pure_bind]
                refine (ih answer cache hfresh).trans (EvalDistEq.bind_right _ fun output => ?_)
                rw [hrun, QueryImpl.withCaching_run_some _ (by
                  rw [QueryCache.cacheQuery_of_ne _ _ heq, hinput]), pure_bind]
            | none =>
                rw [hrun, QueryImpl.withCaching_run_none _ hinput, bind_map_left]
                refine EvalDistEq.trans (my := do
                  let answer ← $ᵗ HashOutput
                  let output ← $ᵗ HashOutput
                  (simulateQ romImpl (next answer)).run' ((cache.cacheQuery input answer).cacheQuery target output))
                  ?_ ?_
                · exact EvalDistEq.bind_right _ (fun answer => ih answer _ (hfresh' answer))
                · refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans
                    (EvalDistEq.bind_right _ fun output => ?_)
                  rw [hrun, QueryImpl.withCaching_run_none _ (by
                    rw [QueryCache.cacheQuery_of_ne _ _ heq, hinput]), bind_map_left]
                  refine EvalDistEq.bind_right _ fun answer => ?_
                  rw [cacheQuery_comm cache input target heq]

theorem evalDist_presample_query {α : Type} (computation : OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) (target : HashInput) :
    ((simulateQ romImpl computation).run' cache) =ᵈ ((randomOracle (spec := HashSpec) target).run cache >>= fun result =>
        (simulateQ romImpl computation).run' result.2) := by
  cases hc : cache target with
  | none =>
      rw [QueryImpl.withCaching_run_none _ hc, bind_map_left]
      exact evalDist_presample_fresh computation cache target hc
  | some output =>
      rw [QueryImpl.withCaching_run_some _ hc, pure_bind]

theorem evalDist_presample_computation {α β : Type} (computation : OracleComp OracleWorld α)
    (preparation : OracleComp OracleWorld β) (cache : QueryCache HashSpec) :
    ((simulateQ romImpl computation).run' cache) =ᵈ ((simulateQ romImpl preparation).run cache >>= fun result =>
        (simulateQ romImpl computation).run' result.2) := by
  induction preparation using OracleComp.inductionOn generalizing cache with
  | pure value => simp
  | query_bind input next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
      refine EvalDistEq.trans (my := (romImpl input).run cache >>= fun result =>
        (simulateQ romImpl computation).run' result.2) ?_ ?_
      · cases input with
        | inl input =>
            have hstep : (romImpl (Sum.inl input)).run cache =
                (fun answer => (answer, cache)) <$> (liftM (unifSpec.query input) : ProbComp _) := rfl
            rw [hstep, bind_map_left]
            exact (OracleComp.EvalDistEq.bind_const _ _).symm
        | inr input => exact evalDist_presample_query computation cache input
      · exact EvalDistEq.bind_right _ (fun result => ih result.1 result.2)

/-- Every complete continuation has the same output distribution after table preparation.
The seed is fixed in this statement, so the continuation may perform actual seeded keygen,
signing, and verification. Its oracle state still contains the seed-addressed entries. -/
theorem evalDist_prepared_continuation {α : Type} (computation : OracleComp OracleWorld α)
    (seed : MasterSeed) :
    ((simulateQ romImpl computation).run' ∅) =ᵈ (sampleMaterial >>= fun material =>
        (simulateQ romImpl computation).run' (programCache ∅ seed material)) := by
  refine (evalDist_presample_computation computation
    (liftM (prepareTable seed) : OracleComp OracleWorld Material) ∅).trans ?_
  rw [simulate_lift_hash]
  refine EvalDistEq.trans (my := ((fun material => (material, programCache ∅ seed material)) <$>
      sampleMaterial) >>= fun result => (simulateQ romImpl computation).run' result.2) ?_ ?_
  · exact (evalDist_prepareTable seed).bind_left _
  · rw [bind_map_left]

/-- Pure instrumentation counts all hash calls, including cached calls, and no private draws. -/
noncomputable def countHashQueries {α : Type} (computation : OracleComp OracleWorld α) :
    OracleComp OracleWorld (α × Nat) :=
  QueryCap.counted (fun input : OracleWorld.Domain => input matches .inr _) computation

theorem simulateQ_countHashQueries {α : Type} (computation : OracleComp OracleWorld α) :
    simulateQ romImpl (countHashQueries computation) = (simulateQ countedOracle computation).run := by
  rw [countHashQueries, QueryCap.simulate_withCost]
  congr 2
  funext input
  cases input <;> simp only [countedOracle, QueryImpl.withAddCost_apply] <;> rfl

/-- Uniform hidden seed sampling can be moved after seed-independent material sampling.
The oracle cache in the continuation remains programmed at the sampled seed's addresses. -/
theorem evalDist_seeded_prepared {α : Type} (next : MasterSeed → OracleComp OracleWorld α) :
    ((simulateQ romImpl ((liftM sampleMasterSeed : OracleComp OracleWorld MasterSeed) >>= next)).run' ∅) =ᵈ (sampleMaterial >>= fun material => sampleMasterSeed >>= fun seed =>
        (simulateQ romImpl (next seed)).run' (programCache ∅ seed material)) := by
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, run_lift_prob,
    bind_map_left, map_bind]
  refine EvalDistEq.trans (my := sampleMasterSeed >>= fun seed => sampleMaterial >>= fun material =>
    (simulateQ romImpl (next seed)).run' (programCache ∅ seed material)) ?_ ?_
  · exact EvalDistEq.bind_right _ fun seed => evalDist_prepared_continuation (next seed) seed
  · exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

theorem countHashQueries_query_bind {α : Type} (input : OracleWorld.Domain)
    (next : OracleWorld.Range input → OracleComp OracleWorld α) :
    countHashQueries (liftM (OracleWorld.query input) >>= next) = (do
      let answer ← liftM (OracleWorld.query input)
      let result ← countHashQueries (next answer)
      pure (result.1, (if (fun query : OracleWorld.Domain => query matches .inr _) input then 1 else 0) + result.2)) := rfl

theorem countHashQueries_lift_prob {α : Type} (computation : ProbComp α) :
    countHashQueries (liftM computation : OracleComp OracleWorld α) =
      (fun value => (value, 0)) <$> (liftM computation : OracleComp OracleWorld α) := by
  induction computation using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind input next ih =>
      rw [liftM_bind]
      change countHashQueries (liftM (OracleWorld.query (.inl input)) >>= _) = _
      simp only [countHashQueries_query_bind, ih, map_bind, bind_pure_comp, Functor.map_map]
      rfl

end FORS.Security.SeedCoupling
end

end

-- FORS/GraphView/Cache.lean
section

@[expose] public section

/-! The structural reference table of a canonical graph: active positions exempt their canonical
input, and omitted positions carry their surrogate targets. Programmed seed material leaves every
structural address free, and every final entry of a lazy random-oracle cache either existed
initially or was queried in the run. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.Graph

variable [Params]

open Concrete Completeness TargetAssignment
attribute [local instance] Classical.propDecidable
attribute [local irreducible] canonicalGraphInput canonicalGraphSlots

noncomputable def positionAt (fields : TweakFields) : Option Position :=
  @dite (Option Position) (∃ position : Position, hashDomainFields position.domain = fields)
    (Classical.propDecidable _) (fun h => some h.choose) (fun _ => none)

theorem positionAt_some_iff (fields : TweakFields) (position : Position) :
    positionAt fields = some position ↔ hashDomainFields position.domain = fields := by
  rw [positionAt]
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · rintro rfl; exact h.choose_spec
    · intro hp; exact Position.fields_injective (h.choose_spec.trans hp.symm)
  · rename_i h
    constructor
    · intro heq; cases heq
    · intro hp; exact False.elim (h ⟨position, hp⟩)

attribute [local irreducible] positionAt

variable (parameter : PublicParameter)
  (otsSecret : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
  (ftsSecret : ForsSecrets)

/-- Active nodes have their canonical input exempted. Boundary nodes have no such input. -/
noncomputable def referenceTable (active : Position → Prop) (boundary : Position → Option Digest)
    (labels : CanonicalGraphLabels) : Table := fun fields =>
  match positionAt fields with
  | none => none
  | some position =>
      if active position then
        some ⟨some (canonicalGraphInput parameter otsSecret ftsSecret position labels),
          truncateHash (labels position)⟩
      else (boundary position).map fun value => ⟨none, value⟩

theorem referenceTable_active (active : Position → Prop) (boundary : Position → Option Digest)
    (labels : CanonicalGraphLabels) (position : Position) (hactive : active position) :
    referenceTable parameter otsSecret ftsSecret active boundary labels
      (hashDomainFields position.domain) =
        some ⟨some (canonicalGraphInput parameter otsSecret ftsSecret position labels),
          truncateHash (labels position)⟩ := by
  unfold referenceTable
  rw [(positionAt_some_iff _ position).2 rfl]
  exact ite_eq_left hactive

theorem referenceTable_boundary (active : Position → Prop) (boundary : Position → Option Digest)
    (labels : CanonicalGraphLabels) (position : Position) (hactive : ¬active position)
    (value : Digest) (hboundary : boundary position = some value) :
    referenceTable parameter otsSecret ftsSecret active boundary labels
      (hashDomainFields position.domain) = some ⟨none, value⟩ := by
  unfold referenceTable
  rw [(positionAt_some_iff _ position).2 rfl]
  simp only [ite_eq_right hactive, hboundary, Option.map_some]

/-- Preparation starts with no structural addresses populated; seed material satisfies this
because its serialized domain tags are disjoint. -/
def FreshStructural (cache : QueryCache HashSpec) : Prop :=
  ∀ (position : Position) (payload : HashInput),
    cache (tweakableHashInput parameter position.domain payload) = none

omit parameter otsSecret ftsSecret in
theorem query_cache_origin (queried input : HashInput) (cache : QueryCache HashSpec)
    (answer : HashOutput) (cache' : QueryCache HashSpec)
    (hmem : (answer, cache') ∈ support ((randomOracle (spec := HashSpec) queried).run cache))
    (value : HashOutput) (hentry : cache' input = some value) :
    cache input = some value ∨ input = queried := by
  cases hc : cache queried with
  | some old =>
      rw [QueryImpl.withCaching_run_some uniformSampleImpl hc, support_pure,
        Set.mem_singleton_iff] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact Or.inl hentry
  | none =>
      rw [QueryImpl.withCaching_run_none uniformSampleImpl hc, support_map] at hmem
      obtain ⟨sample, _, heq⟩ := hmem
      obtain ⟨rfl, rfl⟩ := heq
      by_cases hi : input = queried
      · exact Or.inr hi
      · exact Or.inl (by rwa [QueryCache.cacheQuery_of_ne _ _ hi] at hentry)

omit parameter otsSecret ftsSecret in
/-- Every final cache entry either existed initially or occurs in this supported run's trace. -/
theorem hash_cache_origin {α : Type} (oa : OracleComp HashSpec α)
    (cache : QueryCache HashSpec) (result : α) (cache' : QueryCache HashSpec)
    (hmem : (result, cache') ∈ support ((simulateQ randomOracle oa).run cache))
    (f : QueryImpl HashSpec Id) (hf : cache'.AgreesWithFn f)
    (input : HashInput) (value : HashOutput) (hentry : cache' input = some value) :
    cache input = some value ∨ input ∈ queriedInputs f oa := by
  induction oa using OracleComp.inductionOn generalizing cache result cache' with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact Or.inl hentry
  | query_bind queried next ih =>
      simp only [simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨answer, mid⟩, hquery, hnext⟩ := hmem
      obtain ⟨_, hcached⟩ := query_support_cached queried cache answer mid hquery
      have hle := hash_support_cache_le _ mid result cache' hnext
      have hanswer : f queried = answer := hf (hle hcached)
      rw [queriedInputs_query_bind, hanswer]
      rcases ih answer mid result cache' hnext hf hentry with hold | htrace
      · rcases query_cache_origin queried input cache answer mid hquery value hold with hold | rfl
        · exact Or.inl hold
        · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem _ htrace)

/-- All programmed seed material is disjoint from structural graph addresses. -/
theorem material_freshStructural (seed : MasterSeed) (material : SeedModel.Material) :
    FreshStructural parameter (SeedModel.programCache ∅ seed material) := by
  intro position payload
  exact SeedModel.programCache_verifier ∅ seed material parameter position.domain payload

end FORS.Security.Graph
end

end

-- FORS/GraphView/EncodingPreparation.lean
section

@[expose] public section

/-! The canonical encoding reference search queries only rejected trials and its one exempt
successful trial. So no queried input of the search hits its structural target, including under
complete counter exhaustion. -/

open OracleComp OracleSpec

namespace FORS.Security.ReferenceChoice

variable [Params]
open Concrete Completeness Prefix TargetAssignment

attribute [local instance] Classical.propDecidable
attribute [local irreducible] firstEncoding encodingAttemptLimit encode

def search (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) : Nat → Nat → OracleComp HashSpec (Option (Counter × Encoding))
  | 0, _ => pure none
  | attempts + 1, start => do
      let found ← encode parameter lay tree leaf message (BitVec.ofNat counterBits start)
      match found with
      | none => search parameter lay tree leaf message attempts (start + 1)
      | some encoding => pure (some (BitVec.ofNat counterBits start, encoding))

theorem eval_search (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput) (attempts start : Nat) :
    evalWithAnswerFn f (search parameter lay tree leaf message attempts start) =
      firstEncoding f parameter lay tree leaf message attempts start := by
  induction attempts generalizing start with
  | zero => simp only [search, firstEncoding, evalWithAnswerFn_pure]
  | succ attempts ih =>
      cases he : evalWithAnswerFn f (encode parameter lay tree leaf message
          (BitVec.ofNat counterBits start) : OracleComp HashSpec (Option Encoding)) <;>
        simp only [search, evalWithAnswerFn_bind, firstEncoding, he, evalWithAnswerFn_pure, ih]

theorem queriedInputs_encode (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput) (counter : Counter) :
    queriedInputs f (encode parameter lay tree leaf message counter : OracleComp HashSpec _) =
      [Wots.encodingInput parameter lay tree leaf message counter] := by
  simp only [encode, queriedInputs_bind, queriedInputs_tweakableHash, queriedInputs_pure,
    List.append_nil, Wots.encodingInput]

theorem search_query_classification (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput) (attempts start : Nat)
    (input : HashInput) (hinput : input ∈ queriedInputs f
      (search parameter lay tree leaf message attempts start)) :
    ∃ counter, input = Wots.encodingInput parameter lay tree leaf message counter ∧
      (evalWithAnswerFn f (encode parameter lay tree leaf message counter :
        OracleComp HashSpec (Option Encoding)) = none ∨
       (firstEncoding f parameter lay tree leaf message attempts start).map
         (fun pair => Wots.encodingInput parameter lay tree leaf message pair.1) = some input) := by
  induction attempts generalizing start with
  | zero => simp only [search, queriedInputs_pure, List.not_mem_nil] at hinput
  | succ attempts ih =>
      rw [search, queriedInputs_bind, queriedInputs_encode, List.mem_append,
        List.mem_singleton] at hinput
      cases he : evalWithAnswerFn f (encode parameter lay tree leaf message
          (BitVec.ofNat counterBits start) : OracleComp HashSpec (Option Encoding)) with
      | none =>
          simp only [he] at hinput
          rcases hinput with rfl | hinput
          · exact ⟨_, rfl, Or.inl he⟩
          · obtain ⟨counter, hcounter, hcase⟩ := ih (start + 1) hinput
            exact ⟨counter, hcounter, by simpa only [firstEncoding, he] using hcase⟩
      | some encoding =>
          simp only [he, queriedInputs_pure, List.not_mem_nil, or_false] at hinput
          subst input
          refine ⟨_, rfl, Or.inr ?_⟩
          simp only [firstEncoding, he, Option.map_some]

/-- The prepared search cannot itself contain an exceptional encoding query. -/
theorem search_targets_empty_or_miss (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput)
    (table : Table)
    (hentry : table (hashDomainFields (.encoding lay tree leaf)) =
      some ⟨exemptInput f parameter lay tree leaf message, target f parameter lay tree leaf message⟩)
    (input : HashInput)
    (hinput : input ∈ queriedInputs f
      (search parameter lay tree leaf message encodingAttemptLimit 0)) :
    truncateHash (f input) ∉ targets parameter table input := by
  obtain ⟨counter, rfl, hcase⟩ := search_query_classification f parameter lay tree leaf message
    encodingAttemptLimit 0 input hinput
  rw [Wots.encodingInput, targets_at_entry _ _ _ _ _ hentry]
  rcases hcase with hrejected | hexempt
  · split_ifs with hexempt
    · exact Finset.notMem_empty _
    · simp only [Finset.mem_singleton]
      intro hmatch
      have hd := target_decodes f parameter lay tree leaf message
      have hencode := hrejected
      simp only [encode, evalWithAnswerFn_bind, eval_tweakableHash, evalWithAnswerFn_pure] at hencode
      rw [hmatch] at hencode
      rw [hd] at hencode
      cases hencode
  · have hexempt' : exemptInput f parameter lay tree leaf message =
        some (tweakableHashInput parameter (.encoding lay tree leaf)
          (message ++ bytesBE 4 counter)) := hexempt
    rw [ite_eq_left hexempt']
    exact Finset.notMem_empty _

end FORS.Security.ReferenceChoice
end

end

-- FORS/GraphView/HashCalls.lean
section

@[expose] public section

section

/-! Exact hash-call counts (`hashCalls`) of the honest seeded computations on a fixed answer
function: wrappers, chains, one-time keys and tree nodes. Every chain start is one `PRF`: a one-time
key costs `64 + 64 · 3 = 256` calls. -/

open OracleComp OracleSpec

namespace FORS.Security.Prefix

variable [Params]
open Concrete

attribute [local irreducible] encodingAttemptLimit digestAttemptLimit Seeded.treeNode
  Seeded.forsNode Seeded.forsKey Seeded.forsOpen Seeded.treePath Seeded.signLayer chainWalk
  deriveKey
set_option backward.isDefEq.respectTransparency false

def hashCalls {α : Type} (f : QueryImpl HashSpec Id) (computation : OracleComp HashSpec α) : Nat :=
  (queriedInputs f computation).length

@[simp] theorem hashCalls_pure {α : Type} (f : QueryImpl HashSpec Id) (value : α) :
    hashCalls f (pure value) = 0 := rfl

theorem hashCalls_bind {α β : Type} (f : QueryImpl HashSpec Id)
    (computation : OracleComp HashSpec α) (next : α → OracleComp HashSpec β) :
    hashCalls f (computation >>= next) = hashCalls f computation +
      hashCalls f (next (evalWithAnswerFn f computation)) := by
  simp only [hashCalls, queriedInputs_bind, List.length_append]

@[simp] theorem hashCalls_oracleHash (f : QueryImpl HashSpec Id) (input : HashInput) :
    hashCalls f (oracleHash input : OracleComp HashSpec HashOutput) = 1 := by
  simp [hashCalls, oracleHash]

@[simp] theorem hashCalls_tweakableHash (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    hashCalls f (tweakableHash parameter domain payload : OracleComp HashSpec Digest) = 1 := by
  simp only [hashCalls, queriedInputs_tweakableHash, List.length_singleton]

@[simp] theorem hashCalls_deriveKey (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (domain : KeygenDomain) (seed : MasterSeed) :
    hashCalls f (deriveKey parameter domain seed : OracleComp HashSpec Digest) = 1 := by
  simp only [deriveKey, hashCalls_bind, hashCalls_oracleHash, hashCalls_pure, Nat.add_zero]

@[simp] theorem hashCalls_derivePublicSeed (f : QueryImpl HashSpec Id) (seed : MasterSeed) :
    hashCalls f (derivePublicSeed seed : OracleComp HashSpec PublicParameter) = 1 := by
  simp only [derivePublicSeed, hashCalls_bind, hashCalls_oracleHash, hashCalls_pure, Nat.add_zero]

@[simp] theorem hashCalls_derivePrf (f : QueryImpl HashSpec Id) (seed : MasterSeed) :
    hashCalls f (derivePrf seed : OracleComp HashSpec HashOutput) = 1 := by
  simp only [derivePrf, hashCalls_oracleHash]

theorem hashCalls_sequenceFin {α : Type} {n : Nat} (f : QueryImpl HashSpec Id)
    (computation : Fin n → OracleComp HashSpec α) :
    hashCalls f (sequenceFin computation) = ∑ i, hashCalls f (computation i) := by
  induction n with
  | zero => simp [sequenceFin]
  | succ n ih =>
      simp only [sequenceFin, hashCalls_bind, hashCalls_pure, Nat.add_zero, ih,
        Fin.sum_univ_succ]

theorem hashCalls_chainWalk (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex)
    (start steps : Nat) (value : Digest) (hsteps : start + steps ≤ chainLength - 1) :
    hashCalls f (chainWalk parameter lay tree leaf chain start steps value : OracleComp HashSpec Digest) = steps := by
  induction steps generalizing start value with
  | zero => simp only [chainWalk, hashCalls_pure]
  | succ steps ih =>
      rw [chainWalk, hashCalls_bind, dite_eq_left (by omega), hashCalls_tweakableHash, ih _ _ (by omega)]

/-- The 64 chain starts of a one-time key cost 64 seed derivations. -/
theorem hashCalls_otsSecrets (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (seed : MasterSeed) :
    hashCalls f (Seeded.otsSecrets parameter lay tree leaf seed :
      OracleComp HashSpec (ChainIndex → Digest)) = 64 := by
  simp only [Seeded.otsSecrets, hashCalls_sequenceFin, hashCalls_deriveKey]
  decide

/-- A one-time key costs `64 + 64 · 3 = 256` calls. -/
theorem hashCalls_oneTimePublicKey (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (seed : MasterSeed) :
    hashCalls f (Seeded.oneTimePublicKey parameter lay tree leaf seed :
      OracleComp HashSpec (ChainIndex → Digest)) = 256 := by
  simp only [Seeded.oneTimePublicKey, hashCalls_sequenceFin, hashCalls_bind, hashCalls_otsSecrets]
  have walk (chain : ChainIndex) (value : Digest) :
      hashCalls f (chainWalk parameter lay tree leaf chain 0 (chainLength - 1) value :
        OracleComp HashSpec Digest) = chainLength - 1 :=
    hashCalls_chainWalk f parameter lay tree leaf chain 0 (chainLength - 1) value (by omega)
  simp only [walk]
  decide

theorem hashCalls_treeNode (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (seed : MasterSeed) (level nodeIdx : Nat) :
    hashCalls f (Seeded.treeNode parameter lay tree seed level nodeIdx : OracleComp HashSpec Digest) =
      258 * 2 ^ level - 1 := by
  induction level generalizing nodeIdx with
  | zero => simp [Seeded.treeNode, hashCalls_bind, hashCalls_oneTimePublicKey, leafHash]
  | succ level ih =>
      simp only [Seeded.treeNode, hashCalls_bind, ih, hashCalls_tweakableHash]
      have hpos : 0 < 2 ^ level := Nat.two_pow_pos level
      rw [pow_succ]
      omega

end FORS.Security.Prefix

end

section

/-! Counting the hash queries of lifted hash computations: on a fixed answer function, counting
returns the value together with its `hashCalls`. Private randomizer draws contribute zero hash
calls. -/

open OracleComp OracleSpec

namespace FORS.Security.Prefix

variable [Params]
open Concrete QueryCap

attribute [local irreducible] encodingAttemptLimit digestAttemptLimit Seeded.finishSign
  Seeded.signAttempt

theorem counted_lift_hash {α : Type} (computation : OracleComp HashSpec α) :
    counted SourceHash (liftM computation : OracleComp OracleWorld α) =
    (liftM (counted (fun _ => True) computation) : OracleComp OracleWorld (α × Nat)) := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp only [liftM_pure, counted_pure]
  | query_bind input next ih =>
      simp only [liftM_bind]
      change counted SourceHash (liftM (OracleWorld.query (.inr input)) >>= fun output => liftM (next output)) = _
      simp only [counted_query_bind, SourceHash, ite_true, ih, liftM_bind, liftM_pure]
      rfl

theorem eval_counted_hash {α : Type} (f : QueryImpl HashSpec Id) (computation : OracleComp HashSpec α) :
    evalWithAnswerFn f (counted (fun _ => True) computation) =
      (evalWithAnswerFn f computation, hashCalls f computation) := by
  induction computation using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind input next ih =>
      simp only [counted_query_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
        show evalWithAnswerFn f (liftM (HashSpec.query input)) = f input from simulateQ_spec_query f input,
        ih, ite_true]
      simp only [hashCalls, queriedInputs_query_bind, List.length_cons, Nat.add_comm]

theorem fixedHashWorld_counted_lift_hash {α : Type} (f : QueryImpl HashSpec Id)
    (computation : OracleComp HashSpec α) :
    simulateQ (fixedHashWorld f) (counted SourceHash (liftM computation : OracleComp OracleWorld α)) =
      PMF.pure (evalWithAnswerFn f computation, hashCalls f computation) := by
  rw [counted_lift_hash, fixedHashWorld_lift_hash, eval_counted_hash]

end FORS.Security.Prefix

end

section

/-! The exact hash cost of key generation: `PK.seed`, `SK.prf`, the top layer's kept subtree and its
surrogate spine, `258 · 2^k + 1 + 2 (h_top - k)` calls with `k = keptHeight topLayer`
(`258 · 2^h_top + 1` for a full key). -/

open OracleComp OracleSpec

namespace FORS.Security.Prefix

variable [Params]
open Concrete Completeness SeedModel

attribute [local irreducible] Seeded.treeNode Seeded.spineNode Seeded.treeRoot
  programCache

theorem hashCalls_spineNode (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (seed : MasterSeed) (steps : Nat)
    (hsteps : steps ≤ layerHeight lay - keptHeight lay) :
    hashCalls f (Seeded.spineNode parameter lay tree seed steps : OracleComp HashSpec Digest) =
      (258 * 2 ^ keptHeight lay - 1) + 2 * steps := by
  induction steps with
  | zero => simp only [Seeded.spineNode, hashCalls_treeNode, Nat.mul_zero, Nat.add_zero]
  | succ steps ih =>
      have hkl := Completeness.keptHeight_le lay
      have hll := layerHeight_le lay
      have hlevel : keptHeight lay + steps < maxLayerHeight := by omega
      rw [Seeded.spineNode, hashCalls_bind, ih (by omega), hashCalls_bind]
      simp only [Seeded.surrogate, dite_eq_left hlevel, hashCalls_deriveKey]
      split <;> rw [hashCalls_tweakableHash] <;> omega

/-- The cost of a layer's tree root: its kept part and its spine. -/
theorem hashCalls_treeRoot (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (seed : MasterSeed) :
    hashCalls f (Seeded.treeRoot parameter lay tree seed : OracleComp HashSpec Digest) =
      (258 * 2 ^ keptHeight lay - 1) + 2 * (layerHeight lay - keptHeight lay) := by
  rw [Seeded.treeRoot, hashCalls_spineNode f _ _ _ seed _ (le_refl _)]

/-- The hash calls of key generation: `PK.seed`, `SK.prf`, the top layer's kept subtree and its
surrogate spine. -/
def keygenHashCost : Nat :=
  258 * 2 ^ keptHeight topLayer + 1 + 2 * (layerHeight topLayer - keptHeight topLayer)

theorem hashCalls_keygenFromSeed (f : QueryImpl HashSpec Id) (seed : MasterSeed) :
    hashCalls f (Seeded.keygenFromSeed seed) = keygenHashCost := by
  unfold keygenHashCost
  simp only [Seeded.keygenFromSeed, hashCalls_bind, hashCalls_derivePublicSeed, hashCalls_derivePrf,
    hashCalls_treeRoot, hashCalls_pure, Nat.add_zero]
  have := Nat.two_pow_pos (keptHeight topLayer)
  omega

end FORS.Security.Prefix

end

section

/-! The fixed-function cost world (`fixedWorldCost`: private draws are free, hash queries cost one
each), and how mapping the base monad commutes with query logging and with lifting. -/

open OracleComp OracleSpec

namespace FORS.Security.Prefix

variable [Params]
open Concrete Completeness SeedModel
open SeedCoupling
open QueryCap

attribute [local irreducible] digestAttemptLimit encodingAttemptLimit

noncomputable def fixedWorldCost (f : QueryImpl HashSpec Id) :
    QueryImpl OracleWorld (AddWriterT Nat PMF) :=
  (fixedHashWorld f).withAddCost (fun | .inl _ => 0 | .inr _ => 1)

theorem map_logging_query {I J : Type} {spec : OracleSpec I} {target : OracleSpec J}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (outer : QueryImpl target m) (inner : QueryImpl spec (OracleComp target)) (input : I) :
    (outer.writerTMapBase inner.withLogging) input =
      (QueryImpl.withLogging (spec := spec) (fun t => simulateQ outer (inner t))) input := by
  apply WriterT.ext
  simp only [QueryImpl.writerTMapBase, QueryImpl.run_withLogging_apply]
  change simulateQ outer (inner input >>= fun output =>
    pure (output, (show QueryLog spec from [⟨input, output⟩]))) = _
  simp only [simulateQ_bind, simulateQ_pure]

theorem map_lift_query {I J : Type} {spec : OracleSpec I} {target : OracleSpec J}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    {log : Type} [EmptyCollection log] [Append log]
    (outer : QueryImpl target m) (inner : QueryImpl spec (OracleComp target)) (input : I) :
    (outer.writerTMapBase (inner.liftTarget (WriterT log (OracleComp target)))) input =
      (liftM (simulateQ outer (inner input)) : WriterT log m (spec.Range input)) := by
  apply WriterT.ext
  change simulateQ outer ((fun output => (output, (∅ : log))) <$> inner input) = _
  rw [simulateQ_map]
  rfl

end FORS.Security.Prefix

end
end

end

-- FORS/GraphView/Pruned.lean
section

@[expose] public section

section

/-! The exact off-spine address of each surrogate of the top layer's tree: the spine index and the
boundary index at each level. A boundary node is never a kept node, so a surrogate target at this
address cannot overlap a prepared canonical node. The levels count from the top layer's leaves, and
the kept subtree has height `keptHeight topLayer = b - heightBelow topLayer`. -/

open OracleComp OracleSpec

namespace FORS.Security

variable [Params]
open Concrete
attribute [local irreducible] Seeded.treeNode Seeded.treeRoot Seeded.spineNode

theorem xor_one_ne (index : Nat) : Nat.xor index 1 ≠ index := by
  intro heq
  change index ^^^ 1 = index at heq
  by_cases heven : index % 2 = 0
  · rw [Nat.xor_one_of_even (Nat.even_iff.mpr heven)] at heq
    omega
  · have hodd : index % 2 = 1 := by omega
    rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr hodd)] at heq
    omega


def spineIndex (parameter : PublicParameter) (level : Nat) : Nat :=
  subtreePosition parameter / 2 ^ (level - keptHeight topLayer)

def boundaryIndex (parameter : PublicParameter) (level : Nat) : Nat :=
  Nat.xor (spineIndex parameter level) 1

/-- Retained-subtree nodes of the top layer's tree below its root and the unique spine nodes above
it. -/
def KeptNode (parameter : PublicParameter) (level index : Nat) : Prop :=
  if level ≤ keptHeight topLayer then
    index / 2 ^ (keptHeight topLayer - level) = subtreePosition parameter
  else index = spineIndex parameter level

theorem boundary_not_kept (parameter : PublicParameter) (level : Nat)
    (hlevel : keptHeight topLayer ≤ level) : ¬KeptNode parameter level (boundaryIndex parameter level) := by
  unfold KeptNode
  by_cases heq : level = keptHeight topLayer
  · rw [heq]
    simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, Nat.div_one,
      boundaryIndex, spineIndex]
    exact xor_one_ne _
  · rw [ite_eq_right (by omega : ¬level ≤ keptHeight topLayer)]
    exact xor_one_ne _

end FORS.Security

end

section

/-! The candidate's retained structural positions and off-spine surrogate boundary. A one-time key
(its chains and its leaf) is retained when it lies on the path of a landed index; a node of the top
layer's root tree when it is a kept or spine node; a node of a lower layer when it lies above a
retained key. FORS instances are conservatively prepared as well; exact serialized addresses keep
those extra nodes from adding targets to an individual query. The surrogates are nodes of the top
layer's root tree. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.PrunedGraph

variable [Params]

open Concrete Completeness Graph TargetAssignment
attribute [local instance] Classical.propDecidable


/-- The one-time key at leaf `leaf` of tree `tree` of layer `lay` lies on the path of a landed index. -/
def KeyActive (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) : Prop :=
  ∃ index : Index, Landed parameter index ∧ treeIndexAt index lay = tree ∧ leafIndexAt index lay = leaf

/-- The tree `tree` of layer `lay` lies on the path of a landed index. -/
def TreeActive (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) : Prop :=
  ∃ index : Index, Landed parameter index ∧ treeIndexAt index lay = tree

/-- The index bits below the layers above `lay` and its tree: `heightBelow lay + layerHeight lay`
is at most `heightBelow topLayer` below the top layer, and the height at the top. -/
theorem heightBelow_add_layerHeight_le (lay : Layer) (h : lay ≠ topLayer) :
    heightBelow lay + layerHeight lay ≤ heightBelow topLayer := by
  have hlay : lay.val ≠ 0 := fun e => h (Fin.ext e)
  rw [Completeness.layerHeight_of_ne_top lay hlay, Completeness.heightBelow_top]
  simp only [heightBelow]
  have := lay.isLt
  have : numLayers - 1 - lay.val + 1 ≤ numLayers - 1 := by omega
  calc lowerHeight * (numLayers - 1 - lay.val) + lowerHeight
      = lowerHeight * (numLayers - 1 - lay.val + 1) := by ring
    _ ≤ lowerHeight * (numLayers - 1) := Nat.mul_le_mul_left _ this

theorem heightBelow_add_layerHeight_top :
    heightBelow topLayer + layerHeight topLayer = totalHeight := by
  rw [Completeness.layerHeight_top, Completeness.maxLayerHeight_add]

/-- Replacing the bits of a layer's leaf in an index. -/
theorem exists_index_with_leaf (index0 : Index) (lay : Layer) (leaf : LeafIndex)
    (hleaf : leaf.val < 2 ^ layerHeight lay) :
    ∃ index : Index, treeIndexAt index lay = treeIndexAt index0 lay ∧ leafIndexAt index lay = leaf ∧
      index.val / 2 ^ (heightBelow lay + layerHeight lay) = index0.val / 2 ^ (heightBelow lay + layerHeight lay) ∧
      index.val / 2 ^ heightBelow lay = (index0.val / 2 ^ (heightBelow lay + layerHeight lay)) *
        2 ^ layerHeight lay + leaf.val := by
  set B := heightBelow lay
  set L := layerHeight lay
  have hBL : B + L ≤ totalHeight := by
    by_cases h : lay = topLayer
    · subst h; exact le_of_eq heightBelow_add_layerHeight_top
    · have h1 := heightBelow_add_layerHeight_le lay h
      have h2 := heightBelow_add_layerHeight_top
      omega
  set high := index0.val / 2 ^ (B + L)
  set low := index0.val % 2 ^ B
  have hlow : low < 2 ^ B := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hhigh : high < 2 ^ (totalHeight - (B + L)) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
    rw [← pow_add, Nat.sub_add_cancel hBL]
    exact index0.isLt
  have hinner : leaf.val + high * 2 ^ L < 2 ^ (totalHeight - B) := by
    have h1 : (high + 1) * 2 ^ L ≤ 2 ^ (totalHeight - (B + L)) * 2 ^ L := Nat.mul_le_mul_right _ hhigh
    rw [← pow_add, show totalHeight - (B + L) + L = totalHeight - B by omega] at h1
    nlinarith
  have hval : low + (leaf.val + high * 2 ^ L) * 2 ^ B < 2 ^ totalHeight := by
    have h1 : (leaf.val + high * 2 ^ L + 1) * 2 ^ B ≤ 2 ^ (totalHeight - B) * 2 ^ B :=
      Nat.mul_le_mul_right _ hinner
    rw [← pow_add, Nat.sub_add_cancel (by omega)] at h1
    nlinarith
  have hdivB : (low + (leaf.val + high * 2 ^ L) * 2 ^ B) / 2 ^ B = leaf.val + high * 2 ^ L := by
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlow, Nat.zero_add]
  have hdivBL : (low + (leaf.val + high * 2 ^ L) * 2 ^ B) / 2 ^ (B + L) = high := by
    rw [pow_add, ← Nat.div_div_eq_div_mul, hdivB,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hleaf, Nat.zero_add]
  refine ⟨⟨low + (leaf.val + high * 2 ^ L) * 2 ^ B, hval⟩, ?_, ?_, ?_, ?_⟩
  · apply Fin.ext
    exact hdivBL
  · apply Fin.ext
    change (low + (leaf.val + high * 2 ^ L) * 2 ^ B) / 2 ^ B % 2 ^ L = leaf.val
    rw [hdivB, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hleaf]
  · exact hdivBL
  · change (low + (leaf.val + high * 2 ^ L) * 2 ^ B) / 2 ^ B = _
    rw [hdivB]
    ring

/-- A key is retained exactly when its tree is, its leaf is kept and lies in its tree. -/
theorem keyActive_iff (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    KeyActive parameter lay tree leaf ↔
      TreeActive parameter lay tree ∧ Kept parameter lay leaf ∧ leaf.val < 2 ^ layerHeight lay := by
  constructor
  · rintro ⟨index, hland, htree, hleaf⟩
    refine ⟨⟨index, hland, htree⟩, ?_, ?_⟩
    · rw [← hleaf]; exact Completeness.kept_leafIndexAt parameter index hland lay
    · rw [← hleaf]; exact Completeness.leafIndexAt_lt index lay
  · rintro ⟨⟨index0, hland0, htree0⟩, hkept, hrange⟩
    obtain ⟨index, htree, hleaf, hhigh, hmid⟩ := exists_index_with_leaf index0 lay leaf hrange
    refine ⟨index, ?_, htree.trans htree0, hleaf⟩
    unfold Landed
    by_cases htop : lay = topLayer
    · subst htop
      have hb := Completeness.heightBelow_le_subtree
      have hzero : index0.val / 2 ^ (heightBelow topLayer + layerHeight topLayer) = 0 := by
        rw [heightBelow_add_layerHeight_top]; exact Nat.div_eq_of_lt index0.isLt
      rw [hzero, Nat.zero_mul, Nat.zero_add] at hmid
      rw [show subtreeHeight = heightBelow topLayer + (subtreeHeight - heightBelow topLayer) by omega,
        pow_add, ← Nat.div_div_eq_div_mul, hmid]
      unfold Kept at hkept
      rw [Completeness.keptHeight_top] at hkept
      rw [hkept]
      rfl
    · have hle := heightBelow_add_layerHeight_le lay htop
      have hb : heightBelow topLayer ≤ subtreeHeight := Completeness.heightBelow_le_subtree
      have hsplit : subtreeHeight = (heightBelow lay + layerHeight lay) +
          (subtreeHeight - (heightBelow lay + layerHeight lay)) := by omega
      unfold Landed at hland0
      rw [hsplit, pow_add, ← Nat.div_div_eq_div_mul, hhigh, Nat.div_div_eq_div_mul, ← pow_add,
        ← hsplit]
      exact hland0

/-- Some index lands: `s · 2^b`. -/
theorem exists_landed (parameter : PublicParameter) : ∃ index : Index, Landed parameter index := by
  refine ⟨⟨subtreePosition parameter * 2 ^ subtreeHeight, ?_⟩, ?_⟩
  · rw [← subtree_size_mul]
    exact Nat.mul_lt_mul_of_pos_right (subtreePosition_lt parameter) (Nat.two_pow_pos _)
  · unfold Landed
    exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)

theorem treeActive_rootTree (parameter : PublicParameter) : TreeActive parameter topLayer rootTree := by
  obtain ⟨index, hland⟩ := exists_landed parameter
  exact ⟨index, hland, Completeness.treeIndexAt_top index⟩

/-- The key of a layer above the bottom one on the path of a landed index signs a retained tree. -/
theorem treeActive_child (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (hactive : KeyActive parameter lay tree leaf) (hbelow : lay.val + 1 < numLayers) :
    TreeActive parameter ⟨lay.val + 1, hbelow⟩ (childTree lay tree leaf) := by
  obtain ⟨index, hland, htree, hleaf⟩ := hactive
  refine ⟨index, hland, ?_⟩
  rw [← htree, ← hleaf, Completeness.childTree_path_above index lay hbelow]

/-- The top layer's only retained tree is its root tree. -/
theorem treeActive_top (parameter : PublicParameter) (tree : TreeIndex)
    (h : TreeActive parameter topLayer tree) : tree = rootTree := by
  obtain ⟨index, -, htree⟩ := h
  rw [← htree]
  exact Completeness.treeIndexAt_top index

/-- A node at `level` (counted from the leaves) of tree `tree` of layer `lay` is computed by the
honest key: a kept or spine node of the top layer's root tree, or a node above a retained key of a
lower layer. -/
def NodeActive (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (level index : Nat) : Prop :=
  if lay = topLayer then tree = rootTree ∧ KeptNode parameter level index
  else level ≤ layerHeight lay ∧
    ∃ leaf : LeafIndex, KeyActive parameter lay tree leaf ∧ leaf.val / 2 ^ level = index

def active (parameter : PublicParameter) : Position → Prop
  | .chain lay tree leaf _ _ => KeyActive parameter lay tree leaf
  | .leaf lay tree leaf => KeyActive parameter lay tree leaf
  | .node lay tree level index => NodeActive parameter lay tree (level.val + 1) index.val
  | _ => True

/-- The surrogate targets: the off-spine siblings of the top layer's root tree. -/
def boundary (parameter : PublicParameter) (surrogates : Fin maxLayerHeight → Digest) :
    Position → Option Digest
  | .leaf lay tree leaf =>
      if lay = topLayer ∧ tree = rootTree ∧ keptHeight topLayer = 0 ∧ leaf.val = boundaryIndex parameter 0 then
        some (surrogates ⟨0, maxLayerHeight_pos⟩) else none
  | .node lay tree level index =>
      if h : level.val + 1 < maxLayerHeight then
        if lay = topLayer ∧ tree = rootTree ∧ keptHeight topLayer ≤ level.val + 1 ∧
            index.val = boundaryIndex parameter (level.val + 1) then
          some (surrogates ⟨level.val + 1, h⟩) else none
      else none
  | _ => none

theorem boundary_inactive (parameter : PublicParameter) (surrogates : Fin maxLayerHeight → Digest)
    (position : Position) (value : Digest) (hboundary : boundary parameter surrogates position = some value) :
    ¬active parameter position := by
  cases position with
  | chain | fleaf | fnode | froots => simp [boundary] at hboundary
  | leaf lay tree leaf =>
      simp only [boundary] at hboundary
      split at hboundary
      next h =>
        obtain ⟨hlay, htree, hzero, hleaf⟩ := h
        change ¬KeyActive parameter lay tree leaf
        rintro ⟨index, hland, -, hleafAt⟩
        have hkept := Completeness.kept_leafIndexAt parameter index hland lay
        rw [hleafAt, hlay] at hkept
        unfold Kept at hkept
        rw [hzero, pow_zero, Nat.div_one, hleaf] at hkept
        have hpos : keptPosition parameter topLayer = subtreePosition parameter := ite_eq_left rfl
        rw [hpos] at hkept
        simp only [boundaryIndex, spineIndex, hzero, Nat.sub_self, pow_zero, Nat.div_one] at hkept
        exact xor_one_ne _ hkept
      next => simp at hboundary
  | node lay tree level index =>
      simp only [boundary] at hboundary
      split at hboundary
      next hlevel =>
        split at hboundary
        next h =>
          obtain ⟨hlay, htree, hlevel', hindex⟩ := h
          change ¬NodeActive parameter lay tree (level.val + 1) index.val
          unfold NodeActive
          rw [ite_eq_left hlay, hindex]
          exact fun hkept => boundary_not_kept parameter (level.val + 1) hlevel' hkept.2
        next => simp at hboundary
      next => simp at hboundary

theorem spineIndex_lt (parameter : PublicParameter) (level : Nat) :
    spineIndex parameter level < 2 ^ maxLayerHeight := by
  have hsub := subtreePosition_lt parameter
  have hpow : 2 ^ (totalHeight - subtreeHeight) ≤ (2 : Nat) ^ maxLayerHeight := by
    apply Nat.pow_le_pow_right (by decide)
    have := Completeness.maxLayerHeight_add
    have := Completeness.heightBelow_le_subtree
    omega
  exact (Nat.div_le_self _ _).trans_lt (hsub.trans_le hpow)

theorem boundaryIndex_lt (parameter : PublicParameter) (level : Nat) :
    boundaryIndex parameter level < 2 ^ maxLayerHeight :=
  Nat.xor_lt_two_pow (spineIndex_lt parameter level) (Nat.one_lt_two_pow maxLayerHeight_pos.ne')

/-- A positive-height surrogate is targeted at a node-domain address. -/
def boundaryPosition (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (level : Fin maxLayerHeight) (hpositive : 0 < level.val) : Position :=
  .node lay tree ⟨level.val - 1, by have := level.isLt; omega⟩
    ⟨boundaryIndex parameter level.val, boundaryIndex_lt parameter level.val⟩

theorem boundaryPosition_domain (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (level : Fin maxLayerHeight) (hpositive : 0 < level.val) :
    (boundaryPosition parameter lay tree level hpositive).domain =
      .node lay tree level.val (boundaryIndex parameter level.val) := by
  simp only [boundaryPosition, Position.domain, Nat.sub_add_cancel hpositive]

theorem boundaryPosition_value (parameter : PublicParameter) (surrogates : Fin maxLayerHeight → Digest)
    (lay : Layer) (tree : TreeIndex) (level : Fin maxLayerHeight) (hpositive : 0 < level.val)
    (hlay : lay = topLayer) (htree : tree = rootTree) (hlower : keptHeight topLayer ≤ level.val) :
    boundary parameter surrogates (boundaryPosition parameter lay tree level hpositive) =
      some (surrogates level) := by
  simp only [boundaryPosition, boundary, Nat.sub_add_cancel hpositive, level.isLt,
    ↓reduceDIte, hlay, htree, hlower, and_self, ↓reduceIte]

/-- Full outputs at the boundary retain exactly the seed-derived low 128 bits. -/
def initialLabels (parameter : PublicParameter) (surrogates : Fin maxLayerHeight → Digest) :
    CanonicalGraphLabels := fun position =>
  match boundary parameter surrogates position with
  | none => 0
  | some value => (0 : BitVec 128) ++ value

theorem initialLabels_boundary (parameter : PublicParameter) (surrogates : Fin maxLayerHeight → Digest)
    (position : Position) (value : Digest) (hboundary : boundary parameter surrogates position = some value) :
    truncateHash (initialLabels parameter surrogates position) = value := by
  simp only [initialLabels, hboundary]
  change ((0 : BitVec 128) ++ value).extractLsb' 0 128 = value
  exact BitVec.extractLsb'_append_eq_right

/-- The precise address extracted from an outside-subtree forgery has one surrogate target
and no exempt canonical input in the retained graph. -/
theorem referenceTable_surrogate (parameter : PublicParameter)
    (otsSecret : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
    (ftsSecret : ForsSecrets) (surrogates : Fin maxLayerHeight → Digest)
    (labels : CanonicalGraphLabels) (lay : Layer) (tree : TreeIndex)
    (level : Fin maxLayerHeight) (hpositive : 0 < level.val) (hlay : lay = topLayer)
    (htree : tree = rootTree) (hlower : keptHeight topLayer ≤ level.val) :
    referenceTable parameter otsSecret ftsSecret (active parameter) (boundary parameter surrogates)
      labels (hashDomainFields (.node lay tree level.val (boundaryIndex parameter level.val))) =
        some ⟨none, surrogates level⟩ := by
  rw [← boundaryPosition_domain parameter lay tree level hpositive]
  have hb := boundaryPosition_value parameter surrogates lay tree level hpositive hlay htree hlower
  exact referenceTable_boundary parameter otsSecret ftsSecret (active parameter)
    (boundary parameter surrogates) labels (boundaryPosition parameter lay tree level hpositive)
    (boundary_inactive parameter surrogates _ _ hb) _ hb

end FORS.Security.PrunedGraph

end
end

end

-- FORS/GraphView/Correctness.lean
section

@[expose] public section

/-! Canonical graph labels agree with actual seeded computations. The only graph hypotheses are
its query-response consistency and untouched surrogate boundary, which `Reduction/PreparedSample` supplies
for every sample. No correctness of the labels is assumed. -/

open OracleComp OracleSpec
namespace FORS.Security.GraphCorrectness

variable [Params]
open Concrete Completeness Graph PrunedGraph
attribute [local instance] Classical.propDecidable
set_option allowUnsafeReducibility true
attribute [local reducible] digestBits HashSpec Id
set_option allowUnsafeReducibility false
attribute [local irreducible] Seeded.treeNode Seeded.forsNode Seeded.spineNode chainWalk
  sequenceFin

theorem one_lt_leaf_capacity : 1 < 2 ^ maxLayerHeight := Nat.one_lt_two_pow maxLayerHeight_pos.ne'

def otsSecrets (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (seed : MasterSeed) :
    Layer → TreeIndex → LeafIndex → ChainIndex → Digest :=
  fun lay tree leaf chain => Completeness.otsSecret f parameter lay tree leaf seed chain

def ftsSecrets (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (seed : MasterSeed) :
    ForsSecrets :=
  fun index κ leaf => Completeness.forsSecretValue f parameter index κ seed leaf

def surrogates (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (seed : MasterSeed) :
    Fin maxLayerHeight → Digest := fun level =>
  evalWithAnswerFn f (Seeded.surrogate parameter seed level.val : OracleComp HashSpec Digest)

def Consistent (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (seed : MasterSeed)
    (labels : CanonicalGraphLabels) : Prop :=
  ∀ position, active parameter position → labels position =
    f (canonicalGraphInput parameter (otsSecrets f parameter seed) (ftsSecrets f parameter seed)
      position labels)

def BoundaryCorrect (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (seed : MasterSeed)
    (labels : CanonicalGraphLabels) : Prop :=
  ∀ position value, boundary parameter (surrogates f parameter seed) position = some value →
    truncateHash (labels position) = value

-- The instance is passed explicitly so that `unusedSectionVars` sees `hconsistent` use it.
variable (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (seed : MasterSeed)
  (labels : CanonicalGraphLabels) (hconsistent : @Consistent _ f parameter seed labels)

/-! ### The layers' trees

At every layer the labels of a retained tree are its honest values: the kept part (the whole tree
below the top layer) and, in the top layer's root tree, the spine above the kept subtree, whose
siblings are the surrogates. -/

omit f seed labels hconsistent in
theorem keptPosition_lt (lay : Layer) :
    keptPosition parameter lay < 2 ^ (layerHeight lay - keptHeight lay) := by
  by_cases h : lay.val = 0
  · have hl : lay = topLayer := Fin.ext h
    subst hl
    have hpos : keptPosition parameter topLayer = subtreePosition parameter := ite_eq_left rfl
    rw [hpos, Completeness.keptHeight_top, Completeness.layerHeight_top]
    have h1 := Completeness.maxLayerHeight_add
    have h2 := Completeness.heightBelow_le_subtree
    have h3 := subtreeHeight_le_total
    rw [show maxLayerHeight - (subtreeHeight - heightBelow topLayer) = totalHeight - subtreeHeight by omega]
    exact subtreePosition_lt parameter
  · rw [keptPosition_of_ne_top parameter lay h, keptHeight_of_ne_top lay h, Nat.sub_self, pow_zero]
    exact Nat.one_pos

include hconsistent in
theorem chain_value (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (hactive : KeyActive parameter lay tree leaf) (chain : ChainIndex) (step : ChainStep) :
    truncateHash (labels (.chain lay tree leaf chain step)) =
      Chain.honestChain f parameter lay tree leaf chain
        (otsSecrets f parameter seed lay tree leaf chain) (step.val + 1) := by
  obtain ⟨step, hstep⟩ := step
  induction step with
  | zero =>
      rw [hconsistent (.chain lay tree leaf chain ⟨0, hstep⟩) hactive,
        Chain.honestChain_succ _ _ _ _ _ _ _ _ hstep]
      have hz : Chain.honestChain f parameter lay tree leaf chain
          (otsSecrets f parameter seed lay tree leaf chain) 0 =
          otsSecrets f parameter seed lay tree leaf chain := by
        unfold Chain.honestChain
        rw [chainWalk]
        rfl
      rw [hz]
      apply congrArg (fun input : HashInput => truncateHash (f input))
      simp only [canonicalGraphInput, canonicalGraphSlots, Position.domain,
        ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  | succ step ih =>
      have hprev : step < chainLength - 1 := by omega
      rw [hconsistent (.chain lay tree leaf chain ⟨step + 1, hstep⟩) hactive,
        Chain.honestChain_succ _ _ _ _ _ _ _ _ hstep]
      apply congrArg (fun input : HashInput => truncateHash (f input))
      simp only [canonicalGraphInput, canonicalGraphSlots, Position.children, Position.domain]
      simp only [show step + 1 ≠ 0 by omega, show 0 < step + 1 by omega,
        ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [ih hprev]

include hconsistent in
theorem leaf_input (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (hactive : KeyActive parameter lay tree leaf) :
    canonicalGraphInput parameter (otsSecrets f parameter seed) (ftsSecrets f parameter seed)
      (.leaf lay tree leaf) labels = tweakableHashInput parameter (.leaf lay tree leaf)
        (leafPayload (otsEndpoint f parameter lay tree leaf seed)) := by
  unfold canonicalGraphInput canonicalGraphSlots
  simp only [Position.children, Position.domain, List.map_ofFn]
  congr 1
  apply congrArg (fun values : List Digest => values.flatMap (bytesLE 16))
  apply congrArg List.ofFn
  funext chain
  simp only [Function.comp_apply]
  rw [chain_value f parameter seed labels hconsistent lay tree leaf hactive chain]
  rfl

include hconsistent in
theorem leaf_value (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (hactive : KeyActive parameter lay tree leaf) :
    truncateHash (labels (.leaf lay tree leaf)) = node f parameter lay tree seed 0 leaf.val := by
  rw [hconsistent (.leaf lay tree leaf) hactive,
    leaf_input f parameter seed labels hconsistent lay tree leaf hactive, node_zero]
  simp only [leafHash, eval_tweakableHash]

/-- Graph location for a tree node, including the level-zero leaf. -/
def treePosition (lay : Layer) (tree : TreeIndex) :
    (level : Nat) → level ≤ maxLayerHeight → LeafIndex → Position
  | 0, _, index => .leaf lay tree index
  | level + 1, hlevel, index => .node lay tree ⟨level, by omega⟩ index

omit hconsistent in
theorem tree_input (lay : Layer) (tree : TreeIndex) (level : Nat)
    (hlevel : level + 1 ≤ maxLayerHeight) (index : LeafIndex)
    (hindex : 2 * index.val + 1 < 2 ^ maxLayerHeight) :
    canonicalGraphInput parameter (otsSecrets f parameter seed) (ftsSecrets f parameter seed)
      (treePosition lay tree (level + 1) hlevel index) labels =
    tweakableHashInput parameter (.node lay tree (level + 1) index.val)
      (nodePayload
        (truncateHash (labels (treePosition lay tree level (by omega) ⟨2 * index.val, by omega⟩)))
        (truncateHash (labels (treePosition lay tree level (by omega) ⟨2 * index.val + 1, hindex⟩)))) := by
  cases level <;>
    simp [treePosition, canonicalGraphInput, canonicalGraphSlots, Position.children,
      Position.domain, hindex, nodePayload]

omit f parameter seed labels hconsistent in
theorem child_index_bound {height level index : Nat} (hlevel : level + 1 ≤ height)
    (hindex : index < 2 ^ (height - (level + 1))) :
    2 * index + 1 < 2 ^ (height - level) := by
  have hsub : height - level = height - (level + 1) + 1 := by omega
  rw [hsub, Nat.pow_succ]
  omega

omit f parameter seed labels hconsistent in
theorem double_div_pow (index level bit : Nat) (hbit : bit < 2) :
    (2 * index + bit) / 2 ^ (level + 1) = index / 2 ^ level := by
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ level), ← Nat.div_div_eq_div_mul]
  have hdiv : (2 * index + bit) / 2 = index := by omega
  rw [hdiv]

omit f seed labels hconsistent in
/-- A node of the kept part of a retained tree is retained. -/
theorem treePosition_active_below (lay : Layer) (tree : TreeIndex) (htree : TreeActive parameter lay tree)
    (level : Nat) (hlevel : level ≤ maxLayerHeight) (hlower : level ≤ keptHeight lay) (index : LeafIndex)
    (hindex : index.val < 2 ^ (layerHeight lay - level))
    (hkept : index.val / 2 ^ (keptHeight lay - level) = keptPosition parameter lay) :
    active parameter (treePosition lay tree level hlevel index) := by
  have hKL := Completeness.keptHeight_le lay
  cases level with
  | zero =>
      refine (keyActive_iff parameter lay tree index).2 ⟨htree, ?_, ?_⟩
      · simpa only [Kept, Nat.sub_zero] using hkept
      · simpa only [Nat.sub_zero] using hindex
  | succ level =>
      change NodeActive parameter lay tree (level + 1) index.val
      unfold NodeActive
      by_cases htop : lay = topLayer
      · subst htop
        rw [ite_eq_left rfl]
        refine ⟨treeActive_top parameter tree htree, ?_⟩
        have hpos : keptPosition parameter topLayer = subtreePosition parameter := ite_eq_left rfl
        unfold KeptNode
        rw [ite_eq_left hlower, ← hpos]
        exact hkept
      · rw [ite_eq_right htop]
        have hpow : 2 ^ (level + 1) * 2 ^ (layerHeight lay - (level + 1)) = 2 ^ layerHeight lay := by
          rw [← pow_add]; congr 1; omega
        have hleaf : index.val * 2 ^ (level + 1) < 2 ^ maxLayerHeight := by
          have : index.val * 2 ^ (level + 1) < 2 ^ layerHeight lay := by
            rw [← hpow, Nat.mul_comm (2 ^ (level + 1))]
            exact Nat.mul_lt_mul_of_pos_right hindex (Nat.two_pow_pos _)
          exact this.trans_le (Nat.pow_le_pow_right (by decide) (layerHeight_le lay))
        refine ⟨by omega, ⟨index.val * 2 ^ (level + 1), hleaf⟩, ?_, ?_⟩
        · refine (keyActive_iff parameter lay tree _).2 ⟨htree, ?_, ?_⟩
          · have hlay : lay.val ≠ 0 := fun e => htop (Fin.ext e)
            apply kept_of_ne_top parameter lay hlay
            change index.val * 2 ^ (level + 1) < 2 ^ layerHeight lay
            rw [← hpow, Nat.mul_comm (2 ^ (level + 1))]
            exact Nat.mul_lt_mul_of_pos_right hindex (Nat.two_pow_pos _)
          · change index.val * 2 ^ (level + 1) < 2 ^ layerHeight lay
            rw [← hpow, Nat.mul_comm (2 ^ (level + 1))]
            exact Nat.mul_lt_mul_of_pos_right hindex (Nat.two_pow_pos _)
        · change index.val * 2 ^ (level + 1) / 2 ^ (level + 1) = index.val
          exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)

include hconsistent in
/-- The labels of the kept part of a retained tree are the honest nodes. -/
theorem tree_value_below (lay : Layer) (tree : TreeIndex) (htree : TreeActive parameter lay tree)
    (level : Nat) (hlevel : level ≤ maxLayerHeight) (hlower : level ≤ keptHeight lay) (index : LeafIndex)
    (hindex : index.val < 2 ^ (layerHeight lay - level))
    (hkept : index.val / 2 ^ (keptHeight lay - level) = keptPosition parameter lay) :
    truncateHash (labels (treePosition lay tree level hlevel index)) =
      node f parameter lay tree seed level index.val := by
  have hKL := Completeness.keptHeight_le lay
  induction level generalizing index with
  | zero =>
      exact leaf_value f parameter seed labels hconsistent lay tree index
        ((keyActive_iff parameter lay tree index).2 ⟨htree,
          by simpa only [Kept, Nat.sub_zero] using hkept, by simpa only [Nat.sub_zero] using hindex⟩)
  | succ level ih =>
      have hchildren := child_index_bound (Nat.le_trans hlower hKL) hindex
      have hglobal : 2 * index.val + 1 < 2 ^ maxLayerHeight :=
        hchildren.trans_le ((Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans
          (Nat.pow_le_pow_right (by decide) (layerHeight_le lay)))
      have hsub : keptHeight lay - level = keptHeight lay - (level + 1) + 1 := by omega
      have hleft : (2 * index.val) / 2 ^ (keptHeight lay - level) = keptPosition parameter lay := by
        rw [hsub, show 2 * index.val = 2 * index.val + 0 by omega, double_div_pow _ _ 0 (by decide)]
        exact hkept
      have hright : (2 * index.val + 1) / 2 ^ (keptHeight lay - level) = keptPosition parameter lay := by
        rw [hsub, double_div_pow _ _ 1 (by decide)]
        exact hkept
      rw [hconsistent _ (treePosition_active_below parameter lay tree htree (level + 1) hlevel hlower
          index hindex hkept),
        tree_input f parameter seed labels lay tree level hlevel index hglobal, node_succ,
        ih (by omega) (by omega) _ (by change 2 * index.val < _; omega) hleft,
        ih (by omega) (by omega) _ hchildren hright]

/-! The spine of the top layer's root tree. -/

omit f seed labels hconsistent in
theorem spineIndex_range (level : Nat) (hlower : keptHeight topLayer ≤ level)
    (hupper : level ≤ maxLayerHeight) : spineIndex parameter level < 2 ^ (maxLayerHeight - level) := by
  unfold spineIndex
  apply (Nat.div_lt_iff_lt_mul (by positivity)).2
  rw [← Nat.pow_add]
  have hk := keptPosition_lt parameter topLayer
  have hpos : keptPosition parameter topLayer = subtreePosition parameter := ite_eq_left rfl
  rw [hpos, Completeness.layerHeight_top] at hk
  rw [show maxLayerHeight - level + (level - keptHeight topLayer) =
    maxLayerHeight - keptHeight topLayer by omega]
  exact hk

omit f seed labels hconsistent in
theorem spineIndex_step (level : Nat) (hlower : keptHeight topLayer ≤ level) :
    spineIndex parameter (level + 1) = spineIndex parameter level / 2 := by
  unfold spineIndex
  rw [show level + 1 - keptHeight topLayer = (level - keptHeight topLayer) + 1 by omega,
    Nat.pow_succ, Nat.div_div_eq_div_mul]

omit f seed labels hconsistent in
theorem spinePosition_active (level : Nat) (hlower : keptHeight topLayer ≤ level)
    (hupper : level ≤ maxLayerHeight) :
    active parameter (treePosition topLayer rootTree level hupper
      ⟨spineIndex parameter level, (spineIndex_range parameter level hlower hupper).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))⟩) := by
  have hpos : keptPosition parameter topLayer = subtreePosition parameter := ite_eq_left rfl
  cases level with
  | zero =>
      have hb : keptHeight topLayer = 0 := by omega
      refine (keyActive_iff parameter topLayer rootTree _).2 ⟨?_, ?_, ?_⟩
      · obtain ⟨index, hland⟩ : ∃ index : Index, Landed parameter index := by
          refine ⟨⟨subtreePosition parameter * 2 ^ subtreeHeight, ?_⟩, ?_⟩
          · rw [← subtree_size_mul]
            exact Nat.mul_lt_mul_of_pos_right (subtreePosition_lt parameter) (Nat.two_pow_pos _)
          · unfold Landed
            exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)
        exact ⟨index, hland, Completeness.treeIndexAt_top index⟩
      · simp [Kept, spineIndex, hb, hpos]
      · rw [Completeness.layerHeight_top]
        exact (spineIndex_range parameter 0 hlower hupper).trans_le
          (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  | succ level =>
      change NodeActive parameter topLayer rootTree (level + 1) (spineIndex parameter (level + 1))
      unfold NodeActive
      rw [ite_eq_left rfl]
      refine ⟨rfl, ?_⟩
      unfold KeptNode
      split
      next h =>
        have heq : level + 1 = keptHeight topLayer := by omega
        simp [spineIndex, heq]
      next => trivial

omit hconsistent in
theorem boundary_tree_value (hboundary : BoundaryCorrect f parameter seed labels)
    (level : Fin maxLayerHeight) (hlower : keptHeight topLayer ≤ level.val) :
    truncateHash (labels (treePosition topLayer rootTree level.val (by have := level.isLt; exact Nat.le_of_lt this)
      ⟨boundaryIndex parameter level.val, boundaryIndex_lt parameter level.val⟩)) =
        evalWithAnswerFn f (Seeded.surrogate parameter seed level.val : OracleComp HashSpec Digest) := by
  apply hboundary
  obtain ⟨level, hlevel⟩ := level
  cases level with
  | zero =>
      have hb : keptHeight topLayer = 0 := by change keptHeight topLayer ≤ 0 at hlower; omega
      simp [treePosition, boundary, hb, surrogates]
  | succ level =>
      simp [treePosition, boundary, hlevel, hlower, surrogates]

omit hconsistent in
theorem tree_input_ordered (lay : Layer) (tree : TreeIndex) (level : Nat)
    (hlevel : level + 1 ≤ maxLayerHeight) (current : LeafIndex) :
    canonicalGraphInput parameter (otsSecrets f parameter seed) (ftsSecrets f parameter seed)
      (treePosition lay tree (level + 1) hlevel
        ⟨current.val / 2, (Nat.div_le_self _ _).trans_lt current.isLt⟩) labels =
    tweakableHashInput parameter (.node lay tree (level + 1) (current.val / 2))
      (orderedPayload (current.val.testBit 0)
        (truncateHash (labels (treePosition lay tree level (by omega) current)))
        (truncateHash (labels (treePosition lay tree level (by omega)
          ⟨Nat.xor current.val 1, Nat.xor_lt_two_pow current.isLt one_lt_leaf_capacity⟩)))) := by
  have hglobal : 2 * (current.val / 2) + 1 < 2 ^ maxLayerHeight := by
    have hc := current.isLt
    have hpos : 0 < maxLayerHeight := maxLayerHeight_pos
    have h2 : 2 ^ maxLayerHeight = 2 * 2 ^ (maxLayerHeight - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    omega
  rw [tree_input f parameter seed labels lay tree level hlevel _ hglobal]
  have hparts := Nat.div_add_mod current.val 2
  cases hb : current.val.testBit 0 with
  | false =>
      have hm := Nat.mod_two_eq_zero_iff_testBit_zero.mpr hb
      have hcurrent : (⟨2 * (current.val / 2), by omega⟩ : LeafIndex) = current := Fin.ext (by dsimp only; omega)
      have hsibling : (⟨2 * (current.val / 2) + 1, hglobal⟩ : LeafIndex) =
          ⟨Nat.xor current.val 1, Nat.xor_lt_two_pow current.isLt one_lt_leaf_capacity⟩ := by
        apply Fin.ext
        change 2 * (current.val / 2) + 1 = current.val ^^^ 1
        rw [Nat.xor_one_of_even (Nat.even_iff.mpr hm)]
        omega
      simp only [orderedPayload, Bool.false_eq_true, ↓reduceIte, hcurrent, hsibling]
  | true =>
      have hm := Nat.mod_two_eq_one_iff_testBit_zero.mpr hb
      have hcurrent : (⟨2 * (current.val / 2) + 1, hglobal⟩ : LeafIndex) = current := Fin.ext (by dsimp only; omega)
      have hsibling : (⟨2 * (current.val / 2), by omega⟩ : LeafIndex) =
          ⟨Nat.xor current.val 1, Nat.xor_lt_two_pow current.isLt one_lt_leaf_capacity⟩ := by
        apply Fin.ext
        change 2 * (current.val / 2) = current.val ^^^ 1
        rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr hm)]
        omega
      simp only [orderedPayload, ↓reduceIte, hcurrent, hsibling]

include hconsistent in
theorem spine_value (hboundary : BoundaryCorrect f parameter seed labels) (steps : Nat)
    (hupper : keptHeight topLayer + steps ≤ maxLayerHeight) :
    truncateHash (labels (treePosition topLayer rootTree (keptHeight topLayer + steps) hupper
      ⟨spineIndex parameter (keptHeight topLayer + steps), spineIndex_lt parameter _⟩)) =
      evalWithAnswerFn f (Seeded.spineNode parameter topLayer rootTree seed steps : OracleComp HashSpec Digest) := by
  have hpos : keptPosition parameter topLayer = subtreePosition parameter := ite_eq_left rfl
  have htree : TreeActive parameter topLayer rootTree := by
    refine ⟨⟨subtreePosition parameter * 2 ^ subtreeHeight, ?_⟩, ?_, Completeness.treeIndexAt_top _⟩
    · rw [← subtree_size_mul]
      exact Nat.mul_lt_mul_of_pos_right (subtreePosition_lt parameter) (Nat.two_pow_pos _)
    · unfold Landed
      exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)
  induction steps with
  | zero =>
      have hb : keptHeight topLayer ≤ maxLayerHeight := by omega
      have hk := keptPosition_lt parameter topLayer
      rw [hpos] at hk
      have hi : subtreePosition parameter < 2 ^ maxLayerHeight :=
        hk.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _) |>.trans
          (Nat.pow_le_pow_right (by decide) (layerHeight_le topLayer)))
      simp only [Nat.add_zero, spineIndex, Nat.sub_self, pow_zero, Nat.div_one]
      rw [Seeded.spineNode]
      have hv := tree_value_below f parameter seed labels hconsistent topLayer rootTree htree
        (keptHeight topLayer) hb le_rfl ⟨subtreePosition parameter, hi⟩ hk (by simp [hpos])
      exact hv
  | succ steps ih =>
      have hprev : keptHeight topLayer + steps ≤ maxLayerHeight := by omega
      have hact := spinePosition_active parameter (keptHeight topLayer + (steps + 1)) (by omega) hupper
      have hlevel : keptHeight topLayer + steps < maxLayerHeight := by omega
      have hbnd := boundary_tree_value f parameter seed labels hboundary
        ⟨keptHeight topLayer + steps, hlevel⟩ (by change keptHeight topLayer ≤ keptHeight topLayer + steps; omega)
      rw [hconsistent _ hact]
      have hparent := spineIndex_step parameter (keptHeight topLayer + steps) (by omega)
      have hposn : (⟨spineIndex parameter (keptHeight topLayer + (steps + 1)), spineIndex_lt parameter _⟩ : LeafIndex) =
          ⟨spineIndex parameter (keptHeight topLayer + steps) / 2,
            (Nat.div_le_self _ _).trans_lt (spineIndex_lt parameter _)⟩ := by
        apply Fin.ext
        simpa only [Nat.add_assoc] using hparent
      rw [hposn]
      have hinput := tree_input_ordered f parameter seed labels topLayer rootTree
        (keptHeight topLayer + steps) hupper
        ⟨spineIndex parameter (keptHeight topLayer + steps), spineIndex_lt parameter _⟩
      refine (congrArg (fun input : HashInput => truncateHash (f input)) hinput).trans ?_
      rw [Seeded.spineNode]
      simp only [evalWithAnswerFn_bind]
      have hi := ih hprev
      have hs : truncateHash (labels (treePosition topLayer rootTree (keptHeight topLayer + steps) hprev
          ⟨Nat.xor (spineIndex parameter (keptHeight topLayer + steps)) 1,
            Nat.xor_lt_two_pow (spineIndex_lt parameter _) one_lt_leaf_capacity⟩)) =
          evalWithAnswerFn f (Seeded.surrogate parameter seed (keptHeight topLayer + steps) :
            OracleComp HashSpec Digest) := hbnd
      have hidx : spineIndex parameter (keptHeight topLayer + steps) =
          keptPosition parameter topLayer / 2 ^ steps := by
        simp only [spineIndex, Nat.add_sub_cancel_left, hpos]
      cases hb : (keptPosition parameter topLayer / 2 ^ steps).testBit 0 <;>
        simp only [Bool.false_eq_true, ↓reduceIte, eval_tweakableHash]
      all_goals
        apply congrArg (fun input : HashInput => truncateHash (f input))
        have hb' := hb
        rw [← hidx] at hb'
        simp only [orderedPayload, hb', Bool.false_eq_true, ↓reduceIte]
        rw [hi, hs, hidx]

include hconsistent in
theorem chain_input (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (hactive : KeyActive parameter lay tree leaf) (chain : ChainIndex) (step : ChainStep) :
    canonicalGraphInput parameter (otsSecrets f parameter seed) (ftsSecrets f parameter seed)
      (.chain lay tree leaf chain step) labels =
    tweakableHashInput parameter (.chain lay tree leaf chain step)
      (bytesLE 16 (Chain.honestChain f parameter lay tree leaf chain
        (otsSecrets f parameter seed lay tree leaf chain) step.val)) := by
  obtain ⟨step, hstep⟩ := step
  cases step with
  | zero =>
      have hz : Chain.honestChain f parameter lay tree leaf chain
          (otsSecrets f parameter seed lay tree leaf chain) 0 =
          otsSecrets f parameter seed lay tree leaf chain := by
        unfold Chain.honestChain
        rw [chainWalk]
        rfl
      rw [hz]
      simp [canonicalGraphInput, canonicalGraphSlots, Position.domain]
  | succ step =>
      simp only [canonicalGraphInput, canonicalGraphSlots, Position.children, Position.domain]
      simp only [show step + 1 ≠ 0 by omega, show 0 < step + 1 by omega,
        ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [chain_value f parameter seed labels hconsistent lay tree leaf hactive chain ⟨step, by omega⟩]

omit f parameter seed labels hconsistent in
theorem quotient_range (height level index : Nat) (hlevel : level ≤ height)
    (hindex : index < 2 ^ height) : index / 2 ^ level < 2 ^ (height - level) := by
  apply (Nat.div_lt_iff_lt_mul (by positivity)).2
  rw [← Nat.pow_add, Nat.sub_add_cancel hlevel]
  exact hindex

omit f seed labels hconsistent in
theorem pathNode_kept (lay : Layer) (leaf : LeafIndex) (hkept : Kept parameter lay leaf) (level : Nat)
    (hlevel : level ≤ keptHeight lay) :
    (leaf.val / 2 ^ level) / 2 ^ (keptHeight lay - level) = keptPosition parameter lay := by
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_of_le hlevel]
  exact hkept

omit f seed labels hconsistent in
theorem pathSibling_kept (lay : Layer) (leaf : LeafIndex) (hkept : Kept parameter lay leaf) (level : Nat)
    (hlevel : level < keptHeight lay) :
    (Nat.xor (leaf.val / 2 ^ level) 1) / 2 ^ (keptHeight lay - level) = keptPosition parameter lay := by
  change ((leaf.val / 2 ^ level) ^^^ 1) / 2 ^ (keptHeight lay - level) = _
  rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega)), Nat.xor_zero,
    pathNode_kept parameter lay leaf hkept level (by omega)]

omit hconsistent in
theorem canonicalPath_below (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (level : Nat) (hlower : level < keptHeight lay) :
    canonicalTreePath f parameter lay tree seed leaf level =
      node f parameter lay tree seed level (Nat.xor (leaf.val / 2 ^ level) 1) := by
  have hlevel : level < layerHeight lay := hlower.trans_le (Completeness.keptHeight_le lay)
  rw [canonicalTreePath, dite_eq_left hlevel, eval_treePath, ite_eq_left hlower]

omit f seed labels hconsistent in
/-- Above the kept part there is only the top layer's spine. -/
theorem top_of_above_kept (lay : Layer) (level : Nat) (hlevel : level ≤ layerHeight lay)
    (habove : ¬level ≤ keptHeight lay) : lay = topLayer := by
  by_contra htop
  have hlay : lay.val ≠ 0 := fun e => htop (Fin.ext e)
  rw [keptHeight_of_ne_top lay hlay] at habove
  exact habove hlevel

omit f seed labels hconsistent in
theorem treeActive_of_key (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (hactive : KeyActive parameter lay tree leaf) : TreeActive parameter lay tree :=
  ((keyActive_iff parameter lay tree leaf).1 hactive).1

omit f seed labels hconsistent in
theorem leaf_lt_of_key (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (hactive : KeyActive parameter lay tree leaf) : leaf.val < 2 ^ layerHeight lay :=
  ((keyActive_iff parameter lay tree leaf).1 hactive).2.2

omit f seed labels hconsistent in
theorem kept_of_key (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (hactive : KeyActive parameter lay tree leaf) : Kept parameter lay leaf :=
  ((keyActive_iff parameter lay tree leaf).1 hactive).2.1

include hconsistent in
theorem tree_path_value (hboundary : BoundaryCorrect f parameter seed labels)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (hactive : KeyActive parameter lay tree leaf)
    (level : Nat) (hlevel : level ≤ layerHeight lay) :
    truncateHash (labels (treePosition lay tree level (hlevel.trans (layerHeight_le lay))
      ⟨leaf.val / 2 ^ level, (Nat.div_le_self _ _).trans_lt leaf.isLt⟩)) =
    merkleValue f parameter (fun height index => .node lay tree height index) leaf.val
      (canonicalTreePath f parameter lay tree seed leaf)
      (node f parameter lay tree seed 0 leaf.val) level := by
  have hkept := kept_of_key parameter lay tree leaf hactive
  have hrange := leaf_lt_of_key parameter lay tree leaf hactive
  by_cases hlower : level ≤ keptHeight lay
  · rw [tree_value_below f parameter seed labels hconsistent lay tree
      (treeActive_of_key parameter lay tree leaf hactive) level _ hlower _
      (quotient_range (layerHeight lay) level leaf.val hlevel hrange)
      (pathNode_kept parameter lay leaf hkept level hlower)]
    symm
    rw [merkleValue, merkleFold_treeFold]
    exact eval_treeFold_path f parameter lay tree seed leaf _ level
      (fun k hk => canonicalPath_below f parameter seed lay tree leaf k (by omega))
  · have htop := top_of_above_kept lay level hlevel hlower
    subst htop
    have htree := treeActive_top parameter tree (treeActive_of_key parameter _ tree leaf hactive)
    subst htree
    have hpos : keptPosition parameter topLayer = subtreePosition parameter := ite_eq_left rfl
    have hb : keptHeight topLayer ≤ level := by omega
    have hsum : keptHeight topLayer + (level - keptHeight topLayer) = level := Nat.add_sub_of_le hb
    have hindex : leaf.val / 2 ^ level = spineIndex parameter level := by
      rw [← hsum, kept_div parameter topLayer leaf hkept, hpos]
      simp only [spineIndex, Nat.add_sub_cancel_left]
    have hposition : (⟨leaf.val / 2 ^ level, (Nat.div_le_self _ _).trans_lt leaf.isLt⟩ : LeafIndex) =
        ⟨spineIndex parameter level, spineIndex_lt parameter level⟩ := Fin.ext hindex
    rw [hposition]
    have hspine := spine_value f parameter seed labels hconsistent hboundary
      (level - keptHeight topLayer) (by rw [hsum]; exact hlevel.trans (layerHeight_le _))
    simp only [hsum] at hspine
    rw [hspine]
    symm
    rw [merkleValue, merkleFold_treeFold]
    simpa only [hsum] using eval_treeFold_spine f parameter topLayer rootTree seed leaf hkept _
      (fun k hk => canonicalPath_below f parameter seed topLayer rootTree leaf k hk)
      (level - keptHeight topLayer) (fun k hk => canonicalTreePath_surrogate f parameter topLayer rootTree
        seed leaf (keptHeight topLayer + k) (by omega) (by omega))

include hconsistent in
theorem tree_path_sibling (hboundary : BoundaryCorrect f parameter seed labels)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (hactive : KeyActive parameter lay tree leaf)
    (level : Nat) (hlevel : level < layerHeight lay) :
    truncateHash (labels (treePosition lay tree level (Nat.le_of_lt (hlevel.trans_le (layerHeight_le lay)))
      ⟨Nat.xor (leaf.val / 2 ^ level) 1,
        Nat.xor_lt_two_pow ((Nat.div_le_self _ _).trans_lt leaf.isLt) one_lt_leaf_capacity⟩)) =
      canonicalTreePath f parameter lay tree seed leaf level := by
  have hkept := kept_of_key parameter lay tree leaf hactive
  have hrange := leaf_lt_of_key parameter lay tree leaf hactive
  by_cases hlower : level < keptHeight lay
  · rw [canonicalPath_below f parameter seed lay tree leaf level hlower]
    exact tree_value_below f parameter seed labels hconsistent lay tree
      (treeActive_of_key parameter lay tree leaf hactive) level _ (by omega) _
      (Nat.xor_lt_two_pow (quotient_range (layerHeight lay) level leaf.val (Nat.le_of_lt hlevel) hrange)
        (Nat.one_lt_two_pow (by omega)))
      (pathSibling_kept parameter lay leaf hkept level hlower)
  · have htop := top_of_above_kept lay (level + 1) hlevel (by omega)
    subst htop
    have htree := treeActive_top parameter tree (treeActive_of_key parameter _ tree leaf hactive)
    subst htree
    have hpos : keptPosition parameter topLayer = subtreePosition parameter := ite_eq_left rfl
    have hb : keptHeight topLayer ≤ level := by omega
    have hindex : leaf.val / 2 ^ level = spineIndex parameter level := by
      have hsum : keptHeight topLayer + (level - keptHeight topLayer) = level := Nat.add_sub_of_le hb
      rw [← hsum, kept_div parameter topLayer leaf hkept, hpos]
      simp only [spineIndex, Nat.add_sub_cancel_left]
    have hposition : (⟨Nat.xor (leaf.val / 2 ^ level) 1,
        Nat.xor_lt_two_pow ((Nat.div_le_self _ _).trans_lt leaf.isLt) one_lt_leaf_capacity⟩ : LeafIndex) =
        ⟨boundaryIndex parameter level, boundaryIndex_lt parameter level⟩ := by
      apply Fin.ext
      exact congrArg (fun index => Nat.xor index 1) hindex
    rw [hposition, canonicalTreePath_surrogate f parameter topLayer rootTree seed leaf level hb hlevel]
    exact boundary_tree_value f parameter seed labels hboundary
      ⟨level, hlevel.trans_le (layerHeight_le _)⟩ hb

include hconsistent in
/-- The exempt input at each retained path node is exactly the canonical verifier-fold input. -/
theorem tree_path_input (hboundary : BoundaryCorrect f parameter seed labels)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (hactive : KeyActive parameter lay tree leaf)
    (level : Nat) (hlevel : level < layerHeight lay) :
    canonicalGraphInput parameter (otsSecrets f parameter seed) (ftsSecrets f parameter seed)
      (treePosition lay tree (level + 1) (hlevel.trans_le (layerHeight_le lay))
        ⟨leaf.val / 2 ^ (level + 1), (Nat.div_le_self _ _).trans_lt leaf.isLt⟩) labels =
    merkleInput f parameter (fun height index => .node lay tree height index) leaf.val
      (canonicalTreePath f parameter lay tree seed leaf)
      (node f parameter lay tree seed 0 leaf.val) level := by
  have hparent : (⟨leaf.val / 2 ^ (level + 1), (Nat.div_le_self _ _).trans_lt leaf.isLt⟩ : LeafIndex) =
      ⟨(leaf.val / 2 ^ level) / 2,
        (Nat.div_le_self _ _).trans_lt ((Nat.div_le_self _ _).trans_lt leaf.isLt)⟩ := by
    apply Fin.ext
    change leaf.val / 2 ^ (level + 1) = (leaf.val / 2 ^ level) / 2
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  rw [hparent, tree_input_ordered f parameter seed labels lay tree level _
    ⟨leaf.val / 2 ^ level, (Nat.div_le_self _ _).trans_lt leaf.isLt⟩,
    tree_path_value f parameter seed labels hconsistent hboundary lay tree leaf hactive level
      (Nat.le_of_lt hlevel),
    tree_path_sibling f parameter seed labels hconsistent hboundary lay tree leaf hactive level hlevel]
  simp only [merkleInput]
  have hbit : (leaf.val / 2 ^ level).testBit 0 = leaf.val.testBit level := by
    simpa only [Nat.zero_add] using (Nat.testBit_add leaf.val 0 level).symm
  rw [hbit, Nat.div_div_eq_div_mul, ← Nat.pow_succ]

omit f seed labels hconsistent in
theorem tree_path_active (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (hactive : KeyActive parameter lay tree leaf) (level : Nat) (hlevel : level ≤ layerHeight lay) :
    active parameter (treePosition lay tree level (hlevel.trans (layerHeight_le lay))
      ⟨leaf.val / 2 ^ level, (Nat.div_le_self _ _).trans_lt leaf.isLt⟩) := by
  have hkept := kept_of_key parameter lay tree leaf hactive
  have hrange := leaf_lt_of_key parameter lay tree leaf hactive
  by_cases hlower : level ≤ keptHeight lay
  · exact treePosition_active_below parameter lay tree (treeActive_of_key parameter lay tree leaf hactive)
      level _ hlower _ (quotient_range (layerHeight lay) level leaf.val hlevel hrange)
      (pathNode_kept parameter lay leaf hkept level hlower)
  · have htop := top_of_above_kept lay level hlevel hlower
    subst htop
    have htree := treeActive_top parameter tree (treeActive_of_key parameter _ tree leaf hactive)
    subst htree
    have hpos : keptPosition parameter topLayer = subtreePosition parameter := ite_eq_left rfl
    have hb : keptHeight topLayer ≤ level := by omega
    have hsum : keptHeight topLayer + (level - keptHeight topLayer) = level := Nat.add_sub_of_le hb
    have hindex : leaf.val / 2 ^ level = spineIndex parameter level := by
      rw [← hsum, kept_div parameter topLayer leaf hkept, hpos]
      simp only [spineIndex, Nat.add_sub_cancel_left]
    have hposition : (⟨leaf.val / 2 ^ level, (Nat.div_le_self _ _).trans_lt leaf.isLt⟩ : LeafIndex) =
        ⟨spineIndex parameter level, spineIndex_lt parameter level⟩ := Fin.ext hindex
    rw [hposition]
    exact spinePosition_active parameter level hb _

include hconsistent in
/-- The label at the root of a retained tree is the tree's root. -/
theorem tree_root_value (hboundary : BoundaryCorrect f parameter seed labels)
    (lay : Layer) (tree : TreeIndex) (htree : TreeActive parameter lay tree) :
    truncateHash (labels (treePosition lay tree (layerHeight lay) (layerHeight_le lay)
      ⟨0, Nat.two_pow_pos _⟩)) =
      evalWithAnswerFn f (Seeded.treeRoot parameter lay tree seed : OracleComp HashSpec Digest) := by
  by_cases htop : lay = topLayer
  · subst htop
    have htr := treeActive_top parameter tree htree
    subst htr
    have hb := Completeness.keptHeight_le topLayer
    have hsum : keptHeight topLayer + (layerHeight topLayer - keptHeight topLayer) = layerHeight topLayer :=
      Nat.add_sub_of_le hb
    have hpos : keptPosition parameter topLayer = subtreePosition parameter := ite_eq_left rfl
    have hindex : spineIndex parameter (layerHeight topLayer) = 0 := by
      have hk := keptPosition_lt parameter topLayer
      rw [hpos] at hk
      exact Nat.div_eq_of_lt hk
    have hs := spine_value f parameter seed labels hconsistent hboundary
      (layerHeight topLayer - keptHeight topLayer) (by rw [hsum]; exact layerHeight_le _)
    simp only [hsum, hindex] at hs
    simpa only [Seeded.treeRoot] using hs
  · have hlay : lay.val ≠ 0 := fun e => htop (Fin.ext e)
    have hkh := keptHeight_of_ne_top lay hlay
    have hkp := keptPosition_of_ne_top parameter lay hlay
    have hv := tree_value_below f parameter seed labels hconsistent lay tree htree (layerHeight lay)
      (layerHeight_le lay) (le_of_eq hkh.symm) ⟨0, Nat.two_pow_pos _⟩ (by simp)
      (by simp [hkp])
    rw [hv, Seeded.treeRoot, hkh, Nat.sub_self, Seeded.spineNode, hkh, hkp]
    rfl

/-! ### FORS

Every FORS position is prepared. Its label is the honest value: a leaf the hash of its secret, a
node the honest node, and `froots` the FORS public key, `T_k` of the trees' roots (`keyLabels`). -/

section ForsTrees

variable (index : Index) (κ : FTree)

omit hconsistent in
theorem fleaf_input (leaf : FLeaf) :
    canonicalGraphInput parameter (otsSecrets f parameter seed) (ftsSecrets f parameter seed)
      (.fleaf index κ leaf) labels =
    tweakableHashInput parameter (.forsLeaf index κ leaf)
      (bytesLE 16 (Completeness.forsSecretValue f parameter index κ seed leaf)) := by
  simp only [canonicalGraphInput, canonicalGraphSlots, Position.domain, ftsSecrets,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]

include hconsistent in
theorem fleaf_value (leaf : FLeaf) :
    truncateHash (labels (.fleaf index κ leaf)) = Completeness.forsLeafValue f parameter index κ seed leaf := by
  rw [hconsistent (.fleaf index κ leaf) trivial, fleaf_input]
  rfl

/-- Graph location for a FORS node, including the level-zero leaf. -/
def forsPosition : (level : Nat) → level ≤ forsHeight → FLeaf → Position
  | 0, _, leaf => .fleaf index κ leaf
  | level + 1, hlevel, nd => .fnode index κ ⟨level, by omega⟩ nd

omit hconsistent in
theorem fnode_input (level : Nat) (hlevel : level + 1 ≤ forsHeight) (nd : FLeaf)
    (hindex : 2 * nd.val + 1 < 2 ^ forsHeight) :
    canonicalGraphInput parameter (otsSecrets f parameter seed) (ftsSecrets f parameter seed)
      (forsPosition index κ (level + 1) hlevel nd) labels =
    tweakableHashInput parameter (.forsNode index κ ⟨level, by omega⟩ nd)
      (nodePayload
        (truncateHash (labels (forsPosition index κ level (by omega) ⟨2 * nd.val, by omega⟩)))
        (truncateHash (labels (forsPosition index κ level (by omega) ⟨2 * nd.val + 1, hindex⟩)))) := by
  cases level <;>
    simp [forsPosition, canonicalGraphInput, canonicalGraphSlots, Position.children,
      Position.domain, hindex, nodePayload]

include hconsistent in
theorem fnode_value (level : Nat) (hlevel : level ≤ forsHeight) (nd : FLeaf)
    (hindex : nd.val < 2 ^ (forsHeight - level)) :
    truncateHash (labels (forsPosition index κ level hlevel nd)) =
      Completeness.forsNodeValue f parameter index κ seed level nd.val := by
  induction level generalizing nd with
  | zero =>
      rw [show forsPosition index κ 0 hlevel nd = .fleaf index κ nd from rfl,
        fleaf_value f parameter seed labels hconsistent, Completeness.forsNodeValue_zero]
  | succ level ih =>
      have hchildren := child_index_bound hlevel hindex
      have hglobal : 2 * nd.val + 1 < 2 ^ forsHeight :=
        hchildren.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
      rw [hconsistent (forsPosition index κ (level + 1) hlevel nd) (by trivial),
        fnode_input f parameter seed labels index κ level hlevel nd hglobal,
        Completeness.forsNodeValue_succ f parameter index κ seed level nd.val (by omega)]
      rw [ih (by omega) _ (by change 2 * nd.val < _; omega), ih (by omega) _ hchildren]
      exact congrArg (fun d : FLeaf => truncateHash (f (tweakableHashInput parameter
        (.forsNode index κ ⟨level, by omega⟩ d)
        (nodePayload (Completeness.forsNodeValue f parameter index κ seed level (2 * nd.val))
          (Completeness.forsNodeValue f parameter index κ seed level (2 * nd.val + 1))))))
        (Fin.ext (Nat.mod_eq_of_lt nd.isLt).symm)

/-- The FORS public key as a graph label: `T_k` of the tree roots, at `froots`. -/
def keyLabels : Digest := truncateHash (labels (.froots index))

include hconsistent in
theorem fors_key_value :
    keyLabels labels index =
      evalWithAnswerFn f (Seeded.forsKey parameter index seed : OracleComp HashSpec Digest) := by
  have ha := Params.forsHeight_ge
  rw [Completeness.forsKey_eq, Completeness.eval_forsPublicKey, keyLabels,
    hconsistent (.froots index) trivial]
  apply congrArg (fun input : HashInput => truncateHash (f input))
  unfold canonicalGraphInput canonicalGraphSlots
  simp only [Position.children, Position.domain, List.map_ofFn, rootsPayload]
  congr 1
  apply congrArg (fun values : List Digest => values.flatMap (bytesLE 16))
  apply congrArg List.ofFn
  funext κ'
  simp only [Function.comp_apply, Completeness.rootValue]
  have h : truncateHash (labels (.fnode index κ' Position.rootLevel ⟨0, Nat.two_pow_pos _⟩)) =
      Completeness.forsNodeValue f parameter index κ' seed (forsHeight - 1 + 1) 0 :=
    fnode_value f parameter seed labels hconsistent index κ' (forsHeight - 1 + 1) (by omega)
      ⟨0, Nat.two_pow_pos _⟩ (Nat.two_pow_pos _)
  rw [show forsHeight - 1 + 1 = forsHeight by omega] at h
  exact h

/-! #### Paths -/

omit hconsistent in
theorem fors_input_ordered (level : Nat) (hlevel : level + 1 ≤ forsHeight) (current : FLeaf) :
    canonicalGraphInput parameter (otsSecrets f parameter seed) (ftsSecrets f parameter seed)
      (forsPosition index κ (level + 1) hlevel
        ⟨current.val / 2, (Nat.div_le_self _ _).trans_lt current.isLt⟩) labels =
    tweakableHashInput parameter (.forsNode index κ ⟨level, by omega⟩
        ⟨current.val / 2, (Nat.div_le_self _ _).trans_lt current.isLt⟩)
      (orderedPayload (current.val.testBit 0)
        (truncateHash (labels (forsPosition index κ level (by omega) current)))
        (truncateHash (labels (forsPosition index κ level (by omega)
          ⟨Nat.xor current.val 1, Nat.xor_lt_two_pow current.isLt
            (Nat.one_lt_two_pow (by have := Params.forsHeight_ge; omega))⟩)))) := by
  have hglobal : 2 * (current.val / 2) + 1 < 2 ^ forsHeight := by
    have hc := current.isLt
    have : 2 ^ forsHeight = 2 * 2 ^ (forsHeight - 1) := by
      rw [← Nat.pow_succ']; congr 1; have := Params.forsHeight_ge; omega
    omega
  rw [fnode_input f parameter seed labels index κ level hlevel _ hglobal]
  cases hb : current.val.testBit 0 with
  | false =>
      have hm := Nat.mod_two_eq_zero_iff_testBit_zero.mpr hb
      have hcurrent : (⟨2 * (current.val / 2), by omega⟩ : FLeaf) = current :=
        Fin.ext (by change 2 * (current.val / 2) = current.val; omega)
      have hsibling : (⟨2 * (current.val / 2) + 1, hglobal⟩ : FLeaf) =
          ⟨Nat.xor current.val 1, Nat.xor_lt_two_pow current.isLt
            (Nat.one_lt_two_pow (by have := Params.forsHeight_ge; omega))⟩ := by
        apply Fin.ext
        change 2 * (current.val / 2) + 1 = current.val ^^^ 1
        rw [Nat.xor_one_of_even (Nat.even_iff.mpr hm)]
        omega
      simp only [orderedPayload, Bool.false_eq_true, ↓reduceIte, hcurrent, hsibling]
  | true =>
      have hm := Nat.mod_two_eq_one_iff_testBit_zero.mpr hb
      have hcurrent : (⟨2 * (current.val / 2) + 1, hglobal⟩ : FLeaf) = current :=
        Fin.ext (by change 2 * (current.val / 2) + 1 = current.val; omega)
      have hsibling : (⟨2 * (current.val / 2), by omega⟩ : FLeaf) =
          ⟨Nat.xor current.val 1, Nat.xor_lt_two_pow current.isLt
            (Nat.one_lt_two_pow (by have := Params.forsHeight_ge; omega))⟩ := by
        apply Fin.ext
        change 2 * (current.val / 2) = current.val ^^^ 1
        rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr hm)]
        omega
      simp only [orderedPayload, ↓reduceIte, hcurrent, hsibling]

include hconsistent in
theorem fors_path_value (leaf : FLeaf) (level : Nat) (hlevel : level ≤ forsHeight) :
    truncateHash (labels (forsPosition index κ level hlevel
      ⟨leaf.val / 2 ^ level, (Nat.div_le_self _ _).trans_lt leaf.isLt⟩)) =
    merkleValue f parameter (Fors.forsDomain index κ) leaf.val
      (Fors.extendPath (Fors.canonicalPath f parameter index κ seed leaf))
      (Completeness.forsLeafValue f parameter index κ seed leaf) level := by
  rw [fnode_value f parameter seed labels hconsistent index κ level hlevel _
    (quotient_range forsHeight level leaf.val hlevel leaf.isLt)]
  symm
  rw [merkleValue, Fors.merkleFold_forsFold _ _ _ _ _ _ hlevel, ← Completeness.forsNodeValue_zero]
  exact Completeness.eval_forsFold_path f parameter index κ seed leaf _ level hlevel (fun _ _ _ => rfl)

include hconsistent in
theorem fors_path_sibling (leaf : FLeaf) (level : Nat) (hlevel : level < forsHeight) :
    truncateHash (labels (forsPosition index κ level (Nat.le_of_lt hlevel)
      ⟨Nat.xor (leaf.val / 2 ^ level) 1,
        Nat.xor_lt_two_pow ((Nat.div_le_self _ _).trans_lt leaf.isLt)
          (Nat.one_lt_two_pow (by have := Params.forsHeight_ge; omega))⟩)) =
      Fors.extendPath (Fors.canonicalPath f parameter index κ seed leaf) level := by
  rw [Fors.extendPath, dite_eq_left hlevel, Fors.canonicalPath]
  exact fnode_value f parameter seed labels hconsistent index κ level (Nat.le_of_lt hlevel) _
    (Nat.xor_lt_two_pow (quotient_range forsHeight level leaf.val (Nat.le_of_lt hlevel) leaf.isLt)
      (Nat.one_lt_two_pow (by omega)))

include hconsistent in
theorem fors_path_input (leaf : FLeaf) (level : Nat) (hlevel : level < forsHeight) :
    canonicalGraphInput parameter (otsSecrets f parameter seed) (ftsSecrets f parameter seed)
      (forsPosition index κ (level + 1) hlevel
        ⟨leaf.val / 2 ^ (level + 1), (Nat.div_le_self _ _).trans_lt leaf.isLt⟩) labels =
    merkleInput f parameter (Fors.forsDomain index κ) leaf.val
      (Fors.extendPath (Fors.canonicalPath f parameter index κ seed leaf))
      (Completeness.forsLeafValue f parameter index κ seed leaf) level := by
  have hparent : (⟨leaf.val / 2 ^ (level + 1), (Nat.div_le_self _ _).trans_lt leaf.isLt⟩ : FLeaf) =
      ⟨(leaf.val / 2 ^ level) / 2,
        (Nat.div_le_self _ _).trans_lt ((Nat.div_le_self _ _).trans_lt leaf.isLt)⟩ := by
    apply Fin.ext
    change leaf.val / 2 ^ (level + 1) = (leaf.val / 2 ^ level) / 2
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  rw [hparent, fors_input_ordered f parameter seed labels index κ level hlevel
    ⟨leaf.val / 2 ^ level, (Nat.div_le_self _ _).trans_lt leaf.isLt⟩,
    fors_path_value f parameter seed labels hconsistent index κ leaf level (Nat.le_of_lt hlevel),
    fors_path_sibling f parameter seed labels hconsistent index κ leaf level hlevel]
  simp only [merkleInput]
  have hbit : (leaf.val / 2 ^ level).testBit 0 = leaf.val.testBit level := by
    simpa only [Nat.zero_add] using (Nat.testBit_add leaf.val 0 level).symm
  rw [hbit]
  congr 1
  rw [Fors.forsDomain, dite_eq_left ⟨by omega, by omega⟩]
  congr 1
  apply Fin.ext
  change leaf.val / 2 ^ level / 2 = leaf.val / 2 ^ (level + 1) % 2 ^ forsHeight
  rw [Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt leaf.isLt), Nat.pow_succ, Nat.div_div_eq_div_mul]

end ForsTrees

/-- Material tables with their full hash outputs truncated exactly as key derivation does. -/
def materialOts (material : SeedModel.Material) : Layer → TreeIndex → LeafIndex → ChainIndex → Digest :=
  fun lay tree leaf chain => truncateHash (material.2 (.inl (lay, tree, leaf, chain)))

def materialFts (material : SeedModel.Material) : ForsSecrets :=
  fun index κ leaf => truncateHash (material.2 (.inr (.inl (index, κ, leaf))))

def materialSurrogates (material : SeedModel.Material) : Fin maxLayerHeight → Digest :=
  fun level => truncateHash (material.2 (.inr (.inr level)))

omit parameter labels hconsistent in
theorem materialOts_eq (material : SeedModel.Material) (hagrees : SeedModel.PreparedAgreement f seed material) :
    materialOts material = otsSecrets f (SeedModel.parameter material) seed := by
  funext lay tree leaf chain
  exact (SeedModel.eval_ots_prepared f seed material hagrees lay tree leaf chain).symm

omit parameter labels hconsistent in
theorem materialFts_eq (material : SeedModel.Material) (hagrees : SeedModel.PreparedAgreement f seed material) :
    materialFts material = ftsSecrets f (SeedModel.parameter material) seed := by
  funext index κ leaf
  exact (SeedModel.eval_fors_prepared f seed material hagrees index κ leaf).symm

omit parameter labels hconsistent in
theorem materialSurrogates_eq (material : SeedModel.Material)
    (hagrees : SeedModel.PreparedAgreement f seed material) :
    materialSurrogates material = surrogates f (SeedModel.parameter material) seed := by
  funext level
  unfold surrogates
  rw [Seeded.surrogate, dite_eq_left level.isLt]
  exact (SeedModel.eval_surrogate_prepared f seed material hagrees level).symm

end FORS.Security.GraphCorrectness
end

end

-- FORS/GraphView/Sampling.lean
section

@[expose] public section

/-! Actual lazy-oracle graph preparation equals independent full-output labels followed by
canonical cache programming. Pruned positions keep their initial boundary labels. -/

open OracleComp OracleSpec

namespace FORS.Security.Graph

variable [Params]
open Concrete Completeness

attribute [local irreducible] canonicalGraphInput canonicalGraphSlots

noncomputable opaque graphLabelsSampleable : SampleableType CanonicalGraphLabels :=
  SampleableType.ofFintype CanonicalGraphLabels
noncomputable local instance : SampleableType CanonicalGraphLabels := graphLabelsSampleable

variable (parameter : PublicParameter)
  (otsSecret : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
  (ftsSecret : ForsSecrets)

def FreshPositions (positions : List Position) (cache : QueryCache HashSpec) : Prop :=
  ∀ position ∈ positions, ∀ labels,
    cache (canonicalGraphInput parameter otsSecret ftsSecret position labels) = none

theorem freshPositions_of_structural (positions : List Position) (cache : QueryCache HashSpec)
    (hfresh : FreshStructural parameter cache) :
    FreshPositions parameter otsSecret ftsSecret positions cache := by
  intro position _ labels
  rw [canonicalGraphInput]
  exact hfresh position _

theorem freshPositions_tail (position : Position) (rest : List Position)
    (hnodup : (position :: rest).Nodup) (cache : QueryCache HashSpec)
    (hfresh : FreshPositions parameter otsSecret ftsSecret (position :: rest) cache)
    (labels : CanonicalGraphLabels) (output : HashOutput) :
    FreshPositions parameter otsSecret ftsSecret rest
      (cache.cacheQuery (canonicalGraphInput parameter otsSecret ftsSecret position labels) output) := by
  intro next hnext values
  rw [QueryCache.cacheQuery_of_ne]
  · exact hfresh next (List.mem_cons_of_mem _ hnext) values
  · apply canonicalGraphInput_separated
    intro heq
    subst next
    exact (List.nodup_cons.mp hnodup).1 hnext

noncomputable def samplePrepare : List Position → CanonicalGraphLabels → QueryCache HashSpec →
    ProbComp (CanonicalGraphLabels × QueryCache HashSpec)
  | [], labels, cache => pure (labels, cache)
  | position :: rest, labels, cache => do
      let output ← $ᵗ HashOutput
      samplePrepare rest (Function.update labels position output)
        (cache.cacheQuery (canonicalGraphInput parameter otsSecret ftsSecret position labels) output)

theorem run_prepare_eq_sample (positions : List Position) (hnodup : positions.Nodup)
    (labels : CanonicalGraphLabels) (cache : QueryCache HashSpec)
    (hfresh : FreshPositions parameter otsSecret ftsSecret positions cache) :
    (simulateQ randomOracle (prepare parameter otsSecret ftsSecret positions labels)).run cache =
      samplePrepare parameter otsSecret ftsSecret positions labels cache := by
  induction positions generalizing labels cache with
  | nil => rfl
  | cons position rest ih =>
      simp only [prepare, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      rw [QueryImpl.withCaching_run_none _ (hfresh position List.mem_cons_self labels)]
      simp only [bind_map_left, samplePrepare]
      change (($ᵗ HashOutput) >>= _) = (($ᵗ HashOutput) >>= _)
      apply bind_congr
      intro output
      exact ih (List.nodup_cons.mp hnodup).2 _ _
        (freshPositions_tail parameter otsSecret ftsSecret position rest hnodup cache hfresh labels output)

def replayPrepare (answers : CanonicalGraphLabels) : List Position → CanonicalGraphLabels →
    QueryCache HashSpec → CanonicalGraphLabels × QueryCache HashSpec
  | [], labels, cache => (labels, cache)
  | position :: rest, labels, cache =>
      replayPrepare answers rest (Function.update labels position (answers position))
        (cache.cacheQuery (canonicalGraphInput parameter otsSecret ftsSecret position labels) (answers position))

theorem replayPrepare_congr (left right : CanonicalGraphLabels) (positions : List Position)
    (hagrees : ∀ position ∈ positions, left position = right position)
    (labels : CanonicalGraphLabels) (cache : QueryCache HashSpec) :
    replayPrepare parameter otsSecret ftsSecret left positions labels cache =
      replayPrepare parameter otsSecret ftsSecret right positions labels cache := by
  induction positions generalizing labels cache with
  | nil => rfl
  | cons position rest ih =>
      simp only [replayPrepare, hagrees position List.mem_cons_self]
      exact ih (fun p hp => hagrees p (List.mem_cons_of_mem _ hp)) _ _

theorem replayPrepare_update (answers : CanonicalGraphLabels) (positions : List Position)
    (position : Position) (hposition : position ∉ positions) (output : HashOutput)
    (labels : CanonicalGraphLabels) (cache : QueryCache HashSpec) :
    replayPrepare parameter otsSecret ftsSecret (Function.update answers position output) positions labels cache =
      replayPrepare parameter otsSecret ftsSecret answers positions labels cache := by
  apply replayPrepare_congr
  intro other hother
  apply Function.update_of_ne
  intro heq
  subst other
  exact hposition hother

/-- The selected rows are independent uniform full hash outputs; no independence condition on
the secret-derived canonical input strings is assumed. Their exact separation suffices. -/
theorem evalDist_samplePrepare_eq_uniform (positions : List Position) (hnodup : positions.Nodup)
    (labels : CanonicalGraphLabels) (cache : QueryCache HashSpec) :
    samplePrepare parameter otsSecret ftsSecret positions labels cache =ᵈ ((fun answers => replayPrepare parameter otsSecret ftsSecret answers positions labels cache) <$>
        ($ᵗ CanonicalGraphLabels)) := by
  induction positions generalizing labels cache with
  | nil =>
      simp only [samplePrepare, replayPrepare, map_eq_bind_pure_comp]
      exact (OracleComp.EvalDistEq.bind_const ($ᵗ CanonicalGraphLabels) (pure (labels, cache))).symm
  | cons position rest ih =>
      obtain ⟨hposition, hrest⟩ := List.nodup_cons.mp hnodup
      have hextract := FiniteGraphSampling.evalDist_table_extract position
        (fun answers output => pure (replayPrepare parameter otsSecret ftsSecret answers rest
          (Function.update labels position output)
          (cache.cacheQuery (canonicalGraphInput parameter otsSecret ftsSecret position labels) output)))
      rw [map_eq_bind_pure_comp]
      change samplePrepare parameter otsSecret ftsSecret (position :: rest) labels cache =ᵈ (do
          let answers ← $ᵗ CanonicalGraphLabels
          pure (replayPrepare parameter otsSecret ftsSecret answers rest
            (Function.update labels position (answers position))
            (cache.cacheQuery (canonicalGraphInput parameter otsSecret ftsSecret position labels) (answers position))))
      refine EvalDistEq.trans ?_ hextract.symm
      simp_rw [replayPrepare_update parameter otsSecret ftsSecret _ rest position hposition]
      rw [samplePrepare]
      refine EvalDistEq.bind_right _ fun output => ?_
      exact (ih hrest _ _).trans (by rw [map_eq_bind_pure_comp]; exact EvalDistEq.rfl)

theorem evalDist_prepare_uniform (positions : List Position) (hnodup : positions.Nodup)
    (labels : CanonicalGraphLabels) (cache : QueryCache HashSpec)
    (hfresh : FreshPositions parameter otsSecret ftsSecret positions cache) :
    ((simulateQ randomOracle (prepare parameter otsSecret ftsSecret positions labels)).run cache) =ᵈ ((fun answers => replayPrepare parameter otsSecret ftsSecret answers positions labels cache) <$>
        ($ᵗ CanonicalGraphLabels)) := by
  rw [run_prepare_eq_sample parameter otsSecret ftsSecret positions hnodup labels cache hfresh]
  exact evalDist_samplePrepare_eq_uniform parameter otsSecret ftsSecret positions hnodup labels cache

omit parameter otsSecret ftsSecret in
def completedLabels (positions : List Position) (initial answers : CanonicalGraphLabels) :
    CanonicalGraphLabels := fun position => if position ∈ positions then answers position else initial position

def programGraphCache (positions : List Position) (labels : CanonicalGraphLabels)
    (cache : QueryCache HashSpec) : QueryCache HashSpec :=
  positions.foldl (fun current position =>
    current.cacheQuery (canonicalGraphInput parameter otsSecret ftsSecret position labels)
      (labels position)) cache

theorem replayPrepare_eq_program (answers target : CanonicalGraphLabels) (positions : List Position)
    (hsorted : positions.Pairwise (fun left right => left.depth ≤ right.depth))
    (before : CanonicalGraphLabels) (cache : QueryCache HashSpec)
    (hbefore : ∀ position, position ∉ positions → before position = target position)
    (hanswers : ∀ position ∈ positions, answers position = target position) :
    replayPrepare parameter otsSecret ftsSecret answers positions before cache =
      (target, programGraphCache parameter otsSecret ftsSecret positions target cache) := by
  induction positions generalizing before cache with
  | nil =>
      have heq : before = target := funext fun position => hbefore position (by simp)
      rw [heq]
      rfl
  | cons first rest ih =>
      obtain ⟨hdepth, hsorted⟩ := List.pairwise_cons.mp hsorted
      have hinput : canonicalGraphInput parameter otsSecret ftsSecret first before =
          canonicalGraphInput parameter otsSecret ftsSecret first target := by
        apply canonicalGraphInput_congr
        intro child hchild
        apply congrArg truncateHash
        apply hbefore
        intro hmem
        have hlt := Position.depth_lt_of_mem_children hchild
        rcases List.mem_cons.mp hmem with heq | hmem
        · subst child; omega
        · have := hdepth child hmem; omega
      have hafter : ∀ position, position ∉ rest →
          Function.update before first (target first) position = target position := by
        intro position hposition
        by_cases heq : position = first
        · subst position; exact Function.update_self _ _ _
        · rw [Function.update_of_ne heq]
          exact hbefore position (fun hmem => (List.mem_cons.mp hmem).elim heq hposition)
      rw [replayPrepare, hanswers first List.mem_cons_self, hinput]
      exact ih hsorted _ _ hafter (fun position hposition =>
        hanswers position (List.mem_cons_of_mem _ hposition))

/-- All canonical addresses can be computed from the final independent labels. Inactive
positions keep their initial values, so no random-oracle value replaces a pruned surrogate. -/
theorem evalDist_prepare_programmed (positions : List Position) (hnodup : positions.Nodup)
    (hsorted : positions.Pairwise (fun left right => left.depth ≤ right.depth))
    (initial : CanonicalGraphLabels) (cache : QueryCache HashSpec)
    (hfresh : FreshPositions parameter otsSecret ftsSecret positions cache) :
    ((simulateQ randomOracle (prepare parameter otsSecret ftsSecret positions initial)).run cache) =ᵈ ((fun answers =>
        let labels := completedLabels positions initial answers
        (labels, programGraphCache parameter otsSecret ftsSecret positions labels cache)) <$>
        ($ᵗ CanonicalGraphLabels)) := by
  refine (evalDist_prepare_uniform parameter otsSecret ftsSecret positions hnodup initial cache hfresh).trans ?_
  have hfun : (fun answers => replayPrepare parameter otsSecret ftsSecret answers positions initial cache) =
      (fun answers =>
        let labels := completedLabels positions initial answers
        (labels, programGraphCache parameter otsSecret ftsSecret positions labels cache)) := by
    funext answers
    exact replayPrepare_eq_program parameter otsSecret ftsSecret answers
      (completedLabels positions initial answers) positions hsorted initial cache
      (fun position hposition => by simp only [completedLabels, ite_eq_right hposition])
      (fun position hposition => by simp only [completedLabels, ite_eq_left hposition])
  rw [hfun]

theorem evalDist_activeGraph_programmed (active : Position → Prop) (initial : CanonicalGraphLabels)
    (cache : QueryCache HashSpec) (hfresh : FreshStructural parameter cache) :
    ((simulateQ randomOracle
      (prepare parameter otsSecret ftsSecret (graphOrder active) initial)).run cache) =ᵈ ((fun answers =>
        let labels := completedLabels (graphOrder active) initial answers
        (labels, programGraphCache parameter otsSecret ftsSecret (graphOrder active) labels cache)) <$>
        ($ᵗ CanonicalGraphLabels)) :=
  evalDist_prepare_programmed parameter otsSecret ftsSecret (graphOrder active)
    (graphOrder_nodup active) (graphOrder_sorted active) initial cache
    (freshPositions_of_structural parameter otsSecret ftsSecret _ cache hfresh)

/-- Eager independent graph programming preserves every actual-world continuation. Query
counts already included in the output remain unchanged; preparation itself is unobserved. -/
theorem evalDist_graph_continuation {α : Type} (program : OracleComp OracleWorld α)
    (active : Position → Prop) (initial : CanonicalGraphLabels)
    (cache : QueryCache HashSpec) (hfresh : FreshStructural parameter cache) :
    ((simulateQ romImpl program).run' cache) =ᵈ (do
        let answers ← $ᵗ CanonicalGraphLabels
        let labels := completedLabels (graphOrder active) initial answers
        (simulateQ romImpl program).run'
          (programGraphCache parameter otsSecret ftsSecret (graphOrder active) labels cache)) := by
  refine (SeedCoupling.evalDist_presample_computation program
    (liftM (prepare parameter otsSecret ftsSecret (graphOrder active) initial) :
      OracleComp OracleWorld CanonicalGraphLabels) cache).trans ?_
  rw [simulate_lift_hash]
  refine ((evalDist_activeGraph_programmed parameter otsSecret ftsSecret active initial cache
    hfresh).bind_left _).trans ?_
  rw [bind_map_left]

end FORS.Security.Graph
end

end

-- FORS/LazyRun/Graph.lean
section

@[expose] public section

/-! A concrete programmed graph for the candidate's hash inputs. Canonical WOTS chain and FORS leaf
answers are programmed from independent digest coordinates. Ordinary queries are monitored before a
hidden input can expose its successor. -/

open OracleComp OracleSpec ENNReal
namespace FORS.Security.HiddenGraph

variable [Params]
attribute [local instance] Classical.propDecidable

inductive Coordinate where
  | chain (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chainIdx : ChainIndex)
      (position : Digit)
  | fors (index : Index) (κ : FTree) (leaf : FLeaf) (position : Fin 2)
  deriving DecidableEq

instance coordinateFintype : Fintype Coordinate where
  elems :=
    (Finset.univ.image fun x : Layer × TreeIndex × LeafIndex × ChainIndex × Digit =>
      Coordinate.chain x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) ∪
    (Finset.univ.image fun x : Index × FTree × FLeaf × Fin 2 =>
      Coordinate.fors x.1 x.2.1 x.2.2.1 x.2.2.2)
  complete
    | .chain lay tree leaf chainIdx position => Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ (lay, tree, leaf, chainIdx, position)))
    | .fors index κ leaf position => Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ (index, κ, leaf, position)))

inductive Address where
  | chain (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chainIdx : ChainIndex)
      (step : ChainStep)
  | fleaf (index : Index) (κ : FTree) (leaf : FLeaf)
  deriving DecidableEq

instance addressFintype : Fintype Address where
  elems :=
    (Finset.univ.image fun x : Layer × TreeIndex × LeafIndex × ChainIndex × ChainStep =>
      Address.chain x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) ∪
    (Finset.univ.image fun x : Index × FTree × FLeaf => Address.fleaf x.1 x.2.1 x.2.2)
  complete
    | .chain lay tree leaf chainIdx step => Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ (lay, tree, leaf, chainIdx, step)))
    | .fleaf index κ leaf => Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ (index, κ, leaf)))

def Address.position : Address → Position
  | .chain lay tree leaf chainIdx step => .chain lay tree leaf chainIdx step
  | .fleaf index κ leaf => .fleaf index κ leaf

def Address.inputCoordinate : Address → Coordinate
  | .chain lay tree leaf chainIdx step =>
      .chain lay tree leaf chainIdx ⟨step.val, by have := step.isLt; omega⟩
  | .fleaf index κ leaf => .fors index κ leaf 0

def Address.outputCoordinate : Address → Coordinate
  | .chain lay tree leaf chainIdx step =>
      .chain lay tree leaf chainIdx ⟨step.val + 1, by have := step.isLt; omega⟩
  | .fleaf index κ leaf => .fors index κ leaf 1

/-- Only the retained WOTS chains and the FORS leaf rows are programmed. -/
def candidateActive (parameter : PublicParameter) (address : Address) : Prop :=
  PrunedGraph.active parameter address.position

def input (parameter : PublicParameter) (query : Address × Digest) : HashInput :=
  tweakableHashInput parameter query.1.position.domain (bytesLE 16 query.2)

theorem input_injective (parameter : PublicParameter) : Function.Injective (input parameter) := by
  intro left right heq
  have hfields := (tweakableInput_injective heq).1
  have hpayload := (tweakableInput_injective heq).2.2
  have hposition := Position.domain_injective
    (hashFields_injective left.1.position.domain_inRange right.1.position.domain_inRange hfields)
  have haddress : left.1 = right.1 := by
    cases hleft : left.1 <;> cases hright : right.1 <;>
      simp only [hleft, hright, Address.position, Position.chain.injEq,
        Position.fleaf.injEq, reduceCtorEq] at hposition <;> simp_all
  exact Prod.ext haddress (bytesLE_injective hpayload)

noncomputable def parse (parameter : PublicParameter) (active : Address → Prop) (bytes : HashInput) :
    Option (Address × Digest) :=
  if h : ∃ query, input parameter query = bytes ∧ active query.1 then some h.choose else none

theorem parse_some_iff (parameter : PublicParameter) (active : Address → Prop) (bytes : HashInput) (query : Address × Digest) :
    parse parameter active bytes = some query ↔ bytes = input parameter query ∧ active query.1 := by
  unfold parse
  split
  · rename_i hex
    rw [Option.some.injEq]
    constructor
    · intro heq; rw [← heq]; exact ⟨hex.choose_spec.1.symm, hex.choose_spec.2⟩
    · intro heq; exact input_injective parameter (hex.choose_spec.1.trans heq.1)
  · rename_i hnone
    constructor
    · intro h; cases h
    · intro heq; exact False.elim (hnone ⟨query, heq.1.symm, heq.2⟩)

theorem parse_input (parameter : PublicParameter) (active : Address → Prop) (query : Address × Digest) (hactive : active query.1) :
    parse parameter active (input parameter query) = some query :=
  (parse_some_iff parameter active _ query).mpr ⟨rfl, hactive⟩

attribute [local irreducible] parse input Prefix.combine

abbrev Table := Coordinate → Digest

/-- The high half of every canonical answer remains explicit and adversary visible. -/
noncomputable def answer (parameter : PublicParameter) (active : Address → Prop) (table : Table)
    (high : Address → Prefix.High) (outside : HashInput → HashOutput) : HashInput → HashOutput :=
  fun bytes => (parse parameter active bytes).elim (outside bytes) fun query =>
    if query.2 = table query.1.inputCoordinate then
      Prefix.combine (table query.1.outputCoordinate) (high query.1)
    else outside bytes

/-- The parser enforces the candidate's complete byte layout and retained-row selection.
The generic compiler therefore has only one possible input coordinate for each raw query. -/
noncomputable def rowModel (parameter : PublicParameter) (active : Address → Prop)
    (high : Address → Prefix.High) : HiddenRows.Model HashInput HashOutput Address Coordinate where
  parse := parse parameter active
  incoming := Address.inputCoordinate
  outgoing := Address.outputCoordinate
  combine := fun address value => Prefix.combine value (high address)

theorem rowModel_answer (parameter : PublicParameter) (active : Address → Prop)
    (table : Table) (high : Address → Prefix.High) (outside : HashInput → HashOutput) :
    HiddenRows.answer (rowModel parameter active high) table outside =
      answer parameter active table high outside := rfl

abbrev SourceSpec := HiddenRows.SourceSpec HashInput HashOutput Coordinate

end FORS.Security.HiddenGraph
end

end

-- FORS/LazyRun/GraphRows.lean
section

@[expose] public section

/-! Exact connection between the graph preparation table and the candidate hidden-row
oracle. Secret coordinates come from the material tables; all other coordinates and the
adversary-visible high halves come from the independently prepared full hash labels. -/

open OracleComp OracleSpec
namespace FORS.Security.HiddenGraph

variable [Params]
open Graph
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

def coordinates
    (otsSecret : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
    (ftsSecret : ForsSecrets)
    (labels : CanonicalGraphLabels) : Table
  | .chain lay tree leaf chainIdx position =>
      if h : position.val = 0 then otsSecret lay tree leaf chainIdx
      else truncateHash (labels (.chain lay tree leaf chainIdx
        ⟨position.val - 1, by have := position.isLt; simp only [chainLength, winternitzBits] at *; omega⟩))
  | .fors index κ leaf position =>
      if position.val = 0 then ftsSecret index κ leaf
      else truncateHash (labels (.fleaf index κ leaf))

def highHalves (labels : CanonicalGraphLabels) (address : Address) : Prefix.High :=
  (splitHashOutput digestBits (labels address.position)).2

variable (parameter : PublicParameter)
  (otsSecret : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
  (ftsSecret : ForsSecrets)
  (labels : CanonicalGraphLabels)

theorem coordinates_outgoing (address : Address) :
    coordinates otsSecret ftsSecret labels address.outputCoordinate =
      truncateHash (labels address.position) := by
  cases address with
  | chain lay tree leaf chainIdx step =>
      fin_cases step <;> rfl
  | fleaf index κ leaf => rfl

/-- Canonical inputs are the actual one-digest serialized inputs prepared for the graph. -/
theorem coordinates_input (address : Address) :
    input parameter (address, coordinates otsSecret ftsSecret labels address.inputCoordinate) =
      canonicalGraphInput parameter otsSecret ftsSecret address.position labels := by
  cases address with
  | chain lay tree leaf chainIdx step =>
      fin_cases step <;>
        simp [input, Address.inputCoordinate, Address.position, coordinates, canonicalGraphInput,
          canonicalGraphSlots, Position.domain, Position.children, chainLength, winternitzBits]
  | fleaf index κ leaf =>
      simp [input, Address.inputCoordinate, Address.position, coordinates, canonicalGraphInput,
        canonicalGraphSlots, Position.domain]

attribute [local irreducible] canonicalGraphInput canonicalGraphSlots

/-- Programming other distinct structural addresses preserves an already correct entry. -/
theorem programGraphCache_preserves_label (positions : List Position) (cache : QueryCache HashSpec)
    (position : Position)
    (hcache : cache (canonicalGraphInput parameter otsSecret ftsSecret position labels) =
      some (labels position)) :
    Graph.programGraphCache parameter otsSecret ftsSecret positions labels cache
      (canonicalGraphInput parameter otsSecret ftsSecret position labels) = some (labels position) := by
  induction positions generalizing cache with
  | nil => exact hcache
  | cons first rest ih =>
      apply ih
      change (cache.cacheQuery (canonicalGraphInput parameter otsSecret ftsSecret first labels)
        (labels first)) (canonicalGraphInput parameter otsSecret ftsSecret position labels) = _
      by_cases heq : position = first
      · subst first
        exact QueryCache.cacheQuery_self _ _ _
      · rw [QueryCache.cacheQuery_of_ne]
        · exact hcache
        · exact canonicalGraphInput_separated parameter otsSecret ftsSecret position first heq labels labels

/-- Membership in the prepared graph is enough to identify the programmed full answer. -/
theorem programGraphCache_label (positions : List Position) (cache : QueryCache HashSpec)
    (position : Position) (hposition : position ∈ positions) :
    Graph.programGraphCache parameter otsSecret ftsSecret positions labels cache
      (canonicalGraphInput parameter otsSecret ftsSecret position labels) = some (labels position) := by
  induction positions generalizing cache with
  | nil => simp at hposition
  | cons first rest ih =>
      rcases List.mem_cons.mp hposition with heq | hrest
      · subst first
        exact programGraphCache_preserves_label parameter otsSecret ftsSecret labels rest
          (cache.cacheQuery (canonicalGraphInput parameter otsSecret ftsSecret position labels)
            (labels position)) position (QueryCache.cacheQuery_self _ _ _)
      · exact ih _ hrest

theorem programGraphCache_preserves_other (positions : List Position) (cache : QueryCache HashSpec)
    (bytes : HashInput)
    (hmiss : ∀ position ∈ positions,
      bytes ≠ canonicalGraphInput parameter otsSecret ftsSecret position labels) :
    Graph.programGraphCache parameter otsSecret ftsSecret positions labels cache bytes = cache bytes := by
  induction positions generalizing cache with
  | nil => rfl
  | cons first rest ih =>
      change Graph.programGraphCache parameter otsSecret ftsSecret rest labels
        (cache.cacheQuery (canonicalGraphInput parameter otsSecret ftsSecret first labels)
          (labels first)) bytes = _
      rw [ih _ (fun position hp => hmiss position (List.mem_cons_of_mem _ hp))]
      exact QueryCache.cacheQuery_of_ne _ _ (hmiss first List.mem_cons_self)

/-- A noncanonical payload at a parsed chain or FORS leaf address cannot alias any other
prepared structural input, including the multi-digest tree and leaf-compression inputs. -/
theorem row_miss_all_inputs (address : Address) (value : Digest)
    (hmiss : value ≠ coordinates otsSecret ftsSecret labels address.inputCoordinate)
    (position : Position) :
    input parameter (address, value) ≠ canonicalGraphInput parameter otsSecret ftsSecret position labels := by
  intro heq
  have hposition : address.position = position := by
    have heq' := heq
    unfold input canonicalGraphInput at heq'
    have hfields := (tweakableInput_injective heq').1
    exact Position.domain_injective
      (hashFields_injective address.position.domain_inRange position.domain_inRange hfields)
  subst position
  rw [← coordinates_input parameter otsSecret ftsSecret labels address] at heq
  exact hmiss (congrArg Prod.snd (input_injective parameter heq))

theorem programGraphCache_row_miss (positions : List Position) (cache : QueryCache HashSpec)
    (address : Address) (value : Digest)
    (hmiss : value ≠ coordinates otsSecret ftsSecret labels address.inputCoordinate) :
    Graph.programGraphCache parameter otsSecret ftsSecret positions labels cache
      (input parameter (address, value)) = cache (input parameter (address, value)) :=
  programGraphCache_preserves_other parameter otsSecret ftsSecret labels positions cache _
    (fun position _ => row_miss_all_inputs parameter otsSecret ftsSecret labels address value hmiss position)

/-- Full lookup equation for every payload at a prepared one-digest row. The fallback is
the original cache; no freshness or independence of that original cache is presumed. -/
theorem programGraphCache_row_lookup (positions : List Position) (cache : QueryCache HashSpec)
    (address : Address) (hposition : address.position ∈ positions) (value : Digest) :
    Graph.programGraphCache parameter otsSecret ftsSecret positions labels cache
      (input parameter (address, value)) =
        if value = coordinates otsSecret ftsSecret labels address.inputCoordinate then
          some (labels address.position) else cache (input parameter (address, value)) := by
  by_cases heq : value = coordinates otsSecret ftsSecret labels address.inputCoordinate
  · rw [ite_eq_left heq, heq, coordinates_input]
    exact programGraphCache_label parameter otsSecret ftsSecret labels positions cache _ hposition
  · rw [ite_eq_right heq]
    exact programGraphCache_row_miss parameter otsSecret ftsSecret labels positions cache address value heq

end FORS.Security.HiddenGraph
end

end

-- FORS/LazyRun/GraphSampling.lean
section

@[expose] public section

/-! Exact independent-coordinate decomposition of the material secret table and the graph's
full-output labels. Every hidden digest is extracted from a distinct actual sampled answer;
the other 128 bits and all unselected answers remain explicit independent residual data. -/

open OracleComp OracleSpec
namespace FORS.Security.HiddenGraph

variable [Params]
open Graph SeedModel UniformTableSplit
attribute [local instance] Classical.propDecidable

abbrev SampleCell := SecretPosition ⊕ Position
abbrev JoinedOutputs := SampleCell → HashOutput

noncomputable opaque sampleCellFintype : Fintype SampleCell := inferInstance
noncomputable local instance : Fintype SampleCell := sampleCellFintype
noncomputable local instance : DecidableEq SampleCell := Classical.decEq _

/-- The sampled full answer containing each hidden 128-bit coordinate. -/
def coordinateCell : Coordinate → SampleCell
  | .chain lay tree leaf chainIdx position =>
      if h : position.val = 0 then .inl (.inl (lay, tree, leaf, chainIdx))
      else .inr (.chain lay tree leaf chainIdx
        ⟨position.val - 1, by have := position.isLt; simp only [chainLength, winternitzBits] at *; omega⟩)
  | .fors index κ leaf position =>
      if position.val = 0 then .inl (.inr (.inl (index, κ, leaf))) else .inr (.fleaf index κ leaf)

def coordinateAtCell : SampleCell → Option Coordinate
  | .inl (.inl (lay, tree, leaf, chainIdx)) => some (.chain lay tree leaf chainIdx ⟨0, by decide⟩)
  | .inl (.inr (.inl (index, κ, leaf))) => some (.fors index κ leaf 0)
  | .inl (.inr (.inr _)) => none
  | .inr (.chain lay tree leaf chainIdx step) =>
      some (.chain lay tree leaf chainIdx ⟨step.val + 1, by have := step.isLt; omega⟩)
  | .inr (.fleaf index κ leaf) => some (.fors index κ leaf 1)
  | .inr _ => none

theorem coordinateAtCell_cell (coordinate : Coordinate) :
    coordinateAtCell (coordinateCell coordinate) = some coordinate := by
  cases coordinate with
  | chain lay tree leaf chainIdx position => fin_cases position <;> rfl
  | fors index κ leaf position => fin_cases position <;> rfl

theorem coordinateCell_injective : Function.Injective coordinateCell := by
  intro left right heq
  exact Option.some.inj (by simpa only [coordinateAtCell_cell] using congrArg coordinateAtCell heq)

theorem coordinateCell_outgoing (address : Address) :
    coordinateCell address.outputCoordinate = .inr address.position := by
  cases address with
  | chain lay tree leaf chainIdx step => fin_cases step <;> rfl
  | fleaf index κ leaf => rfl

abbrev CoordinateHighs := Coordinate → Prefix.High
abbrev RemainingOutputs := Outside coordinateCell → HashOutput

noncomputable def splitCoordinateRows :
    (Coordinate → HashOutput) ≃ Table × CoordinateHighs where
  toFun outputs := (fun coordinate => truncateHash (outputs coordinate),
    fun coordinate => (splitHashOutput digestBits (outputs coordinate)).2)
  invFun pair coordinate := Prefix.combine (pair.1 coordinate) (pair.2 coordinate)
  left_inv outputs := funext fun coordinate => Prefix.combine_split (outputs coordinate)
  right_inv pair := Prod.ext
    (funext fun coordinate => Prefix.truncate_combine (pair.1 coordinate) (pair.2 coordinate))
    (funext fun coordinate => congrArg Prod.snd (Prefix.split_combine (pair.1 coordinate) (pair.2 coordinate)))

theorem uniform_coordinate_rows :
    Cslib.Probability.PMF.uniformOfFintype (Coordinate → HashOutput) =
      (Cslib.Probability.PMF.uniformOfFintype Table).bind (fun lows =>
        (Cslib.Probability.PMF.uniformOfFintype CoordinateHighs).map
          (fun highs coordinate => Prefix.combine (lows coordinate) (highs coordinate))) := by
  have h := Cslib.Probability.PMF.uniformOfFintype_map_of_bijective splitCoordinateRows.symm splitCoordinateRows.symm.bijective
  rw [uniform_product, PMF.map_bind] at h
  simpa only [PMF.map_comp, Function.comp_def, splitCoordinateRows, Equiv.coe_fn_symm_mk] using h.symm

noncomputable def assemble (lows : Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) : JoinedOutputs :=
  join coordinateCell coordinateCell_injective
    (fun coordinate => Prefix.combine (lows coordinate) (highs coordinate)) remaining

theorem assemble_coordinate (lows : Table) (highs : CoordinateHighs) (remaining : RemainingOutputs)
    (coordinate : Coordinate) :
    assemble lows highs remaining (coordinateCell coordinate) =
      Prefix.combine (lows coordinate) (highs coordinate) :=
  join_embed coordinateCell coordinateCell_injective _ remaining coordinate

theorem assemble_remaining (lows : Table) (highs : CoordinateHighs) (remaining : RemainingOutputs)
    (cell : Outside coordinateCell) :
    assemble lows highs remaining cell.val = remaining cell :=
  join_outside coordinateCell coordinateCell_injective _ remaining cell

/-- All low coordinates, high halves, and other sampled answers are independent. -/
theorem uniform_joined_outputs :
    Cslib.Probability.PMF.uniformOfFintype JoinedOutputs =
      (Cslib.Probability.PMF.uniformOfFintype Table).bind (fun lows =>
        (Cslib.Probability.PMF.uniformOfFintype CoordinateHighs).bind (fun highs =>
          (Cslib.Probability.PMF.uniformOfFintype RemainingOutputs).map (assemble lows highs))) := by
  rw [uniform_join coordinateCell coordinateCell_injective, uniform_coordinate_rows]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rfl

def joinedSecrets (outputs : JoinedOutputs) : SecretOutputs := outputs ∘ Sum.inl
def joinedLabels (outputs : JoinedOutputs) : CanonicalGraphLabels := outputs ∘ Sum.inr
def joinedPair (outputs : JoinedOutputs) : SecretOutputs × CanonicalGraphLabels :=
  (joinedSecrets outputs, joinedLabels outputs)

theorem joinedPair_bijective : Function.Bijective joinedPair :=
  (Equiv.sumArrowEquivProdArrow SecretPosition Position HashOutput).bijective

/-- This is the actual product sampling used by material preparation and graph presampling,
decomposed into the independent coordinate table required by the stopped reveal experiment. -/
theorem uniform_material_graph_outputs :
    (Cslib.Probability.PMF.uniformOfFintype SecretOutputs).bind (fun secrets =>
      (Cslib.Probability.PMF.uniformOfFintype CanonicalGraphLabels).map (fun labels => (secrets, labels))) =
      (Cslib.Probability.PMF.uniformOfFintype Table).bind (fun lows =>
        (Cslib.Probability.PMF.uniformOfFintype CoordinateHighs).bind (fun highs =>
          (Cslib.Probability.PMF.uniformOfFintype RemainingOutputs).map
            (fun remaining => joinedPair (assemble lows highs remaining)))) := by
  rw [← uniform_product]
  rw [← Cslib.Probability.PMF.uniformOfFintype_map_of_bijective joinedPair joinedPair_bijective, uniform_joined_outputs]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]

def otsFromOutputs (outputs : SecretOutputs) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chainIdx : ChainIndex) : Digest :=
  truncateHash (outputs (.inl (lay, tree, leaf, chainIdx)))

def ftsFromOutputs (outputs : SecretOutputs) : ForsSecrets := fun index κ leaf =>
  truncateHash (outputs (.inr (.inl (index, κ, leaf))))

theorem coordinates_joined (outputs : JoinedOutputs) (coordinate : Coordinate) :
    coordinates (otsFromOutputs (joinedSecrets outputs)) (ftsFromOutputs (joinedSecrets outputs))
      (joinedLabels outputs) coordinate = truncateHash (outputs (coordinateCell coordinate)) := by
  cases coordinate with
  | chain lay tree leaf chainIdx position => fin_cases position <;> rfl
  | fors index κ leaf position => fin_cases position <;> rfl

/-- The extracted coordinate function is literally the independent low-bit table. -/
theorem coordinates_assemble (lows : Table) (highs : CoordinateHighs) (remaining : RemainingOutputs) :
    coordinates (otsFromOutputs (joinedSecrets (assemble lows highs remaining)))
      (ftsFromOutputs (joinedSecrets (assemble lows highs remaining)))
      (joinedLabels (assemble lows highs remaining)) = lows := by
  funext coordinate
  rw [coordinates_joined, assemble_coordinate, Prefix.truncate_combine]

theorem highHalves_assemble (lows : Table) (highs : CoordinateHighs) (remaining : RemainingOutputs)
    (address : Address) :
    highHalves (joinedLabels (assemble lows highs remaining)) address = highs address.outputCoordinate := by
  simp only [highHalves, joinedLabels, Function.comp_def]
  rw [← coordinateCell_outgoing address, assemble_coordinate, Prefix.split_combine]

theorem completed_active_label (active : Position → Prop) (initial answers : CanonicalGraphLabels)
    (position : Position) (hactive : active position) :
    completedLabels (graphOrder active) initial answers position = answers position := by
  simp only [completedLabels, (mem_graphOrder active position).mpr hactive, ↓reduceIte]

theorem completed_row_high (active : Position → Prop) (initial answers : CanonicalGraphLabels)
    (address : Address) (hactive : active address.position) :
    highHalves (completedLabels (graphOrder active) initial answers) address = highHalves answers address := by
  unfold highHalves
  rw [completed_active_label _ _ _ _ hactive]

noncomputable local instance : SampleableType SecretOutputs := secretOutputsSampleableType
noncomputable local instance : SampleableType CanonicalGraphLabels := graphLabelsSampleable
noncomputable local instance : SampleableType Table := SampleableType.ofFintype _
noncomputable local instance : SampleableType CoordinateHighs := SampleableType.ofFintype _
noncomputable local instance : SampleableType RemainingOutputs := SampleableType.ofFintype _

noncomputable def sampleSplitPair : ProbComp (SecretOutputs × CanonicalGraphLabels) := do
  let lows ← $ᵗ Table
  let highs ← $ᵗ CoordinateHighs
  (fun remaining => joinedPair (assemble lows highs remaining)) <$> ($ᵗ RemainingOutputs)

private theorem uniformSample_evalDistEq_pmf (T : Type) [Fintype T] [Nonempty T] [SampleableType T] :
    ($ᵗ T : ProbComp T) =ᵈ Cslib.Probability.PMF.uniformOfFintype T := by
  refine evalDistEq_iff_forall_prEvent_eq_output.mpr fun x => ?_
  rw [SampleableType.prEvent_uniformSample_eq_singleton, PMF.probOutput_eq_apply,
    Cslib.Probability.PMF.uniformOfFintype_apply]

/-- The probability-program version uses the very secret and graph sampling instances of
the seeded-material and graph-preparation modules. -/
theorem evalDist_sampleSplitPair :
    (($ᵗ SecretOutputs) >>= fun secrets =>
      (fun labels => (secrets, labels)) <$> ($ᵗ CanonicalGraphLabels)) =ᵈ sampleSplitPair := by
  have hl : (($ᵗ SecretOutputs) >>= fun secrets =>
      (fun labels => (secrets, labels)) <$> ($ᵗ CanonicalGraphLabels)) =ᵈ
      ((Cslib.Probability.PMF.uniformOfFintype SecretOutputs).bind fun secrets =>
        (Cslib.Probability.PMF.uniformOfFintype CanonicalGraphLabels).map fun labels => (secrets, labels)) :=
    (uniformSample_evalDistEq_pmf _).bind fun _ => (uniformSample_evalDistEq_pmf _).map _
  have hr : sampleSplitPair =ᵈ ((Cslib.Probability.PMF.uniformOfFintype Table).bind fun lows =>
      (Cslib.Probability.PMF.uniformOfFintype CoordinateHighs).bind fun highs =>
        (Cslib.Probability.PMF.uniformOfFintype RemainingOutputs).map
          fun remaining => joinedPair (assemble lows highs remaining)) :=
    (uniformSample_evalDistEq_pmf _).bind fun _ => (uniformSample_evalDistEq_pmf _).bind fun _ =>
      (uniformSample_evalDistEq_pmf _).map _
  rw [uniform_material_graph_outputs] at hl
  exact hl.trans hr.symm

/-- The public-parameter and `SK.prf` answers remain independently sampled outside the
coordinate split. This is an exact law of the actual prepared material and independently
sampled graph labels. -/
theorem evalDist_sampleMaterial_graph :
    (sampleMaterial >>= fun material =>
      (fun labels => (material, labels)) <$> ($ᵗ CanonicalGraphLabels)) =ᵈ
      (($ᵗ HashOutput) >>= fun parameterOutput => ($ᵗ HashOutput) >>= fun prf =>
        (fun pair => (((parameterOutput, prf), pair.1), pair.2)) <$> sampleSplitPair) := by
  simp only [sampleMaterial, bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun parameterOutput => ?_
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun prf => ?_
  have h := EvalDistEq.map evalDist_sampleSplitPair
    (fun pair : SecretOutputs × CanonicalGraphLabels => (((parameterOutput, prf), pair.1), pair.2))
  simpa only [map_bind, Functor.map_map, Function.comp_def] using h

/-- Arbitrary adaptive continuations, including query logging and original-cost counters,
can follow the exact material/coordinate decomposition. -/
theorem evalDist_material_graph_continuation {α : Type}
    (next : Material → CanonicalGraphLabels → ProbComp α) :
    (sampleMaterial >>= fun material => ($ᵗ CanonicalGraphLabels) >>= next material) =ᵈ
      (($ᵗ HashOutput) >>= fun parameterOutput => ($ᵗ HashOutput) >>= fun prf =>
        sampleSplitPair >>= fun pair => next ((parameterOutput, prf), pair.1) pair.2) := by
  have h := evalDist_sampleMaterial_graph.bind_left (fun pair => next pair.1 pair.2)
  simpa only [bind_assoc, bind_map_left] using h

end FORS.Security.HiddenGraph
end

end

-- FORS/LazyRun/Outside.lean
section

@[expose] public section

section

/-! `StopOr bad` holds of a stopped run, or of a finished run whose result is bad. -/

open OracleComp OracleSpec ENNReal
namespace FORS.Security.HiddenReveal

variable [Params]
attribute [local instance] Classical.propDecidable
variable {ι : Type} [Fintype ι]

def StopOr {α : Type} (bad : α → Prop) : Option α → Prop
  | none => True
  | some value => bad value

end FORS.Security.HiddenReveal

end

section

/-! The stopped hidden-row execution with an actual lazy outside random oracle. Raw inputs may
be infinite (in the candidate, arbitrary byte lists). Outside responses are sampled on demand
and cached; no probability distribution over full infinite answer functions is assumed. -/

open OracleComp OracleSpec ENNReal
namespace FORS.Security.HiddenOutside

variable [Params]
attribute [local instance] Classical.propDecidable

abbrev Cache (D R : Type) := QueryCache (D →ₒ R)

section Compiler
variable {D R A ι : Type} [Fintype ι] [SampleableType R]
noncomputable local instance : DecidableEq ι := Classical.decEq _

noncomputable def outsideRead (input : D) (cache : Cache D R) : ProbComp (R × Cache D R) :=
  (randomOracle (spec := D →ₒ R) input).run cache

noncomputable def stoppedStep {α : Type} (model : HiddenRows.Model D R A ι) (table : ι → Digest)
    (input : (HiddenRows.SourceSpec D R ι).Domain)
    (next : (HiddenRows.SourceSpec D R ι).Range input → HiddenReveal.Knowledge ι →
      Cache D R → ProbComp (Option (α × Cache D R)))
    (known : HiddenReveal.Knowledge ι) (cache : Cache D R) : ProbComp (Option (α × Cache D R)) :=
  match input with
  | .inl draw => do
      let value ← liftM (unifSpec.query draw)
      next value known cache
  | .inr (.inr coordinate) =>
      next (table coordinate) (known.cacheQuery coordinate (table coordinate)) cache
  | .inr (.inl bytes) =>
      let ordinary := do
        let result ← outsideRead bytes cache
        next result.1 known result.2
      match model.parse bytes with
      | none => ordinary
      | some query =>
          if known (model.incoming query.1) = none ∧ query.2 = table (model.incoming query.1) then pure none
          else if query.2 = table (model.incoming query.1) then
            next (model.combine query.1 (table (model.outgoing query.1)))
              (known.cacheQuery (model.outgoing query.1) (table (model.outgoing query.1))) cache
          else ordinary

/-- Actual programmed row evaluation uses the real canonical successor. All noncanonical
inputs use the actual lazy outside cache, and a hidden input match stops before exposure.
Irreducible: it is read through its equations, and an elaborator that puts a hypothesis on its
support in weak head normal form would otherwise run the computation. -/
@[irreducible] noncomputable def stopped {α : Type} (model : HiddenRows.Model D R A ι) (table : ι → Digest)
    (computation : OracleComp (HiddenRows.SourceSpec D R ι) α) :
    HiddenReveal.Knowledge ι → Cache D R → ProbComp (Option (α × Cache D R)) :=
  OracleComp.construct (fun value _ cache => pure (some (value, cache)))
    (fun input _ next => stoppedStep model table input next) computation

theorem stopped_pure {α : Type} (model : HiddenRows.Model D R A ι) (table : ι → Digest) (value : α)
    (known : HiddenReveal.Knowledge ι) (cache : Cache D R) :
    stopped model table (pure value) known cache = pure (some (value, cache)) := by
  unfold stopped; rfl

noncomputable def stoppedExperiment {α : Type} (model : HiddenRows.Model D R A ι)
    (computation : OracleComp (HiddenRows.SourceSpec D R ι) α)
    (known : HiddenReveal.Knowledge ι) (cache : Cache D R) : ProbComp (Option (α × Cache D R)) :=
  HiddenReveal.completion known >>= fun table => stopped model table computation known cache

end Compiler
end FORS.Security.HiddenOutside

end
end

end

-- FORS/GraphView/Signer.lean
section

@[expose] public section

/-! Signature assembly from public structural labels and explicit coordinate disclosures.
This file establishes the exact output view; preservation of the original internal hash cost
is a separate obligation when composing the complete monitored game.

The FORS opening reveals, for every tree, the secret of the selected leaf and the leaf itself
(everything the signature lets anyone compute); the paths are public structural labels. -/

open OracleComp OracleSpec

namespace FORS.Security.GraphView

variable [Params]
open Concrete Completeness Graph GraphCorrectness HiddenGraph Prefix PrunedGraph

attribute [local irreducible] firstEncoding encodingAttemptLimit Seeded.forsKey Seeded.forsOpen
  Seeded.treePath Seeded.signLayer chainWalk sequenceFin encode

/-- The values the graph view fixes: the public key, the roots and paths of the layers' trees, the
FORS keys and paths, and the step halves of the randomizer walks (`steps m` gives the step
`walkStep (steps m)` of message `m`). The steps are secret in the scheme; the proof bounds the game
for every table of steps. -/
structure PublicData where
  root : Digest
  forsKey : Index → Digest
  treeRoot : Layer → TreeIndex → Digest
  treePath : (lay : Layer) → TreeIndex → LeafIndex → Fin (layerHeight lay) → Digest
  forsPath : Index → FTree → FLeaf → Fin forsHeight → Digest
  steps : Message → Randomness

/-- The message of the key at leaf `leaf` of tree `tree` of layer `lay`, read from the public data:
the root of the tree below, or the FORS public key at the bottom layer. -/
def PublicData.keyMessage (data : PublicData) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    HashInput :=
  if hbelow : lay.val + 1 < numLayers then
    rootPayload (data.treeRoot ⟨lay.val + 1, hbelow⟩ (childTree lay tree leaf))
  else rootPayload (data.forsKey (childTree lay tree leaf))

def publicData (labels : CanonicalGraphLabels) (steps : Message → Randomness) : PublicData where
  steps := steps
  root := truncateHash (labels (treePosition topLayer rootTree (layerHeight topLayer)
    (layerHeight_le _) ⟨0, Nat.two_pow_pos _⟩))
  forsKey := fun index => keyLabels labels index
  treeRoot := fun lay tree => truncateHash (labels (treePosition lay tree (layerHeight lay)
    (layerHeight_le lay) ⟨0, Nat.two_pow_pos _⟩))
  treePath := fun lay tree leaf level => truncateHash (labels
    (treePosition lay tree level.val (Nat.le_of_lt (level.isLt.trans_le (layerHeight_le lay)))
      ⟨Nat.xor (leaf.val / 2 ^ level.val) 1,
        Nat.xor_lt_two_pow ((Nat.div_le_self _ _).trans_lt leaf.isLt) one_lt_leaf_capacity⟩))
  forsPath := fun index κ leaf level => truncateHash (labels
    (forsPosition index κ level.val (Nat.le_of_lt level.isLt)
      ⟨Nat.xor (leaf.val / 2 ^ level.val) 1,
        Nat.xor_lt_two_pow ((Nat.div_le_self _ _).trans_lt leaf.isLt)
          (Nat.one_lt_two_pow (by have := Params.forsHeight_ge; omega))⟩))

structure DataCorrect (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) : Prop where
  root : data.root = evalWithAnswerFn f
    (Seeded.treeRoot parameter topLayer rootTree seed : OracleComp HashSpec Digest)
  forsKey : ∀ index, data.forsKey index = evalWithAnswerFn f
    (Seeded.forsKey parameter index seed : OracleComp HashSpec Digest)
  treeRoot : ∀ lay tree, TreeActive parameter lay tree → data.treeRoot lay tree = evalWithAnswerFn f
    (Seeded.treeRoot parameter lay tree seed : OracleComp HashSpec Digest)
  treePath : ∀ lay tree leaf, KeyActive parameter lay tree leaf → data.treePath lay tree leaf =
    evalWithAnswerFn f (Seeded.treePath parameter lay tree seed leaf :
      OracleComp HashSpec (Fin (layerHeight lay) → Digest))
  forsPath : ∀ index κ leaf, data.forsPath index κ leaf = Fors.canonicalPath f parameter index κ seed leaf

theorem publicData_correct (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (labels : CanonicalGraphLabels)
    (hconsistent : Consistent f parameter seed labels)
    (hboundary : BoundaryCorrect f parameter seed labels) (steps : Message → Randomness) :
    DataCorrect f parameter seed (publicData labels steps) := by
  constructor
  · exact tree_root_value f parameter seed labels hconsistent hboundary topLayer rootTree
      (treeActive_rootTree parameter)
  · exact fors_key_value f parameter seed labels hconsistent
  · intro lay tree htree
    exact tree_root_value f parameter seed labels hconsistent hboundary lay tree htree
  · intro lay tree leaf hactive
    funext level
    simpa only [publicData, canonicalTreePath, dite_eq_left level.isLt] using
      tree_path_sibling f parameter seed labels hconsistent hboundary lay tree
        leaf hactive level.val level.isLt
  · intro index κ leaf
    funext level
    have h := fors_path_sibling f parameter seed labels hconsistent index κ leaf level.val level.isLt
    simpa only [publicData, Fors.extendPath, dite_eq_left level.isLt] using h

/-- The public message of a retained key is the message the signer computes. -/
theorem DataCorrect.keyMessage {f : QueryImpl HashSpec Id} {parameter : PublicParameter}
    {seed : MasterSeed} {data : PublicData} (hdata : DataCorrect f parameter seed data)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (hactive : KeyActive parameter lay tree leaf) :
    data.keyMessage lay tree leaf = evalWithAnswerFn f
      (Seeded.keyMessage parameter seed lay tree leaf : OracleComp HashSpec HashInput) := by
  unfold PublicData.keyMessage Seeded.keyMessage
  by_cases hbelow : lay.val + 1 < numLayers
  · rw [dite_eq_left hbelow, dite_eq_left hbelow,
      hdata.treeRoot _ _ (treeActive_child parameter lay tree leaf hactive hbelow)]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  · rw [dite_eq_right hbelow, dite_eq_right hbelow, hdata.forsKey]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

def CoordinatesCorrect (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (table : HiddenGraph.Table) : Prop :=
  (∀ lay tree leaf, KeyActive parameter lay tree leaf → ∀ chain position,
    table (.chain lay tree leaf chain position) =
      Chain.honestChain f parameter lay tree leaf chain
        (Completeness.otsSecret f parameter lay tree leaf seed chain) position.val) ∧
  (∀ index κ leaf, table (.fors index κ leaf 0) = Completeness.forsSecretValue f parameter index κ seed leaf ∧
    table (.fors index κ leaf 1) = Completeness.forsLeafValue f parameter index κ seed leaf)

theorem coordinates_correct (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (labels : CanonicalGraphLabels)
    (hconsistent : Consistent f parameter seed labels) :
    CoordinatesCorrect f parameter seed
      (coordinates (otsSecrets f parameter seed) (ftsSecrets f parameter seed) labels) := by
  constructor
  · intro lay tree leaf hactive chain position
    by_cases hz : position.val = 0
    · simp only [coordinates, hz, ↓reduceDIte, Chain.honestChain, chainWalk]
      rfl
    · rw [coordinates, dite_eq_right hz]
      have hstep : position.val - 1 < chainLength - 1 := by have := position.isLt; omega
      have h := chain_value f parameter seed labels hconsistent lay tree leaf hactive
        chain ⟨position.val - 1, hstep⟩
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ position.val), otsSecrets] using h
  · intro index κ leaf
    exact ⟨rfl, fleaf_value f parameter seed labels hconsistent index κ leaf⟩

abbrev HashViewSpec := HashSpec + (Coordinate →ₒ Digest)

def fixedView (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table) : QueryImpl HashViewSpec Id :=
  f + (show QueryImpl (Coordinate →ₒ Digest) Id from table)

/-- The counter search of the key of layer `lay` on the path of `index`, on its public message. -/
def layerSearch (parameter : PublicParameter) (data : PublicData) (index : Index) (lay : Layer) :
    OracleComp HashSpec (Option (Counter × Encoding)) :=
  ReferenceChoice.search parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
    (data.keyMessage lay (treeIndexAt index lay) (leafIndexAt index lay)) encodingAttemptLimit 0

/-- The layer signatures from the found counters and words, the revealed chain values and the
public paths. -/
def layerSignatures (data : PublicData) (index : Index) (found : Layer → Counter × Encoding)
    (values : Layer → ChainIndex → Digest) : (lay : Layer) → LayerSignature lay := fun lay =>
  ⟨(found lay).1, values lay, data.treePath lay (treeIndexAt index lay) (leafIndexAt index lay)⟩

/-- The FORS opening read from a coordinate table. -/
def assembledFors (data : PublicData) (table : HiddenGraph.Table) (index : Index)
    (leaves : FTree → FLeaf) : FTree → TreeOpening :=
  fun κ => ⟨table (.fors index κ (leaves κ) 0), data.forsPath index κ (leaves κ)⟩

/-- The first successful encodings of every layer's key, on the public messages. -/
noncomputable def assembledEncodings (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (data : PublicData) (index : Index) : Option (Layer → Counter × Encoding) :=
  allSome fun lay => firstEncoding f parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
    (data.keyMessage lay (treeIndexAt index lay) (leafIndexAt index lay)) encodingAttemptLimit 0

/-- The chain values of every layer read from a coordinate table at the found words. -/
def assembledValues (table : HiddenGraph.Table) (index : Index) (found : Layer → Counter × Encoding) :
    Layer → ChainIndex → Digest := fun lay chain =>
  table (.chain lay (treeIndexAt index lay) (leafIndexAt index lay) chain ((found lay).2 chain))

noncomputable def assembled (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (data : PublicData) (table : HiddenGraph.Table) (message : Message) (randomness : Randomness) :
    Option Signature :=
  let digest := evalWithAnswerFn f (messageDigest parameter data.root message randomness :
    OracleComp HashSpec MessageDigest)
  let index := digestIndex digest
  (assembledEncodings f parameter data index).map fun found =>
    ⟨randomness, assembledFors data table index (digestLeaves digest),
      layerSignatures data index found (assembledValues table index found)⟩

theorem eval_forsOpen_assembled (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data)
    (htable : CoordinatesCorrect f parameter seed table) (index : Index) (leaves : FTree → FLeaf) :
    evalWithAnswerFn f (Seeded.forsOpen parameter index leaves seed :
      OracleComp HashSpec (FTree → TreeOpening)) = assembledFors data table index leaves := by
  funext κ
  simp only [Seeded.forsOpen, eval_sequenceFin, eval_treeOpen, assembledFors, (htable.2 _ _ _).1,
    hdata.forsPath]
  rfl

theorem eval_signLayer_assembled (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data)
    (htable : CoordinatesCorrect f parameter seed table) (prf : HashOutput) (root : Digest) (index : Index)
    (hland : Landed parameter index) (lay : Layer) :
    evalWithAnswerFn f (Seeded.signLayer ⟨seed, prf, parameter, root⟩ index lay :
      OracleComp HashSpec (Option (LayerSignature lay))) =
    (firstEncoding f parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
      (data.keyMessage lay (treeIndexAt index lay) (leafIndexAt index lay)) encodingAttemptLimit 0).map
      fun pair => (⟨pair.1, fun chain => table (.chain lay (treeIndexAt index lay) (leafIndexAt index lay)
        chain (pair.2 chain)), data.treePath lay (treeIndexAt index lay) (leafIndexAt index lay)⟩ :
          LayerSignature lay) := by
  have hactive : KeyActive parameter lay (treeIndexAt index lay) (leafIndexAt index lay) :=
    ⟨index, hland, rfl, rfl⟩
  have hchains (word : Encoding) :
      (fun chain => table (.chain lay (treeIndexAt index lay) (leafIndexAt index lay) chain (word chain))) =
      (fun chain => evalWithAnswerFn f (chainWalk parameter lay (treeIndexAt index lay)
        (leafIndexAt index lay) chain 0 (word chain).val
          (Completeness.otsSecret f parameter lay (treeIndexAt index lay) (leafIndexAt index lay) seed chain) :
            OracleComp HashSpec Digest)) := by
    funext chain
    exact htable.1 _ _ _ hactive chain (word chain)
  simp only [Seeded.signLayer, Seeded.signLayerWith, Seeded.layerMessage, evalWithAnswerFn_bind,
    Seeded.otsSign, otsSignFrom_eq_firstEncoding, ← hdata.keyMessage lay _ _ hactive, hdata.treePath _ _ _ hactive, hchains]
  cases firstEncoding f parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
      (data.keyMessage lay (treeIndexAt index lay) (leafIndexAt index lay)) encodingAttemptLimit 0 <;>
    simp only [Option.map_none, Option.map_some, evalWithAnswerFn_pure, evalWithAnswerFn_bind,
      derivedSecrets, Completeness.otsSecret]

theorem eval_finishSign_assembled (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data)
    (htable : CoordinatesCorrect f parameter seed table) (prf : HashOutput)
    (message : Message) (randomness : Randomness)
    (hland : Landed parameter (digestIndex (evalWithAnswerFn f
      (messageDigest parameter data.root message randomness : OracleComp HashSpec MessageDigest)))) :
    evalWithAnswerFn f (Seeded.finishSign ⟨seed, prf, parameter, data.root⟩ message randomness) =
      assembled f parameter data table message randomness := by
  rw [Seeded.finishSign]
  simp only [evalWithAnswerFn_bind, Completeness.eval_forsPublicKey_forsRecover]
  rw [Completeness.eval_signLayers f ⟨seed, prf, parameter, data.root⟩ _ hland]
  simp only [assembled,
    eval_signLayer_assembled f parameter seed data table hdata htable prf _ _ hland,
    Completeness.allSome_map, eval_forsOpen_assembled f parameter seed data table hdata htable,
    assembledEncodings]
  cases allSome fun lay : Layer => firstEncoding f parameter lay
      (treeIndexAt (digestIndex (evalWithAnswerFn f (messageDigest parameter data.root message randomness :
        OracleComp HashSpec MessageDigest))) lay)
      (leafIndexAt (digestIndex (evalWithAnswerFn f (messageDigest parameter data.root message randomness :
        OracleComp HashSpec MessageDigest))) lay)
      (data.keyMessage lay _ _) encodingAttemptLimit 0 <;>
    simp only [Option.map_none, Option.map_some, evalWithAnswerFn_pure]
  rfl

end FORS.Security.GraphView
end

end

-- FORS/GraphView/Cost.lean
section

@[expose] public section

/-! The source oracle of the graph-reveal signer on a fixed answer function and coordinate table
(private draws are uniform, hash and reveal queries are answered by the fixed view), and the honest
hash costs of the signer's parts, which the counted game charges. -/

open OracleComp OracleSpec

namespace FORS.Security.GraphView

variable [Params]

noncomputable def fixedSource (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table) :
    QueryImpl HiddenGraph.SourceSpec PMF :=
  (fun input => Cslib.Probability.PMF.uniformOfFintype (unifSpec.Range input) : QueryImpl unifSpec PMF) +
    (fixedView f table).liftTarget PMF

/-- The cost of opening one tree: the opened secret, then the sibling node at every level. -/
def treeOpenCost : Nat :=
  1 + ∑ level : Fin forsHeight, (3 * 2 ^ level.val - 1)

/-- The cost of the authentication path of a layer: kept nodes below `keptHeight`, one derivation
per surrogate above. -/
def treePathCost (lay : Layer) : Nat :=
  ∑ level : Fin (layerHeight lay), if level.val < keptHeight lay then 258 * 2 ^ level.val - 1 else 1

/-- The cost of recovering the FORS public key from an opening: each tree's leaf and its `a` path
nodes, then `T_k`. -/
def forsRecoverCost : Nat := forsTrees * (1 + forsHeight) + 1

/-- The cost of recovering a layer's root below the top layer, which the layer above signs: the
one-time leaf and the fold up the layer's tree. The top layer's root is never recomputed. -/
def recoverCost (lay : Layer) : Nat := if lay.val = 0 then 0 else 66 + layerHeight lay

end FORS.Security.GraphView
end

end
