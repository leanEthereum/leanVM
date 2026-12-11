module

public import LeanSphincs.Proof.GraphView.Secrets
public import LeanSphincs.Proof.Classification.Signature

@[expose] public section

section

/-! A valid WOTS reference word exists even when the canonical encoding search fails: the failure
branch uses a fixed valid dummy word and has no exempt encoding input. -/

open OracleComp OracleSpec

namespace leanSphincs.Security.ReferenceChoice

variable [Params] [ShakeTable]
open Concrete Completeness Prefix

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local irreducible] firstEncoding encodingAttemptLimit Seeded.forsKey

omit [ShakeTable] in
theorem exists_valid : ∃ word : Encoding, TargetSum.Valid word := by
  have hpos : 0 < codeCount targetSum := lt_of_lt_of_le (Nat.two_pow_pos _) two_pow_le_codeCount
  obtain ⟨word, hword⟩ := Finset.card_pos.mp hpos
  exact ⟨word, (Finset.mem_filter.mp hword).2⟩

noncomputable def dummyWord : Encoding := exists_valid.choose

omit [ShakeTable] in
theorem dummyWord_valid : TargetSum.Valid dummyWord := exists_valid.choose_spec

variable (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
  (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (referenceMessage : HashInput)

omit [ShakeTable] in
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

omit [ShakeTable] in
theorem word_of_some (counter : Counter) (chosen : Encoding)
    (h : selection f parameter lay tree leaf referenceMessage = some (counter, chosen)) :
    word f parameter lay tree leaf referenceMessage = chosen := by
  simp only [word, h, Option.map_some, Option.getD_some]

omit [ShakeTable] in
theorem word_of_none (h : selection f parameter lay tree leaf referenceMessage = none) :
    word f parameter lay tree leaf referenceMessage = dummyWord := by
  simp only [word, h, Option.map_none, Option.getD_none]

omit [ShakeTable] in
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

omit [ShakeTable] in
theorem same_word_target (message : HashInput) (counter : Counter)
    (h : evalWithAnswerFn f (encode parameter lay tree leaf message counter :
      OracleComp HashSpec (Option Encoding)) = some (word f parameter lay tree leaf referenceMessage)) :
    truncateHash (f (Wots.encodingInput parameter lay tree leaf message counter)) =
      target f parameter lay tree leaf referenceMessage :=
  truncateHash_of_decode (Wots.decode_of_encode f parameter lay tree leaf message counter _ h)

/-- One target per encoding tweak, the canonical successful input its only exemption. -/
def EncodingMatch (trace : List HashInput) : Prop :=
  ∃ (message : HashInput) (counter : _), message.length = hashBytes ∧
    exemptInput f parameter lay tree leaf referenceMessage ≠
      some (Wots.encodingInput parameter lay tree leaf message counter) ∧
    Wots.encodingInput parameter lay tree leaf message counter ∈ trace ∧
    truncateHash (f (Wots.encodingInput parameter lay tree leaf message counter)) =
      target f parameter lay tree leaf referenceMessage ∧
    TargetSum.decodeOutput (f (Wots.encodingInput parameter lay tree leaf message counter)) =
      some (word f parameter lay tree leaf referenceMessage)

/-- The classification of a one-time leaf: an exhausted canonical search gives an encoding match. -/
theorem otsLeaf_classification (secret : ChainIndex → Digest) (message : HashInput)
    (hmsg : message.length = hashBytes) (counter : Counter) (values : ChainIndex → Digest) (candidate : Encoding) (trace : List HashInput)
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
      (word f parameter lay tree leaf referenceMessage) secret message hmsg counter values candidate trace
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
    · exact Or.inr (Or.inl ⟨message, counter, hmsg, he,
        hrun.bind_left _ (Wots.encode_query_mem f parameter lay tree leaf message counter), ht,
        Wots.decode_of_encode f parameter lay tree leaf message counter _ (hword ▸ hencode)⟩)
  · exact Or.inr (Or.inr (Or.inl hmatch))
  · exact Or.inr (Or.inr (Or.inr hchain))

end leanSphincs.Security.ReferenceChoice

end

section

/-! The reference WOTS word and counter chosen by the actual canonical encoding search at each key
of an index's path, defined also for unsigned keys and exhausted searches. -/

open OracleComp OracleSpec

namespace leanSphincs.Security.SignatureWitness

variable [Params] [ShakeTable]
open Concrete

attribute [local irreducible] messageDigest forsRecover otsLeaf treeFold
  Seeded.forsKey Seeded.treeRoot Seeded.treePath chainWalk encode

noncomputable def chosenWord (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (leaf : Index) (lay : Layer) : Encoding :=
  ReferenceChoice.word f parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
    (canonicalMessage f parameter seed leaf lay)

noncomputable def chosenCounter (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (leaf : Index) (lay : Layer) : Option Counter :=
  (ReferenceChoice.selection f parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
    (canonicalMessage f parameter seed leaf lay)).map Prod.fst

end leanSphincs.Security.SignatureWitness

end
