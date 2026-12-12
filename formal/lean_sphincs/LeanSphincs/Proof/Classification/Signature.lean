module

public import LeanSphincs.Proof.Classification.Verifier
public import LeanSphincs.Proof.Classification.Wots
public import LeanSphincs.Proof.Classification.Fors

@[expose] public section

/-! The interface of deterministic extraction from an accepted signature: the canonical message of
every WOTS+C key on its index's path, reference certificates, canonical openings and exceptions. -/

open OracleComp OracleSpec

namespace leanSphincs.Security.SignatureWitness

variable [Params] [ShakeTable]

open Concrete

attribute [local irreducible] messageDigest forsRecover otsLeaf treeFold
  Seeded.forsKey Seeded.treeRoot Seeded.treePath chainWalk encode

def index (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) : Index := digestIndex (verificationDigest f pk message signature)

def trace (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) : List HashInput :=
  queriedInputs f (Concrete.verify pk message signature : OracleComp HashSpec Bool)

def canonicalFors (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (leaf : Index) : ForsKey :=
  evalWithAnswerFn f (Seeded.forsKey parameter leaf seed : OracleComp HashSpec ForsKey)

/-- The canonical message of a WOTS+C key: the honest root of the tree below it, or the FORS key. -/
def keyMessageValue (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (seed : MasterSeed)
    (key : OtsKey) : HashInput :=
  evalWithAnswerFn f (Seeded.keyMessage parameter seed key.1 key.2.1 key.2.2 : OracleComp HashSpec HashInput)

def canonicalMessage (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (leaf : Index) (lay : Layer) : HashInput :=
  keyMessageValue f parameter seed (keyAt leaf lay)

theorem canonicalMessage_eq (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey) (leaf : Index)
    (lay : Layer) :
    canonicalMessage f sk.parameter sk.seed leaf lay = Completeness.layerMessageValue f sk leaf lay := rfl

theorem canonicalMessage_bottom (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (leaf : Index) :
    canonicalMessage f parameter seed leaf (layerUp 0) = rootPayload (canonicalFors f parameter seed leaf) := by
  have h := Completeness.layerMessageValue_bottom f (Completeness.honestKey f seed parameter 0 0) leaf
  exact h

theorem canonicalMessage_succ (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (leaf : Index) (j : Nat) (hj : j + 1 < numLayers) :
    canonicalMessage f parameter seed leaf (layerUp (j + 1)) =
      rootPayload (evalWithAnswerFn f (Seeded.treeRoot parameter (layerUp j)
        (treeIndexAt leaf (layerUp j)) seed : OracleComp HashSpec Digest)) := by
  have hbelow : (layerUp (j + 1)).val + 1 < numLayers := by simp only [layerUp]; omega
  have hlay : (⟨(layerUp (j + 1)).val + 1, hbelow⟩ : Layer) = layerUp j := by
    apply Fin.ext; simp only [layerUp]; omega
  have h := Completeness.layerMessageValue_above f (Completeness.honestKey f seed parameter 0 0) leaf (layerUp (j + 1)) hbelow
  rw [hlay] at h
  exact h

abbrev keyTree (leaf : Index) (lay : Layer) : TreeIndex := treeIndexAt leaf lay
abbrev keyLeaf (leaf : Index) (lay : Layer) : LeafIndex := leafIndexAt leaf lay

/-- The canonical message of the key of layer `lay` on the path of `leaf` encodes to `word` at `counter`. -/
def ReferenceCertificate (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (leaf : Index) (lay : Layer) (counter : Counter) (word : Encoding) : Prop :=
  evalWithAnswerFn f (encode parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
    (canonicalMessage f parameter seed leaf lay) counter : OracleComp HashSpec (Option Encoding)) = some word

omit [ShakeTable] in
theorem verification_fors_run (f : QueryImpl HashSpec Id) (pk : PublicKey)
    (message : Message) (signature : Signature) :
    ContainsRun f (trace f pk message signature)
      (forsRecover pk.parameter (index f pk message signature)
        (digestLeaves (verificationDigest f pk message signature)) signature.fors) := by
  have hrun : ContainsRun f
      (queriedInputs f (Concrete.verify pk message signature : OracleComp HashSpec Bool))
      (Concrete.verify pk message signature : OracleComp HashSpec Bool) := fun _ hi => hi
  rw [verify_eq_layers] at hrun
  simpa only [← verify_eq_layers, trace, index, verificationDigest] using hrun.bind_right.bind_left

theorem canonical_wots_leaf (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    Completeness.node f parameter lay tree seed 0 leaf.val =
      Wots.canonicalLeaf f parameter lay tree leaf
        (Completeness.otsSecret f parameter lay tree leaf seed) := by
  rw [Completeness.node_zero]
  rfl

theorem reference_of_signLayer (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey)
    (hkept : Completeness.KeptCorrect f sk) (leaf : Index) (hland : Landed leaf)
    (lay : Layer) (part : LayerSignature lay)
    (hsign : evalWithAnswerFn f (Seeded.signLayer sk leaf lay :
      OracleComp HashSpec (Option (LayerSignature lay))) = some part) :
    ∃ word, ReferenceCertificate f sk.parameter sk.seed leaf lay part.counter word ∧
      part.chainValues = Wots.frontier f sk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) word
        (Completeness.otsSecret f sk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) sk.seed) ∧
      part.path = evalWithAnswerFn f (Seeded.treePath sk.parameter lay (keyTree leaf lay) sk.seed
        (keyLeaf leaf lay) : OracleComp HashSpec (Fin (layerHeight lay) → Digest)) := by
  obtain ⟨hots, hpath⟩ := Completeness.signLayer_spec f sk hkept leaf hland lay hsign
  obtain ⟨word, hencode, hvalues⟩ := Completeness.otsSignFrom_spec f sk.parameter lay
    (treeIndexAt leaf lay) (leafIndexAt leaf lay) sk.seed
    (Completeness.layerMessageValue f sk leaf lay) encodingAttemptLimit 0 hots
  refine ⟨word, ?_, funext hvalues, hpath⟩
  unfold ReferenceCertificate
  rw [canonicalMessage_eq]
  exact hencode

/-- The canonical layer of a signature: its counter, the reference word's chain values, the honest path. -/
def CanonicalLayer (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed) (leaf : Index)
    (signature : Signature) (lay : Layer) (referenceCounter : Counter) (referenceWord : Encoding) : Prop :=
  (signature.layers lay).counter = referenceCounter ∧
    (signature.layers lay).chainValues = Wots.frontier f pk.parameter lay (keyTree leaf lay)
      (keyLeaf leaf lay) referenceWord
      (Completeness.otsSecret f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) seed) ∧
    (signature.layers lay).path = evalWithAnswerFn f
      (Seeded.treePath pk.parameter lay (keyTree leaf lay) seed (keyLeaf leaf lay) :
        OracleComp HashSpec (Fin (layerHeight lay) → Digest))

/-- The canonical components of a signature at a retained leaf, for any message and randomizer. -/
def CanonicalOpening (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
    (message : Message) (signature : Signature)
    (referenceCounter : Layer → Counter) (referenceWord : Layer → Encoding) : Prop :=
  let leaf := index f pk message signature
  Landed leaf ∧
    (∀ lay, CanonicalLayer f pk seed leaf signature lay (referenceCounter lay) (referenceWord lay)) ∧
    Fors.Opening f pk.parameter leaf seed (digestLeaves (verificationDigest f pk message signature))
      signature.fors

theorem canonicalOpening_unique (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
    (message : Message) (left right : Signature) (counter : Layer → Counter)
    (word : Layer → Encoding)
    (hleft : CanonicalOpening f pk seed message left counter word)
    (hright : CanonicalOpening f pk seed message right counter word)
    (hrandomness : left.randomness = right.randomness) : left = right := by
  have hdigest : verificationDigest f pk message left = verificationDigest f pk message right := by
    simp only [verificationDigest, hrandomness]
  have hindex : index f pk message left = index f pk message right := congrArg digestIndex hdigest
  obtain ⟨_, hlayersL, hforsL⟩ := hleft
  obtain ⟨_, hlayersR, hforsR⟩ := hright
  have hlayers : left.layers = right.layers := by
    funext lay
    obtain ⟨hcounterL, hvaluesL, hpathL⟩ := hlayersL lay
    obtain ⟨hcounterR, hvaluesR, hpathR⟩ := hlayersR lay
    have hcounter : (left.layers lay).counter = (right.layers lay).counter :=
      hcounterL.trans hcounterR.symm
    have hvalues : (left.layers lay).chainValues = (right.layers lay).chainValues := by
      rw [hvaluesL, hvaluesR, hindex]
    have hpath : (left.layers lay).path = (right.layers lay).path := by
      rw [hpathL, hpathR, hindex]
    rcases hl : left.layers lay with ⟨cl, vl, pl⟩
    rcases hr : right.layers lay with ⟨cr, vr, pr⟩
    rw [hl, hr] at hcounter hvalues hpath
    simp only at hcounter hvalues hpath
    subst hcounter hvalues hpath
    rfl
  have hfors : left.fors = right.fors := by
    funext κ
    obtain ⟨hsL, hpL⟩ := hforsL κ
    obtain ⟨hsR, hpR⟩ := hforsR κ
    rw [hindex, hdigest] at hsL hpL
    rcases hl : left.fors κ with ⟨sl, pl⟩
    rcases hr : right.fors κ with ⟨sr, pr⟩
    rw [hl] at hsL hpL
    rw [hr] at hsR hpR
    simp only at hsL hpL hsR hpR
    rw [hsL, hsR, hpL, hpR]
  cases left
  cases right
  cases hrandomness
  cases hfors
  cases hlayers
  rfl

attribute [local irreducible] Seeded.signLayer Seeded.forsOpen sequenceFin

theorem finishSign_randomness (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey)
    (message : Message) (randomness : Randomness) (signature : Signature)
    (hsign : evalWithAnswerFn f (Seeded.finishSign sk message randomness) = some signature) :
    signature.randomness = randomness := by
  rw [Seeded.finishSign, evalWithAnswerFn_bind, evalWithAnswerFn_bind,
    evalWithAnswerFn_bind] at hsign
  split at hsign
  next =>
    simp only [evalWithAnswerFn_pure, Option.some.injEq] at hsign
    subst signature
    rfl
  next => simp at hsign

theorem canonical_of_finishSign (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey)
    (hkept : Completeness.KeptCorrect f sk) (message : Message) (randomness : Randomness) (signature : Signature)
    (hland : Landed (digestIndex (Completeness.digestValue f sk message randomness)))
    (hsign : evalWithAnswerFn f (Seeded.finishSign sk message randomness) = some signature) :
    ∃ word : Layer → Encoding,
      (∀ lay, ReferenceCertificate f sk.parameter sk.seed
        (index f ⟨sk.root, sk.parameter⟩ message signature) lay (signature.layers lay).counter (word lay)) ∧
      CanonicalOpening f ⟨sk.root, sk.parameter⟩ sk.seed message signature
        (fun lay => (signature.layers lay).counter) word := by
  obtain ⟨hland, hfors, hlayers⟩ := Completeness.finishSign_spec f sk message randomness hland hsign
  choose word href hvalues hpath using fun lay => reference_of_signLayer f sk hkept _ hland lay _ (hlayers lay)
  refine ⟨word, href, hland, fun lay => ⟨rfl, hvalues lay, hpath lay⟩, ?_⟩
  intro κ
  have hκ := congrFun hfors κ
  simp only [Seeded.forsOpen, Completeness.eval_sequenceFin, Completeness.eval_treeOpen] at hκ
  refine ⟨?_, ?_⟩
  · rw [hκ]; rfl
  · rw [hκ]; rfl

/-- The FORS exception, with a distinct-input match in the verifier's trace. -/
def ForsException (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
    (message : Message) (signature : Signature) : Prop :=
  Fors.Exception f pk.parameter (index f pk message signature) seed
    (digestLeaves (verificationDigest f pk message signature)) signature.fors ∧
  ∃ input canonicalInput, input ∈ trace f pk message signature ∧ input ≠ canonicalInput ∧
    truncateHash (f input) = truncateHash (f canonicalInput)

end leanSphincs.Security.SignatureWitness
