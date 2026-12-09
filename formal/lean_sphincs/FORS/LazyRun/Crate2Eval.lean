module

public import FORS.LazyRun.PreparedEncodings
public import FORS.Scheme.Crate2

/-!
# The crate with SHAKE256 secrets, on fixed answers

On a fixed run (`answerTwo f g`: Keccak-256 answered by `f`, SHAKE256 by the table `g`, cut to the
call's kind) whose SHAKE256 answers carry a material's key and secrets (`XofAgreement`), the crate
with SHAKE256 secrets (`FORS.Crate2`) gives the public key and the signatures of FORS's key
generation and signer (`Seeded.keygen`, `Seeded.sign`) on any answer function `f'` that programs the
same material at the seed's inputs (`SeedModel.PreparedAgreement`) and agrees with `f` on every
other input (`eval_keygen`, `eval_sign`): the crate's Keccak-256 inputs name no seed (`SeedHit`).
The route is `FORS.Crate` on `f'` (`Crate.eval_keygen`, `Crate.eval_sign`), which the crate with
SHAKE256 secrets matches call for call, its secrets read from `g` instead of `f'`.
-/

@[expose] public section

open OracleComp OracleSpec

namespace FORS.Crate2

variable [Params]

open Concrete Security SeedModel SeedGuess

attribute [local irreducible] digestAttemptLimit encodingAttemptLimit

/-- **The fixed run**: Keccak-256 answered by `f`, SHAKE256 by the table `g` (one long answer per
input), cut to the call's kind. -/
def answerTwo (f : QueryImpl HashSpec Id) (g : HashInput → XofAnswer) : QueryImpl Spec2 Id
  | .inl x => f x
  | .inr (x, k) => xofCut k (g x)

/-- The key of a material: `SK.seed`, the material's `SK.prf` and `PK.seed`. -/
def materialKey (seed : MasterSeed) (material : Material) : Crate.ExpandedKey :=
  ⟨seed, SeedModel.prf material, parameter material⟩

/-- **The SHAKE256 table carries the material** at the seed's inputs: the key derivation reads the
material's `PK.seed` and `SK.prf`, a one-time key's call its chain starts, a FORS tree's call its
leaf secrets (each the truncation of the material's value at the secret). -/
structure XofAgreement (g : HashInput → XofAnswer) (seed : MasterSeed) (material : Material) :
    Prop where
  keys : expandedOf seed (xofTake .keys (g (keyDerivationInput seed))) = materialKey seed material
  ots : ∀ lay tree leaf, digestsOf numChains
      (xofTake .oneTimeKey (g (otsInput (parameter material) lay tree leaf seed))) =
    fun chain => truncateHash (material.2 (.inl (lay, tree, leaf, chain)))
  fors : ∀ index κ, digestsOf (2 ^ forsHeight)
      (xofTake .forsTree (g (forsInput (parameter material) index κ seed))) =
    fun leaf => truncateHash (material.2 (.inr (.inl (index, κ, leaf))))

/-! ### Evaluation in any spec -/

section Generic

variable {ι : Type} {spec : OracleSpec ι} (I : QueryImpl spec Id)

theorem eval_map' {α β : Type} (h : α → β) (mx : OracleComp spec α) :
    evalWithAnswerFn I (h <$> mx) = h (evalWithAnswerFn I mx) := by
  rw [map_eq_bind_pure_comp, evalWithAnswerFn_bind]
  rfl

theorem eval_ite' {α : Type} (c : Prop) [Decidable c] (a b : OracleComp spec α) :
    evalWithAnswerFn I (if c then a else b) =
      if c then evalWithAnswerFn I a else evalWithAnswerFn I b := by
  split <;> rfl

theorem eval_sequenceFin' {α : Type} {n : Nat} (c : Fin n → OracleComp spec α) :
    evalWithAnswerFn I (sequenceFin c) = fun i => evalWithAnswerFn I (c i) := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih =>
      funext i
      simp only [sequenceFin, evalWithAnswerFn_bind, evalWithAnswerFn_pure, ih]
      cases i using Fin.cases <;> rfl

theorem eval_mapM' {α β : Type} (φ : α → OracleComp spec β) (l : List α) :
    evalWithAnswerFn I (l.mapM φ) = l.map fun a => evalWithAnswerFn I (φ a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, evalWithAnswerFn_bind, evalWithAnswerFn_pure, ih,
      List.map_cons]

end Generic

/-! ### The SHAKE256 reads -/

theorem xofTake_xofCut (k : XofKind) (answer : XofAnswer) :
    xofTake k (xofCut k answer) = xofTake k answer := by
  have hk := xofLength_le k
  apply List.ext_getElem
  · simp [xofTake, xofCut, xofPad]
  · intro i h1 h2
    simp only [xofTake, xofCut, xofPad, Vector.toList_ofFn, List.getElem_take, List.getElem_ofFn]
    simp only [xofTake, List.length_take, Vector.length_toList] at h2
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take]

variable (f f' : QueryImpl HashSpec Id) (g : HashInput → XofAnswer)

theorem eval_xofBytes (input : HashInput) (k : XofKind) :
    evalWithAnswerFn (answerTwo f g) (xofBytes input k) = xofTake k (g input) := by
  rw [xofBytes, eval_map']
  exact xofTake_xofCut k (g input)

theorem eval_liftH {α : Type} (computation : OracleComp HashSpec α) :
    evalWithAnswerFn (answerTwo f g) (liftH computation) = evalWithAnswerFn f computation :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply (fun input => simulateQ_spec_query (answerTwo f g) (.inl input))
    computation

/-! ### The Keccak-256 calls name no seed -/

/-- A seed's input has 72 or 65 bytes. -/
theorem seedHit_length {input : HashInput} {seed : MasterSeed} (h : SeedHit input seed) :
    input.length = 72 ∨ input.length = 65 := by
  rcases h with ⟨parameter, domain, rfl⟩ | ⟨domain, rfl⟩
  · exact Or.inl (keygenHashInput_length _ _ _)
  · exact Or.inr (keySeedInput_length _ _)

theorem tweakable_not_seedHit' (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) (hpayload : payload.length ≠ 25) (seed : MasterSeed) :
    ¬SeedHit (tweakableHashInput parameter domain payload) seed := by
  rintro (⟨parameter', derive, heq⟩ | ⟨d, heq⟩)
  · exact keygenInput_ne_hashInput parameter' parameter derive domain seed payload heq
  · exact keySeedInput_ne_tweakableHashInput seed d parameter domain hpayload heq

section Agree

variable {f f'} {seed : MasterSeed} (hoff : ∀ x, ¬SeedHit x seed → f x = f' x)
include hoff

theorem eval_tweakableHash2 (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) (hpayload : payload.length ≠ 25) :
    evalWithAnswerFn f (tweakableHash parameter domain payload : OracleComp HashSpec Digest) =
      evalWithAnswerFn f' (tweakableHash parameter domain payload : OracleComp HashSpec Digest) := by
  simp only [tweakableHash, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Completeness.eval_oracleHash]
  rw [hoff _ (tweakable_not_seedHit' _ _ _ hpayload seed)]

theorem eval_nodeHash (parameter : PublicParameter) (domain : HashDomain) (left right : Digest) :
    evalWithAnswerFn f
        (tweakableHash parameter domain (nodePayload left right) : OracleComp HashSpec Digest) =
      evalWithAnswerFn f'
        (tweakableHash parameter domain (nodePayload left right) : OracleComp HashSpec Digest) :=
  eval_tweakableHash2 hoff _ _ _ (by rw [nodePayload_length]; decide)

theorem eval_chainWalk (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chainIdx : ChainIndex) (start : Nat) :
    ∀ (steps : Nat) (value : Digest),
      evalWithAnswerFn f
          (chainWalk parameter lay tree leaf chainIdx start steps value : OracleComp HashSpec Digest) =
        evalWithAnswerFn f'
          (chainWalk parameter lay tree leaf chainIdx start steps value : OracleComp HashSpec Digest)
  | 0, _ => rfl
  | steps + 1, value => by
      simp only [chainWalk, evalWithAnswerFn_bind,
        eval_chainWalk parameter lay tree leaf chainIdx start steps value]
      split
      · exact eval_tweakableHash2 hoff _ _ _ (by rw [valueBytes_length]; decide)
      · rfl

theorem eval_leafHash (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (endpoints : ChainIndex → Digest) :
    evalWithAnswerFn f
        (leafHash parameter lay tree leaf endpoints : OracleComp HashSpec Digest) =
      evalWithAnswerFn f' (leafHash parameter lay tree leaf endpoints : OracleComp HashSpec Digest) :=
  eval_tweakableHash2 hoff _ _ _ (by rw [leafPayload_length]; decide)

theorem eval_encode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : Digest) (counter : Counter) :
    evalWithAnswerFn f
        (encode parameter lay tree leaf (rootPayload message) counter :
          OracleComp HashSpec (Option Encoding)) =
      evalWithAnswerFn f'
        (encode parameter lay tree leaf (rootPayload message) counter :
          OracleComp HashSpec (Option Encoding)) := by
  simp only [encode, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  rw [eval_tweakableHash2 hoff _ _ _ (by simp [rootPayload_length, bytesBE])]

theorem eval_forsLeafHash (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (secret : Digest) :
    evalWithAnswerFn f
        (forsLeafHash parameter index κ leaf secret : OracleComp HashSpec Digest) =
      evalWithAnswerFn f' (forsLeafHash parameter index κ leaf secret : OracleComp HashSpec Digest) :=
  eval_tweakableHash2 hoff _ _ _ (by rw [valueBytes_length]; decide)

theorem eval_forsPublicKey (parameter : PublicParameter) (index : Index) (roots : ForsKey) :
    evalWithAnswerFn f (forsPublicKey parameter index roots : OracleComp HashSpec Digest) =
      evalWithAnswerFn f' (forsPublicKey parameter index roots : OracleComp HashSpec Digest) :=
  eval_tweakableHash2 hoff _ _ _ (by rw [rootsPayload_length]; omega)

theorem eval_forsNodeHash (parameter : PublicParameter) (index : Index) (κ : FTree)
    (height node : Nat) (left right : Digest) :
    evalWithAnswerFn f (Crate.forsNodeHash parameter index κ height node
        (nodePayload left right) : OracleComp HashSpec Digest) =
      evalWithAnswerFn f' (Crate.forsNodeHash parameter index κ height node
        (nodePayload left right) : OracleComp HashSpec Digest) := by
  unfold Crate.forsNodeHash
  split
  · exact eval_nodeHash hoff _ _ _ _
  · rfl

theorem eval_prfMessage (prf : HashOutput) (parameter : PublicParameter) (message : Message) :
    evalWithAnswerFn f (Crate.prfMessage prf parameter message : OracleComp HashSpec Digest) =
      evalWithAnswerFn f' (Crate.prfMessage prf parameter message : OracleComp HashSpec Digest) := by
  simp only [Crate.prfMessage, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Completeness.eval_oracleHash]
  rw [hoff _ fun h => by
    have := randomizerHashInput_length prf parameter message
    rcases seedHit_length h with h' | h' <;> omega]

theorem eval_messageDigest (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) :
    evalWithAnswerFn f
        (messageDigest parameter root message randomness : OracleComp HashSpec MessageDigest) =
      evalWithAnswerFn f'
        (messageDigest parameter root message randomness : OracleComp HashSpec MessageDigest) := by
  simp only [messageDigest, messageDigestCall, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    eval_sequenceFin', Completeness.eval_oracleHash]
  congr 2
  funext call
  exact hoff _ fun h => by
    have := messageDigestInput_length parameter root message randomness call
    rcases seedHit_length h with h' | h' <;> omega

/-- Levels built from nodes that agree are the same. -/
theorem eval_merkleLevelsFrom (node : Nat → Nat → HashInput → OracleComp HashSpec Digest)
    (node' : Nat → Nat → HashInput → OracleComp HashSpec Digest)
    (hnode : ∀ h j left right, evalWithAnswerFn f (node h j (nodePayload left right)) =
      evalWithAnswerFn f' (node' h j (nodePayload left right))) :
    ∀ (remaining height : Nat) (below : List Digest),
      evalWithAnswerFn f (Crate.merkleLevelsFrom node height below remaining) =
        evalWithAnswerFn f' (Crate.merkleLevelsFrom node' height below remaining)
  | 0, _, _ => rfl
  | remaining + 1, height, below => by
      simp only [Crate.merkleLevelsFrom, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_mapM',
        hnode]
      rw [eval_merkleLevelsFrom node node' hnode remaining]

/-- Threads of steps that agree agree. -/
theorem eval_sequenceThread {σ : Type} :
    ∀ {n : Nat} {α : Fin n → Type} (c : (i : Fin n) → σ → OracleComp Spec2 (Option (α i × σ)))
      (c' : (i : Fin n) → σ → OracleComp HashSpec (Option (α i × σ)))
      (_ : ∀ i s, evalWithAnswerFn (answerTwo f g) (c i s) = evalWithAnswerFn f' (c' i s)) (s : σ),
      evalWithAnswerFn (answerTwo f g) (sequenceThread c s) = evalWithAnswerFn f' (sequenceThread c' s)
  | 0, _, _, _, _, _ => rfl
  | n + 1, α, c, c', h, s => by
      simp only [sequenceThread, evalWithAnswerFn_bind, h]
      rcases evalWithAnswerFn f' (c' (Fin.last n) s) with _ | ⟨last, next⟩
      · rfl
      · simp only [evalWithAnswerFn_bind]
        rw [eval_sequenceThread (α := fun i => α i.castSucc) (fun i => c i.castSucc)
          (fun i => c' i.castSucc) (fun i s => h i.castSucc s) next]
        rcases evalWithAnswerFn f' (sequenceThread (fun i => c' i.castSucc) next) with _ | init <;> rfl

/-! ### The verifier's Keccak-256 calls name no seed -/

theorem eval_treeFold (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (path : Nat → Digest) : ∀ (levels : Nat) (value : Digest),
      evalWithAnswerFn f (treeFold parameter lay tree leaf path levels value : OracleComp HashSpec Digest) =
        evalWithAnswerFn f' (treeFold parameter lay tree leaf path levels value : OracleComp HashSpec Digest)
  | 0, _ => rfl
  | levels + 1, value => by
      simp only [treeFold, evalWithAnswerFn_bind, eval_treeFold parameter lay tree leaf path levels value]
      split <;> exact eval_nodeHash hoff _ _ _ _

theorem eval_forsFold (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (path : Fin forsHeight → Digest) : ∀ (levels : Nat) (value : Digest),
      evalWithAnswerFn f (forsFold parameter index κ leaf path levels value : OracleComp HashSpec Digest) =
        evalWithAnswerFn f' (forsFold parameter index κ leaf path levels value : OracleComp HashSpec Digest)
  | 0, _ => rfl
  | levels + 1, value => by
      simp only [forsFold, evalWithAnswerFn_bind, eval_forsFold parameter index κ leaf path levels value]
      split
      · split <;> exact eval_nodeHash hoff _ _ _ _
      · rfl

theorem eval_otsLeaf (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : Digest) (counter : Counter) (values : ChainIndex → Digest) :
    evalWithAnswerFn f (otsLeaf parameter lay tree leaf (rootPayload message) counter values :
        OracleComp HashSpec (Option Digest)) =
      evalWithAnswerFn f' (otsLeaf parameter lay tree leaf (rootPayload message) counter values :
        OracleComp HashSpec (Option Digest)) := by
  simp only [otsLeaf, evalWithAnswerFn_bind, eval_encode hoff]
  split
  · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_sequenceFin', recoverChain,
      eval_chainWalk hoff, eval_leafHash hoff]
  · rfl

theorem eval_verifyLayers (parameter : PublicParameter) (index : Index) (signature : Signature) :
    ∀ (n : Nat) (message : Digest),
      evalWithAnswerFn f (verifyLayers parameter index signature n (rootPayload message) :
          OracleComp HashSpec (Option Digest)) =
        evalWithAnswerFn f' (verifyLayers parameter index signature n (rootPayload message) :
          OracleComp HashSpec (Option Digest))
  | 0, _ => rfl
  | n + 1, message => by
      simp only [verifyLayers]
      split
      · simp only [evalWithAnswerFn_bind, eval_otsLeaf hoff]
        split
        · simp only [evalWithAnswerFn_bind, eval_treeFold hoff]
          split
          · rfl
          · exact eval_verifyLayers parameter index signature n _
        · rfl
      · rfl

/-- The verifier reads the same answers on `f` and `f'`. -/
theorem eval_verify (publicKey : PublicKey) (message : Message) (signature : Signature) :
    evalWithAnswerFn f (Concrete.verify publicKey message signature : OracleComp HashSpec Bool) =
      evalWithAnswerFn f' (Concrete.verify publicKey message signature : OracleComp HashSpec Bool) := by
  simp only [Concrete.verify, forsRecover, treeRecover, evalWithAnswerFn_bind, eval_messageDigest hoff,
    eval_sequenceFin', eval_forsLeafHash hoff, eval_forsFold hoff, eval_forsPublicKey hoff,
    eval_verifyLayers hoff]
  split <;> rfl

end Agree

/-! ### The secrets -/

section Secrets

variable {f'} {g} {seed : MasterSeed} {material : Material}
  (hf' : PreparedAgreement f' seed material) (hg : XofAgreement g seed material)

include hg in
theorem eval_expandKey : evalWithAnswerFn (answerTwo f g) (expandKey seed) = materialKey seed material := by
  rw [expandKey, eval_map', eval_xofBytes, hg.keys]

include hf' in
theorem eval_crateExpandKey :
    evalWithAnswerFn f' (Crate.expandKey seed : OracleComp HashSpec Crate.ExpandedKey) =
      materialKey seed material := by
  simp only [Crate.expandKey, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    Completeness.eval_oracleHash]
  rw [show keySeedInput seed 1 = prfInput seed from rfl, hf'.2.1,
    show keySeedInput seed 0 = parameterInput seed from rfl, hf'.1]
  rfl

include hf' hg in
theorem eval_otsSecrets (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    evalWithAnswerFn (answerTwo f g) (otsSecrets (materialKey seed material) lay tree leaf) =
      evalWithAnswerFn f' (Seeded.otsSecrets (parameter material) lay tree leaf seed :
        OracleComp HashSpec (ChainIndex → Digest)) := by
  rw [otsSecrets, eval_map', eval_xofBytes]
  simp only [materialKey]
  rw [hg.ots]
  simp only [Seeded.otsSecrets, Completeness.eval_sequenceFin, deriveKey, evalWithAnswerFn_bind,
    evalWithAnswerFn_pure, Completeness.eval_oracleHash]
  funext chain
  rw [show keygenHashInput (parameter material) (.ots lay tree leaf chain) seed =
    secretInput seed material (.inl (lay, tree, leaf, chain)) from rfl, hf'.2.2]

include hf' hg in
theorem eval_forsSecret (index : Index) (κ : FTree) (s : Nat) :
    evalWithAnswerFn f' (Crate.prf (materialKey seed material) (.fors index κ (Crate.forsLeafOfNat s)) :
        OracleComp HashSpec Digest) =
      evalWithAnswerFn (answerTwo f g) (forsSecrets (materialKey seed material) index κ)
        (Crate.forsLeafOfNat s) := by
  rw [forsSecrets, eval_map', eval_xofBytes]
  simp only [materialKey]
  rw [hg.fors]
  simp only [Crate.prf, deriveKey, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    Completeness.eval_oracleHash]
  rw [show keygenHashInput (parameter material) (.fors index κ (Crate.forsLeafOfNat s)) seed =
    secretInput seed material (.inr (.inl (index, κ, Crate.forsLeafOfNat s))) from rfl, hf'.2.2]

end Secrets

/-! ### The algorithms -/

section Algorithms

variable {f f'} {g} {seed : MasterSeed} {material : Material}
  (hf' : PreparedAgreement f' seed material) (hoff : ∀ x, ¬SeedHit x seed → f x = f' x)
  (hg : XofAgreement g seed material)
include hf' hoff hg

theorem eval_otsPublicLeaf (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    evalWithAnswerFn (answerTwo f g) (otsPublicLeaf (materialKey seed material) lay tree leaf) =
      evalWithAnswerFn f' (Crate.otsPublicLeaf (materialKey seed material) lay tree leaf :
        OracleComp HashSpec Digest) := by
  simp only [eval_liftH, otsPublicLeaf, Crate.otsPublicLeaf, Seeded.oneTimePublicKey, evalWithAnswerFn_bind,
    eval_otsSecrets f hf' hg, eval_sequenceFin', eval_chainWalk hoff, eval_leafHash hoff]
  rfl

theorem eval_otsSignFrom (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : Digest) :
    ∀ attempts counter,
      evalWithAnswerFn (answerTwo f g)
          (otsSignFrom (materialKey seed material) lay tree leaf message attempts counter) =
        evalWithAnswerFn f' (Seeded.otsSignFrom (parameter material) lay tree leaf seed
          (rootPayload message) attempts counter : OracleComp HashSpec _)
  | 0, _ => rfl
  | attempts + 1, counter => by
      simp only [eval_liftH, otsSignFrom, Seeded.otsSignFrom, evalWithAnswerFn_bind]
      rw [show (materialKey seed material).publicSeed = parameter material from rfl,
        eval_encode hoff]
      rcases evalWithAnswerFn f' (encode (parameter material) lay tree leaf (rootPayload message)
        (BitVec.ofNat counterBits counter) : OracleComp HashSpec _) with _ | encoding
      · exact eval_otsSignFrom lay tree leaf message attempts (counter + 1)
      · simp only [eval_liftH, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_otsSecrets f hf' hg,
          eval_sequenceFin', eval_chainWalk hoff]

theorem eval_otsSign (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : Digest) :
    evalWithAnswerFn (answerTwo f g) (otsSign (materialKey seed material) lay tree leaf message) =
      evalWithAnswerFn f' (Crate.otsSign (materialKey seed material) lay tree leaf message :
        OracleComp HashSpec _) :=
  eval_otsSignFrom hf' hoff hg lay tree leaf message _ _

theorem eval_treeLevels (lay : Layer) (tree : TreeIndex) :
    evalWithAnswerFn (answerTwo f g) (treeLevels (materialKey seed material) lay tree) =
      evalWithAnswerFn f' (Crate.treeLevels (materialKey seed material) lay tree :
        OracleComp HashSpec _) := by
  simp only [eval_liftH, treeLevels, Crate.treeLevels, evalWithAnswerFn_bind, eval_mapM',
    eval_otsPublicLeaf hf' hoff hg, Crate.merkleLevels]
  exact eval_merkleLevelsFrom hoff _ _ (fun _ _ _ _ => eval_nodeHash hoff _ _ _ _) _ _ _

theorem eval_forsTreeOpen (index : Index) (κ : FTree) (leaf : FLeaf) :
    evalWithAnswerFn (answerTwo f g) (forsTreeOpen (materialKey seed material) index κ leaf) =
      evalWithAnswerFn f' (Crate.forsTreeOpen (materialKey seed material) index κ leaf :
        OracleComp HashSpec _) := by
  simp only [eval_liftH, forsTreeOpen, Crate.forsTreeOpen, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    eval_mapM', eval_forsLeafHash hoff, Crate.merkleLevels]
  have hsecrets : ∀ s, s < 2 ^ forsHeight →
      ((List.range (2 ^ forsHeight)).map fun s => evalWithAnswerFn f'
        (Crate.prf (materialKey seed material) (.fors index κ (Crate.forsLeafOfNat s)) :
          OracleComp HashSpec Digest)).getD s 0 =
        evalWithAnswerFn (answerTwo f g) (forsSecrets (materialKey seed material) index κ)
          (Crate.forsLeafOfNat s) := fun s hs => by
    rw [Crate.getD_map_range _ _ _ _ hs, eval_forsSecret f hf' hg]
  have hleaves : ((List.range (2 ^ forsHeight)).map fun s => evalWithAnswerFn f'
      (forsLeafHash (materialKey seed material).publicSeed index κ (Crate.forsLeafOfNat s)
        (((List.range (2 ^ forsHeight)).map fun s => evalWithAnswerFn f'
          (Crate.prf (materialKey seed material) (.fors index κ (Crate.forsLeafOfNat s)) :
            OracleComp HashSpec Digest)).getD s 0) : OracleComp HashSpec Digest)) =
      (List.range (2 ^ forsHeight)).map fun s => evalWithAnswerFn f'
        (forsLeafHash (materialKey seed material).publicSeed index κ (Crate.forsLeafOfNat s)
          (evalWithAnswerFn (answerTwo f g) (forsSecrets (materialKey seed material) index κ)
            (Crate.forsLeafOfNat s)) : OracleComp HashSpec Digest) :=
    List.map_congr_left fun s hs => by rw [hsecrets s (List.mem_range.mp hs)]
  rw [hleaves, eval_merkleLevelsFrom hoff _ _ (fun h j l r => eval_forsNodeHash hoff _ _ _ h j l r),
    hsecrets leaf.val leaf.isLt, Crate.forsLeafOfNat_val]

theorem eval_forsOpen (index : Index) (leaves : FTree → FLeaf) :
    evalWithAnswerFn (answerTwo f g) (forsOpen (materialKey seed material) index leaves) =
      evalWithAnswerFn f' (Crate.forsOpen (materialKey seed material) index leaves :
        OracleComp HashSpec _) := by
  simp only [eval_liftH, forsOpen, Crate.forsOpen, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    eval_sequenceFin', eval_forsTreeOpen hf' hoff hg, eval_forsPublicKey hoff]

theorem eval_keygenInternal :
    evalWithAnswerFn (answerTwo f g) (keygenInternal (materialKey seed material)) =
      evalWithAnswerFn f' (Crate.keygenInternal (materialKey seed material) :
        OracleComp HashSpec _) := by
  simp only [keygenInternal, Crate.keygenInternal, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    eval_treeLevels hf' hoff hg]

theorem eval_signLayer (top : List (List Digest)) (index : Index) (lay : Layer) (message : Digest) :
    evalWithAnswerFn (answerTwo f g) (signLayer (materialKey seed material) top index lay message) =
      evalWithAnswerFn f' (Crate.signLayer (materialKey seed material) top index lay message :
        OracleComp HashSpec _) := by
  simp only [signLayer, Crate.signLayer, evalWithAnswerFn_bind, eval_otsSign hf' hoff hg]
  rcases evalWithAnswerFn f' (Crate.otsSign (materialKey seed material) lay (treeIndexAt index lay)
    (leafIndexAt index lay) message : OracleComp HashSpec _) with _ | ⟨counter, values⟩
  · rfl
  · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_ite', eval_treeLevels hf' hoff hg]

theorem eval_signWithExpandedKey (message : Message) :
    evalWithAnswerFn (answerTwo f g) (signWithExpandedKey (materialKey seed material) message) =
      evalWithAnswerFn f' (Crate.signWithExpandedKey (materialKey seed material) message :
        OracleComp HashSpec _) := by
  simp only [eval_liftH, signWithExpandedKey, Crate.signWithExpandedKey, evalWithAnswerFn_bind,
    eval_keygenInternal hf' hoff hg]
  rcases evalWithAnswerFn f' (Crate.keygenInternal (materialKey seed material) :
    OracleComp HashSpec _) with ⟨publicKey, top⟩
  simp only [eval_prfMessage hoff, eval_messageDigest hoff, eval_forsOpen hf' hoff hg]
  rcases evalWithAnswerFn f' (Crate.forsOpen (materialKey seed material) _ _ :
    OracleComp HashSpec _) with ⟨forsKey, opening⟩
  rw [eval_sequenceThread g hoff _ _ (fun lay below => eval_signLayer hf' hoff hg top _ lay below)]
  rcases evalWithAnswerFn f' (sequenceThread (fun lay below => Crate.signLayer
    (materialKey seed material) top _ lay below) forsKey : OracleComp HashSpec _) with _ | layers <;> rfl

/-- **Key generation**: the crate with SHAKE256 secrets on the fixed run gives FORS's public key on
`f'`, and keeps `SK.seed`. -/
theorem eval_keygen :
    evalWithAnswerFn (answerTwo f g) (keygen seed) =
      ((evalWithAnswerFn f' (Seeded.keygen seed)).1, seed) := by
  rw [← Crate.eval_keygen f' seed]
  simp only [keygen, Crate.keygen, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    eval_expandKey f hg, eval_crateExpandKey hf', eval_keygenInternal hf' hoff hg]

/-- **Signing**: the crate with SHAKE256 secrets on the fixed run signs as FORS's signer on `f'`,
with the key FORS's key generation gives on `f'`. -/
theorem eval_sign (message : Message) :
    evalWithAnswerFn (answerTwo f g) (sign seed message) =
      evalWithAnswerFn f' (Seeded.sign (evalWithAnswerFn f' (Seeded.keygen seed)).2 message) := by
  rw [← Crate.eval_sign f' seed message]
  simp only [sign, Crate.sign, evalWithAnswerFn_bind, eval_expandKey f hg,
    eval_crateExpandKey hf', eval_signWithExpandedKey hf' hoff hg]

end Algorithms

end FORS.Crate2

end
