module

public import Sphincs.Model
public import FORS.Scheme.Crate2
import Common.MonadMorphism
import Common.SequenceFin

@[expose] public section

/-!
# The crate's key generation and signer: FORS's two-hash copy is the statement's

`FORS/Scheme/Crate2.lean` writes the crate's `key_gen` and `sign` (`crates/lean_sphincs`) in FORS's
primitives and types over the two hashes, function for function as `Statement/LeanSphincs.lean`
transcribes them (`KeyGenerationAndSigning`). Here, Keccak-256 and SHAKE256 computed over `π`
(`Common.TwoHash.twoHashOverPermutation` with `FORS.Crate2.keccakEquiv` and
`FORS.Crate2.xofReading`), they are the statement's (`simulateQ_keygenInternal`, `simulateQ_sign`),
through the maps of the keys and signatures of `Sphincs/Model.lean`: the layers reversed
(`toLayer`), each node's domain the statement's (`toDomain`), a FORS node's index in its tree as
every tree built level by level computes it (`simulateQ_merkleLevelsFrom`), the SHAKE256 inputs the
statement's (`keyDerivationInput_eq`, `otsInput_eq`, `forsInput_eq`) and their outputs read alike
(`map_simulateQ_xofBytes`: the zeros past a call's bytes are not read). FORS's Keccak-256
computations (`FORS.Crate2.liftH`) are the model's over `π` (`simulateQ_liftH`). Mapped back to the
statement's types they are `Sphincs.Model.simulateQ_crateKeygen` and
`Sphincs.Model.simulateQ_crateSign`, which `Sphincs/Security.lean` reads.
-/

open OracleComp OracleSpec

namespace Sphincs.CrateSim

open HashSig HashSig.OverPermutation Common Common.SufCma
open FORS.Crate2 (Spec2 XofKind xofLength xofPad xofTake xofBytes digestsOf xofReading liftH
  keccakEquiv)
open Sphincs.Model (params toLayer toLeaf toDomain InRange adrsBytes_makeAdrs adrsBytes_forsFields
  layerHeight_toLayer sim_bind sim_pure bind_eq_of simulateQ_tweakableHash simulateQ_chainWalk
  simulateQ_leafHash simulateQ_encode toModelPublicKey toModelTreeOpening toModelSignature
  simulateQ_messageDigestCall digestIndex_eq digestLeaves_eq simulateQ_oracleHash)

attribute [local instance] params

local notation "σ" => schemeHashOverPermutation

/-- The two hashes over `π`, as the end theorem reads them. -/
local notation "τ" =>
  Common.TwoHash.twoHashOverPermutation keccakEquiv xofReading.len xofReading.rd

/-! ## Binds, lists and sequences -/

theorem sim2_bind {α β : Type} (x : OracleComp Spec2 α) (f : α → OracleComp Spec2 β) :
    simulateQ τ (x >>= f) = simulateQ τ x >>= fun a ↦ simulateQ τ (f a) :=
  simulateQ_bind _ _ _

theorem sim2_pure {α : Type} (a : α) : simulateQ τ (pure a : OracleComp Spec2 α) = pure a :=
  simulateQ_pure _ _

theorem sim2_ite {α : Type} (c : Prop) [Decidable c] (a b : OracleComp Spec2 α) :
    simulateQ τ (if c then a else b) = if c then simulateQ τ a else simulateQ τ b := by
  split <;> rfl

theorem sim2_mapM {α β : Type} (f : α → OracleComp Spec2 β) (l : List α) :
    simulateQ τ (List.mapM f l) = l.mapM fun a ↦ simulateQ τ (f a) :=
  mapM_natural (fun x ↦ simulateQ τ x) (fun _ ↦ sim2_pure ..) (fun _ _ ↦ sim2_bind ..) f l

theorem simulateQ_mapM {α β : Type} (f : α → OracleComp FORS.HashSpec β) (l : List α) :
    simulateQ σ (List.mapM (m := OracleComp FORS.HashSpec) f l) =
      l.mapM fun a ↦ simulateQ σ (f a) :=
  mapM_natural (fun x ↦ simulateQ σ x) (fun _ ↦ sim_pure ..) (fun _ _ ↦ sim_bind ..) f l

theorem sim2_sequenceFin {α : Type} {n : ℕ} (c : Fin n → OracleComp Spec2 α) :
    simulateQ τ (FORS.Concrete.sequenceFin c) = sequenceFin fun i ↦ simulateQ τ (c i) := by
  induction n with
  | zero => simp only [FORS.Concrete.sequenceFin, sequenceFin, sim2_pure]
  | succ n ih =>
    simp only [FORS.Concrete.sequenceFin, Common.sequenceFin_succ, sim2_bind, sim2_pure, ih]

/-- `mapM` of functions that agree on the list. -/
theorem mapM_congr_mem {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} {f g : α → m β} :
    ∀ l : List α, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.mapM_cons]
    rw [h a (List.mem_cons_self ..),
      mapM_congr_mem l fun b hb ↦ h b (List.mem_cons_of_mem _ hb)]

/-- What follows a `mapM` reads a list of its length. -/
theorem mapM_bind_congr {m : Type → Type} [Monad m] [LawfulMonad m] {α β γ : Type}
    (f : α → m β) : ∀ (l : List α) (k₁ k₂ : List β → m γ),
      (∀ ys : List β, ys.length = l.length → k₁ ys = k₂ ys) → l.mapM f >>= k₁ = l.mapM f >>= k₂
  | [], k₁, k₂, h => by simp only [List.mapM_nil, pure_bind]; exact h [] rfl
  | a :: l, k₁, k₂, h => by
    simp only [List.mapM_cons, bind_assoc, pure_bind]
    refine bind_congr fun b ↦ ?_
    exact mapM_bind_congr f l (fun ys ↦ k₁ (b :: ys)) (fun ys ↦ k₂ (b :: ys))
      fun ys hys ↦ h (b :: ys) (by simp [hys])

/-- `sequenceFin` through a map of its entries. -/
theorem sequenceFin_map {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} (g : α → β) :
    ∀ (n : ℕ) (f : Fin n → m α),
      sequenceFin (fun i ↦ g <$> f i) = (fun v ↦ g ∘ v) <$> sequenceFin f
  | 0, f => by
    simp only [sequenceFin, map_pure]
    congr 1
    funext i
    exact i.elim0
  | n + 1, f => by
    simp only [sequenceFin, map_bind, bind_map_left, map_pure]
    refine bind_congr fun head ↦ ?_
    rw [sequenceFin_map g n (fun i : Fin n ↦ f i.succ), bind_map_left]
    refine bind_congr fun tail ↦ ?_
    congr 1
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

/-! ## The two hashes -/

/-- **Keccak-256**: FORS's computations lifted to the two hashes are the model's over `π`. -/
theorem simulateQ_liftH {α : Type} (computation : OracleComp FORS.HashSpec α) :
    simulateQ τ (liftH computation) = simulateQ σ computation :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply (fun input ↦
    (simulateQ_spec_query τ (.inl input)).trans (by
      simp only [Common.TwoHash.twoHashOverPermutation, schemeHashOverPermutation,
        keccak256OverPermutation, Functor.map_map]
      rfl)) computation

/-- SHAKE256's output is its squeeze cut to the bytes asked for. -/
theorem map_shake256_take {m : Type → Type} [Monad m] [LawfulMonad m]
    (π : LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) (input : List UInt8)
    (L : ℕ) {β : Type} (h : List UInt8 → β) :
    h <$> shake256 π input L = (fun output ↦ h (output.take L)) <$> shake256 π input L := by
  simp only [shake256, map_bind, map_pure, List.take_take, min_self]

theorem xofTake_xofPad (k : XofKind) (bytes : List UInt8) (h : bytes.length ≤ xofLength k) :
    xofTake k (xofPad bytes) = bytes ++ List.replicate (xofLength k - bytes.length) 0 := by
  have hk := FORS.Crate2.xofLength_le k
  apply List.ext_getElem
  · simp [xofTake, xofPad]
    omega
  · intro i h1 h2
    simp only [xofTake, xofPad, Vector.toList_ofFn, List.getElem_take, List.getElem_ofFn,
      List.getElem_append, List.getElem_replicate]
    split
    · rw [List.getD_eq_getElem]
    · rw [List.getD_eq_default _ _ (by omega)]

/-- Zeros past the end of a little-endian number do not change it. -/
theorem ofLittleEndianBytes_append_replicate (n z : ℕ) (bytes : List UInt8) :
    ofLittleEndianBytes n (bytes ++ List.replicate z 0) = ofLittleEndianBytes n bytes := by
  have hzero : (List.replicate z (0 : UInt8)).foldr (fun byte acc ↦ byte.toNat + 256 * acc) 0 = 0 := by
    induction z with
    | zero => rfl
    | succ z ih => simp [List.replicate_succ, ih]
  simp only [ofLittleEndianBytes, List.foldr_append, hzero]

/-- A window of bytes followed by zeros reads as the window. -/
theorem window_append_replicate (n z a b : ℕ) (bytes : List UInt8) :
    ofLittleEndianBytes n (((bytes ++ List.replicate z 0).drop a).take b) =
      ofLittleEndianBytes n ((bytes.drop a).take b) := by
  rw [List.drop_append, List.drop_replicate, List.take_append, List.take_replicate,
    ofLittleEndianBytes_append_replicate]

theorem take_append_replicate (n z b : ℕ) (bytes : List UInt8) :
    ofLittleEndianBytes n ((bytes ++ List.replicate z 0).take b) =
      ofLittleEndianBytes n (bytes.take b) := by
  simpa using window_append_replicate n z 0 b bytes

/-- **A SHAKE256 call**, read by a function that ignores trailing zeros, is the statement's
SHAKE256 read alike. -/
theorem map_simulateQ_xofBytes {β : Type} (input : List UInt8) (k : XofKind)
    (read : List UInt8 → β) (hread : ∀ bytes z, read (bytes ++ List.replicate z 0) = read bytes) :
    read <$> simulateQ τ (xofBytes input k) =
      read <$> shake256 queryPermutation input (xofLength k) := by
  have hq : simulateQ τ (liftM ((Spec2).query (.inr (input, k))) : OracleComp Spec2 _) =
      xofPad <$> shake256 queryPermutation input (xofLength k) := simulateQ_spec_query τ _
  rw [xofBytes, simulateQ_map, hq, Functor.map_map, Functor.map_map, map_shake256_take,
    map_shake256_take _ _ _ read]
  refine congrArg (· <$> _) (funext fun output ↦ ?_)
  show read (xofTake k (xofPad (output.take (xofLength k)))) = read (output.take (xofLength k))
  rw [xofTake_xofPad k _ (List.length_take_le _ _), hread]

theorem digestsOf_append_replicate (count : ℕ) (bytes : List UInt8) (z : ℕ) :
    digestsOf count (bytes ++ List.replicate z 0) = digestsOf count bytes := by
  funext i
  exact window_append_replicate 18 z _ 18 bytes

/-! ## The SHAKE256 inputs -/

theorem keyDerivationInput_eq (seed : FORS.MasterSeed) :
    FORS.Crate2.keyDerivationInput seed = KeyGenerationAndSigning.keyDerivationInput ⟨seed⟩ := by
  have h := adrsBytes_makeAdrs .keys 0 0 0 0 0
  simp only [FORS.Crate2.keyDerivationInput, FORS.keysFields,
    KeyGenerationAndSigning.keyDerivationInput, KeyGenerationAndSigning.keyDerivationPrefix,
    KeyGenerationAndSigning.keysAddress]
  rw [show FORS.makeAdrs 0 0 9 0 0 0 = FORS.makeAdrs 0 0 AddressType.keys.word 0 0 0 from rfl, h]
  rfl

/-- A one-time key's SHAKE256 input: FORS's derivation input of its first chain is the statement's
`PK.seed ‖ ADRS ‖ SK.seed` at the key's `WOTS_PRF` address. -/
theorem otsInput_eq (parameter : FORS.PublicParameter) (lay : FORS.Layer) (tree : FORS.TreeIndex)
    (leaf : FORS.LeafIndex) (seed : FORS.MasterSeed) :
    FORS.Crate2.otsInput parameter lay tree leaf seed =
      addressedHashInput parameter (keygenDomainFields (.oneTimeKey (toLayer lay) tree (toLeaf leaf)))
        seed.toList :=
  congrArg (fun address ↦ FORS.bytesLE 18 parameter ++ address ++ seed.toList)
    (adrsBytes_makeAdrs .wotsPrf (toLayer lay).val tree.val (toLeaf leaf).val 0 0)

/-- A FORS tree's SHAKE256 input: FORS's derivation input of its first leaf is the statement's
`PK.seed ‖ ADRS ‖ SK.seed` at the tree's `FORS_PRF` address. -/
theorem forsInput_eq (parameter : FORS.PublicParameter) (index : FORS.Index) (κ : FORS.FTree)
    (seed : FORS.MasterSeed) :
    FORS.Crate2.forsInput parameter index κ seed =
      addressedHashInput parameter (keygenDomainFields (.forsTree index κ)) seed.toList := by
  have h := adrsBytes_forsFields .forsPrf index 0 (κ.val * 2 ^ FORS.forsHeight)
  simp only [FORS.Crate2.forsInput, FORS.keygenHashInput, FORS.keygenDomainFields, Nat.add_zero]
  rw [show (6 : ℕ) = AddressType.forsPrf.word from rfl, h]
  rfl

/-! ## The key -/

/-- The statement's expanded key as the copy's. -/
def ofExpandedKey (key : KeyGenerationAndSigning.ExpandedKey) : FORS.Crate.ExpandedKey :=
  ⟨key.secretSeed.bytes, key.secretPrfKey, key.publicSeed⟩

/-- The copy's expanded key as the statement's. -/
def toExpandedKey (key : FORS.Crate.ExpandedKey) : KeyGenerationAndSigning.ExpandedKey :=
  ⟨⟨key.secretSeed⟩, key.secretPrfKey, key.publicSeed⟩

theorem toExpandedKey_ofExpandedKey (key : KeyGenerationAndSigning.ExpandedKey) :
    toExpandedKey (ofExpandedKey key) = key := rfl

theorem simulateQ_expandKey (seed : FORS.MasterSeed) :
    simulateQ τ (FORS.Crate2.expandKey seed) =
      ofExpandedKey <$> KeyGenerationAndSigning.expandKey queryPermutation ⟨seed⟩ := by
  rw [FORS.Crate2.expandKey, simulateQ_map, map_simulateQ_xofBytes _ _ _ fun bytes z ↦ by
    simp only [FORS.Crate2.expandedOf, window_append_replicate, take_append_replicate]]
  simp only [KeyGenerationAndSigning.expandKey, keyDerivationInput_eq, map_eq_bind_pure_comp,
    bind_assoc, pure_bind]
  rfl

theorem simulateQ_prfMessage (secretPrfKey : FORS.HashOutput) (publicSeed : FORS.PublicParameter)
    (message : FORS.Message) :
    simulateQ τ (liftH (FORS.Crate.prfMessage secretPrfKey publicSeed message)) =
      KeyGenerationAndSigning.prfMessage queryPermutation secretPrfKey publicSeed message := by
  simp only [simulateQ_liftH, FORS.Crate.prfMessage, KeyGenerationAndSigning.prfMessage, sim_bind,
    sim_pure, simulateQ_oracleHash]
  rfl

/-! ## One-time keys -/

theorem simulateQ_otsSecrets (key : FORS.Crate.ExpandedKey) (lay : FORS.Layer)
    (tree : FORS.TreeIndex) (leaf : FORS.LeafIndex) :
    simulateQ τ (FORS.Crate2.otsSecrets key lay tree leaf) =
      KeyGenerationAndSigning.otsSecrets queryPermutation (toExpandedKey key) (toLayer lay) tree
        (toLeaf leaf) := by
  rw [FORS.Crate2.otsSecrets, simulateQ_map,
    map_simulateQ_xofBytes _ _ _ (digestsOf_append_replicate _), otsInput_eq]
  rfl

theorem simulateQ_otsPublicLeaf (key : FORS.Crate.ExpandedKey) (lay : FORS.Layer)
    (tree : FORS.TreeIndex) (leaf : FORS.LeafIndex) :
    simulateQ τ (FORS.Crate2.otsPublicLeaf key lay tree leaf) =
      KeyGenerationAndSigning.otsPublicLeaf queryPermutation (toExpandedKey key) (toLayer lay)
        tree (toLeaf leaf) := by
  simp only [FORS.Crate2.otsPublicLeaf, KeyGenerationAndSigning.otsPublicLeaf, sim2_bind,
    simulateQ_otsSecrets, sim2_sequenceFin, simulateQ_liftH, simulateQ_chainWalk _ _ _ _,
    simulateQ_leafHash _ _ _ _]
  rfl

theorem simulateQ_otsSignFrom (key : FORS.Crate.ExpandedKey) (lay : FORS.Layer)
    (tree : FORS.TreeIndex) (leaf : FORS.LeafIndex) (message : FORS.Digest) :
    ∀ (attempts counter : ℕ),
      simulateQ τ (FORS.Crate2.otsSignFrom key lay tree leaf message attempts counter) =
        KeyGenerationAndSigning.otsSignFrom queryPermutation (toExpandedKey key) (toLayer lay) tree
          (toLeaf leaf) message attempts counter
  | 0, _ => by
    simp only [FORS.Crate2.otsSignFrom, KeyGenerationAndSigning.otsSignFrom]
    exact sim2_pure _
  | attempts + 1, counter => by
    simp only [FORS.Crate2.otsSignFrom, KeyGenerationAndSigning.otsSignFrom, sim2_bind,
      simulateQ_liftH, simulateQ_encode _ _ _ _]
    refine bind_congr fun found ↦ ?_
    rcases found with _ | encoding
    · exact simulateQ_otsSignFrom key lay tree leaf message attempts (counter + 1)
    · simp only [sim2_bind, sim2_pure, simulateQ_otsSecrets, sim2_sequenceFin, simulateQ_liftH,
        simulateQ_chainWalk _ _ _ _]
      rfl

theorem simulateQ_otsSign (key : FORS.Crate.ExpandedKey) (lay : FORS.Layer)
    (tree : FORS.TreeIndex) (leaf : FORS.LeafIndex) (message : FORS.Digest) :
    simulateQ τ (FORS.Crate2.otsSign key lay tree leaf message) =
      KeyGenerationAndSigning.otsSign queryPermutation (toExpandedKey key) (toLayer lay) tree
        (toLeaf leaf) message :=
  simulateQ_otsSignFrom key lay tree leaf message _ _

/-! ## Trees, level by level -/

/-- **A tree's levels**: the copy's are the statement's when their nodes are, at every height
`h` and index `j` the levels reach: node `j` of the level `k + 1` above `below` exists for
`j < |below| / 2^(k + 1)`. -/
theorem simulateQ_merkleLevelsFrom
    (node : ℕ → ℕ → FORS.HashInput → OracleComp FORS.HashSpec FORS.Digest)
    (node' : ℕ → ℕ → HashInput → OracleComp RandomPermutationOracles Digest)
    (P : ℕ → ℕ → Prop)
    (hnode : ∀ h j payload, P h j → simulateQ σ (node h j payload) = node' h j payload) :
    ∀ (remaining height : ℕ) (below : List FORS.Digest),
      (∀ k j, k < remaining → j < below.length / 2 ^ (k + 1) → P (height + k + 1) j) →
      simulateQ σ (FORS.Crate.merkleLevelsFrom (m := OracleComp FORS.HashSpec) node height below
        remaining) =
        KeyGenerationAndSigning.merkleLevelsFrom node' height below remaining
  | 0, height, below, _ => by
    simp only [FORS.Crate.merkleLevelsFrom, KeyGenerationAndSigning.merkleLevelsFrom]
    exact sim_pure _
  | remaining + 1, height, below, hP => by
    simp only [FORS.Crate.merkleLevelsFrom, KeyGenerationAndSigning.merkleLevelsFrom, sim_bind,
      sim_pure, simulateQ_mapM]
    rw [mapM_congr_mem _ fun j hj ↦ hnode _ _ _
      (hP 0 j (by omega) (by simpa using List.mem_range.mp hj))]
    refine mapM_bind_congr _ _ _ _ fun above habove ↦ ?_
    rw [simulateQ_merkleLevelsFrom node node' P hnode remaining (height + 1) above
      fun k j hk hj ↦ by
      have h := hP (k + 1) j (by omega) (by
        rw [habove, List.length_range, Nat.div_div_eq_div_mul, ← Nat.pow_succ'] at hj
        exact hj)
      rwa [show height + (k + 1) + 1 = height + 1 + k + 1 by omega] at h]
    rfl

theorem toLeaf_leafOfNat (value : ℕ) :
    toLeaf (FORS.Concrete.leafOfNat value) = leafOfNat value := rfl

theorem simulateQ_treeLevels (key : FORS.Crate.ExpandedKey) (lay : FORS.Layer)
    (tree : FORS.TreeIndex) :
    simulateQ τ (FORS.Crate2.treeLevels key lay tree) =
      KeyGenerationAndSigning.treeLevels queryPermutation (toExpandedKey key) (toLayer lay)
        tree := by
  simp only [FORS.Crate2.treeLevels, KeyGenerationAndSigning.treeLevels, sim2_bind, sim2_mapM,
    simulateQ_liftH, FORS.Crate.merkleLevels, KeyGenerationAndSigning.merkleLevels]
  rw [mapM_congr_mem _ fun leaf _ ↦ simulateQ_otsPublicLeaf key lay tree _]
  simp only [toLeaf_leafOfNat, layerHeight_toLayer]
  refine mapM_bind_congr _ _ _ _ fun leaves _ ↦ ?_
  exact simulateQ_merkleLevelsFrom _ _ (fun _ _ ↦ True)
    (fun h j payload _ ↦ simulateQ_tweakableHash _ (.node _ _ h j) trivial payload) _ _ _
    fun _ _ _ _ ↦ trivial

/-! ## FORS -/

/-- Where a FORS tree's levels reach: heights `1 .. a`, node `j` of height `h` below `2^(a - h)`. -/
def ForsNodeInRange (height node : ℕ) : Prop :=
  1 ≤ height ∧ height ≤ 10 ∧ node < 2 ^ (10 - height)

theorem simulateQ_forsNodeHash (parameter : FORS.PublicParameter) (index : FORS.Index)
    (κ : FORS.FTree) (height node : ℕ) (payload : FORS.HashInput)
    (h : ForsNodeInRange height node) :
    simulateQ σ (FORS.Crate.forsNodeHash (m := OracleComp FORS.HashSpec) parameter index κ height
      node payload) =
      Verification.tweakableHash queryPermutation parameter (.forsNode index κ height node)
        payload := by
  obtain ⟨h1, h2, h3⟩ := h
  have hlt : height - 1 < FORS.forsHeight := by show height - 1 < 10; omega
  have hnode : node < 2 ^ FORS.forsHeight := by
    show node < 2 ^ 10
    exact lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by decide) (by omega))
  have hin : InRange (.forsNode index κ ⟨height - 1, hlt⟩ (FORS.Crate.forsLeafOfNat node)) := by
    show node % 2 ^ 10 < 2 ^ (10 - (height - 1 + 1))
    rw [Nat.mod_eq_of_lt (show node < 2 ^ 10 from hnode), show height - 1 + 1 = height by omega]
    exact h3
  unfold FORS.Crate.forsNodeHash
  rw [dite_eq_left hlt, simulateQ_tweakableHash _ (.forsNode _ _ _ _) hin]
  simp only [toDomain, FORS.Crate.forsLeafOfNat, Nat.mod_eq_of_lt hnode,
    show height - 1 + 1 = height by omega]
  rfl

theorem simulateQ_forsSecrets (key : FORS.Crate.ExpandedKey) (index : FORS.Index) (κ : FORS.FTree) :
    simulateQ τ (FORS.Crate2.forsSecrets key index κ) =
      KeyGenerationAndSigning.forsSecrets queryPermutation (toExpandedKey key) index κ := by
  rw [FORS.Crate2.forsSecrets, simulateQ_map,
    map_simulateQ_xofBytes _ _ _ (digestsOf_append_replicate _), forsInput_eq]
  rfl

theorem simulateQ_forsTreeOpen (key : FORS.Crate.ExpandedKey) (index : FORS.Index)
    (κ : FORS.FTree) (leaf : FORS.FLeaf) :
    simulateQ τ (FORS.Crate2.forsTreeOpen key index κ leaf) =
      Prod.map id toModelTreeOpening <$>
        KeyGenerationAndSigning.forsTreeOpen queryPermutation (toExpandedKey key) index κ leaf := by
  simp only [FORS.Crate2.forsTreeOpen, KeyGenerationAndSigning.forsTreeOpen, sim2_bind, sim2_pure,
    sim2_mapM, simulateQ_liftH, simulateQ_forsSecrets, map_bind, map_pure, FORS.Crate.merkleLevels,
    KeyGenerationAndSigning.merkleLevels]
  refine bind_congr fun secrets ↦ ?_
  simp only [FORS.Concrete.forsLeafHash]
  simp only [simulateQ_tweakableHash _ (.forsLeaf _ _ _) trivial]
  refine mapM_bind_congr _ _ _ _ fun leafHashes hleaves ↦ ?_
  rw [simulateQ_merkleLevelsFrom _ _ ForsNodeInRange
    (fun h j payload hj ↦ simulateQ_forsNodeHash _ _ _ h j payload hj) _ _ _ fun k j hk hj ↦ by
      change k < 10 at hk
      rw [hleaves, List.length_range] at hj
      change j < 2 ^ 10 / 2 ^ (k + 1) at hj
      rw [Nat.pow_div (by omega) (by decide)] at hj
      exact ⟨by omega, by omega, by rwa [Nat.zero_add]⟩]
  rfl

theorem simulateQ_forsPublicKey (parameter : FORS.PublicParameter) (index : FORS.Index)
    (roots : FORS.FTree → FORS.Digest) :
    simulateQ σ (FORS.Concrete.forsPublicKey (m := OracleComp FORS.HashSpec) parameter index
      roots) = Verification.forsPublicKey queryPermutation parameter index roots :=
  simulateQ_tweakableHash _ (.forsRoots _) trivial _

theorem simulateQ_forsOpen (key : FORS.Crate.ExpandedKey) (index : FORS.Index)
    (leaves : FORS.FTree → FORS.FLeaf) :
    simulateQ τ (FORS.Crate2.forsOpen key index leaves) =
      Prod.map id (fun opening forsTree ↦ toModelTreeOpening (opening forsTree)) <$>
        KeyGenerationAndSigning.forsOpen queryPermutation (toExpandedKey key) index leaves := by
  simp only [FORS.Crate2.forsOpen, KeyGenerationAndSigning.forsOpen, sim2_bind, sim2_pure,
    sim2_sequenceFin, simulateQ_forsTreeOpen, map_bind, map_pure, simulateQ_liftH,
    simulateQ_forsPublicKey]
  refine (congrArg (· >>= _) (sequenceFin_map _ _ _)).trans ?_
  exact (bind_map_left _ _ _).trans (bind_congr fun trees ↦ rfl)

/-! ## Key generation -/

theorem simulateQ_keygenInternal (key : FORS.Crate.ExpandedKey) :
    simulateQ τ (FORS.Crate2.keygenInternal key) =
      Prod.map toModelPublicKey id <$>
        KeyGenerationAndSigning.keygenInternal queryPermutation (toExpandedKey key) := by
  simp only [FORS.Crate2.keygenInternal, KeyGenerationAndSigning.keygenInternal, sim2_bind,
    sim2_pure, simulateQ_treeLevels _ _, map_bind, map_pure]
  rfl

/-! ## Signing -/

/-- A statement digest as the model's (the same bits). -/
def toModelDigest (digest : Digest) : FORS.Digest := digest

/-- A statement layer signature as the model's. -/
def toModelLayer (lay : FORS.Layer) (part : LayerSignature (toLayer lay)) :
    FORS.LayerSignature lay :=
  ⟨part.counter, part.chainValues,
    fun level ↦ part.authenticationPath (Fin.cast (layerHeight_toLayer lay).symm level)⟩

theorem simulateQ_signLayer (key : FORS.Crate.ExpandedKey) (top : List (List FORS.Digest))
    (index : FORS.Index) (lay : FORS.Layer) (message : FORS.Digest) :
    simulateQ τ (FORS.Crate2.signLayer key top index lay message) =
      Option.map (Prod.map (toModelLayer lay) toModelDigest) <$>
        KeyGenerationAndSigning.signLayer queryPermutation (toExpandedKey key) top index
          (toLayer lay) message := by
  have htree := Model.treeIndexAt_eq index lay
  have hleaf := Model.leafIndexAt_eq index lay
  have hleafv : (FORS.Concrete.leafIndexAt index lay).val =
      (leafOfIndex (toLayer lay) index).val := congrArg Fin.val hleaf
  simp only [FORS.Crate2.signLayer, KeyGenerationAndSigning.signLayer, sim2_bind,
    simulateQ_otsSign _ _ _ _, map_bind]
  refine bind_eq_of (by rw [htree, hleaf]) fun found ↦ ?_
  rcases found with _ | ⟨counter, values⟩
  · simp only [sim2_pure, map_pure, Option.map_none]
  have hpair : ∀ levels : List (List Digest),
      (some (⟨counter, values, fun z ↦ FORS.Crate.levelNode levels z.val
          ((FORS.Concrete.leafIndexAt index lay).val >>> z.val ^^^ 1)⟩,
        FORS.Crate.levelNode levels (FORS.layerHeight lay) 0) :
          Option (FORS.LayerSignature lay × FORS.Digest)) =
        Option.map (Prod.map (toModelLayer lay) toModelDigest)
          (some (⟨counter, values, fun z ↦ KeyGenerationAndSigning.levelNode levels z.val
              ((leafOfIndex (toLayer lay) index).val >>> z.val ^^^ 1)⟩,
            KeyGenerationAndSigning.levelNode levels (layerHeight (toLayer lay)) 0)) := by
    intro levels
    simp only [Option.map_some, Prod.map, toModelLayer, hleafv, layerHeight_toLayer]
    rfl
  by_cases htop : lay = FORS.topLayer
  · have htop' : toLayer lay = topLayer := by rw [htop]; rfl
    simp only [sim2_bind, sim2_ite]
    rw [ite_eq_left htop, ite_eq_left htop']
    simp only [sim2_pure, pure_bind]
    exact congrArg pure (hpair top)
  · have htop' : ¬toLayer lay = topLayer := fun h ↦ htop (by
      rw [← Model.ofLayer_toLayer lay, h]; rfl)
    simp only [sim2_bind, sim2_ite]
    rw [ite_eq_right htop, ite_eq_right htop']
    simp only [sim2_pure, simulateQ_treeLevels _ _ _, map_bind, map_pure]
    rw [htree]
    exact bind_congr fun levels ↦ congrArg pure (hpair levels)

theorem sim2_signLayer_bind {β : Type} (key : FORS.Crate.ExpandedKey)
    (top : List (List FORS.Digest)) (index : FORS.Index) (lay : FORS.Layer)
    (message : FORS.Digest)
    (k : Option (FORS.LayerSignature lay × FORS.Digest) → OracleComp Spec2 β) :
    simulateQ τ (FORS.Crate2.signLayer key top index lay message >>= k) =
      KeyGenerationAndSigning.signLayer queryPermutation (toExpandedKey key) top index
        (toLayer lay) message >>= fun r ↦
          simulateQ τ (k (Option.map (Prod.map (toModelLayer lay) toModelDigest) r)) := by
  rw [sim2_bind, simulateQ_signLayer]
  exact bind_map_left _ _ _

/-- One step of `sequenceThread`: the last index first. -/
theorem sequenceThread_succ {m : Type → Type} [Monad m] {S : Type} {n : ℕ}
    {α : Fin (n + 1) → Type} (c : (i : Fin (n + 1)) → S → m (Option (α i × S))) (s : S) :
    FORS.Concrete.sequenceThread c s = (do
      let some (last, next) ← c (Fin.last n) s | return none
      let some init ← FORS.Concrete.sequenceThread (α := fun i ↦ α i.castSucc)
          (fun i ↦ c i.castSucc) next | return none
      return some (Fin.lastCases (motive := α) last init)) := rfl

theorem sequenceThread_zero {m : Type → Type} [Monad m] {S : Type} {α : Fin 0 → Type}
    (c : (i : Fin 0) → S → m (Option (α i × S))) (s : S) :
    FORS.Concrete.sequenceThread c s = pure (some fun i ↦ Fin.elim0 i) := rfl

/-- The statement's layer signatures as the model's. -/
def toModelLayers (layers : (layer : Layer) → LayerSignature layer) :
    (lay : FORS.Layer) → FORS.LayerSignature lay :=
  fun lay ↦ toModelLayer lay (layers (toLayer lay))

theorem simulateQ_signLayers (key : FORS.Crate.ExpandedKey) (top : List (List FORS.Digest))
    (index : FORS.Index) (forsKey : FORS.Digest) :
    simulateQ τ (FORS.Concrete.sequenceThread
      (fun lay below ↦ FORS.Crate2.signLayer key top index lay below) forsKey) = (do
      let some (bottom, bottomRoot) ← KeyGenerationAndSigning.signLayer queryPermutation
          (toExpandedKey key) top index 0 forsKey | return none
      let some (middle, middleRoot) ← KeyGenerationAndSigning.signLayer queryPermutation
          (toExpandedKey key) top index 1 bottomRoot | return none
      let some (topSignature, _) ← KeyGenerationAndSigning.signLayer queryPermutation
          (toExpandedKey key) top index 2 middleRoot | return none
      return some (toModelLayers
        (KeyGenerationAndSigning.layerSignatures bottom middle topSignature))) := by
  rw [sequenceThread_succ, sim2_signLayer_bind]
  refine bind_eq_of rfl fun r ↦ ?_
  rcases r with _ | ⟨bottom, bottomRoot⟩
  · exact sim2_pure _
  simp only [Option.map_some, Prod.map]
  rw [sequenceThread_succ, bind_assoc, sim2_signLayer_bind]
  refine bind_eq_of rfl fun r ↦ ?_
  rcases r with _ | ⟨middle, middleRoot⟩
  · simp only [Option.map_none, pure_bind, sim2_pure]
  simp only [Option.map_some, Prod.map]
  rw [sequenceThread_succ]
  simp only [bind_assoc]
  rw [sim2_signLayer_bind]
  refine bind_eq_of rfl fun r ↦ ?_
  rcases r with _ | ⟨topSignature, topRoot⟩
  · simp only [Option.map_none, pure_bind, sim2_pure]
  simp only [Option.map_some, Prod.map, sequenceThread_zero, pure_bind, sim2_pure]
  congr 2
  funext lay
  fin_cases lay <;> rfl

theorem simulateQ_signWithExpandedKey (key : FORS.Crate.ExpandedKey) (message : FORS.Message) :
    simulateQ τ (FORS.Crate2.signWithExpandedKey key message) =
      Option.map toModelSignature <$>
        KeyGenerationAndSigning.signWithExpandedKey queryPermutation (toExpandedKey key)
          message := by
  simp only [FORS.Crate2.signWithExpandedKey, KeyGenerationAndSigning.signWithExpandedKey,
    sim2_bind, map_bind]
  rw [simulateQ_keygenInternal]
  refine (bind_map_left _ _ _).trans (bind_eq_of rfl fun keys ↦ ?_)
  obtain ⟨publicKey, top⟩ := keys
  simp only [Prod.map, id]
  rw [simulateQ_prfMessage]
  refine bind_eq_of rfl fun randomizer ↦ ?_
  simp only [simulateQ_liftH, FORS.Concrete.messageDigest, Verification.messageDigest, bind_assoc,
    pure_bind, sim_bind, Model.simulateQ_sequenceFin, simulateQ_messageDigestCall]
  refine bind_eq_of rfl fun outputs ↦ ?_
  have hindex : FORS.Concrete.digestIndex (FORS.truncateMessageDigest outputs) =
      digestIndex (truncateMessageDigest outputs) := digestIndex_eq outputs
  have hleaves : FORS.Concrete.digestLeaves (FORS.truncateMessageDigest outputs) =
      digestForsLeaves (truncateMessageDigest outputs) := digestLeaves_eq outputs
  simp only [sim_pure, pure_bind]
  rw [simulateQ_forsOpen]
  refine (bind_map_left _ _ _).trans ?_
  rw [← hindex, ← hleaves]
  refine bind_eq_of rfl fun fors ↦ ?_
  obtain ⟨forsKey, opening⟩ := fors
  revert forsKey top
  intro (top : List (List FORS.Digest)) (forsKey : FORS.Digest)
  simp only [Prod.map, id]
  rw [simulateQ_signLayers]
  simp only [bind_assoc]
  refine bind_eq_of rfl fun r ↦ ?_
  rcases r with _ | ⟨bottom, bottomRoot⟩
  · simp only [pure_bind, sim2_pure, map_pure, Option.map_none]
  simp only [bind_assoc, map_bind]
  refine bind_eq_of rfl fun r ↦ ?_
  rcases r with _ | ⟨middle, middleRoot⟩
  · simp only [pure_bind, sim2_pure, map_pure, Option.map_none]
  simp only [bind_assoc, map_bind]
  refine bind_eq_of rfl fun r ↦ ?_
  rcases r with _ | ⟨topSignature, topRoot⟩
  · simp only [pure_bind, sim2_pure, map_pure, Option.map_none]
  simp only [pure_bind, sim2_pure, map_pure, Option.map_some]
  rfl

/-- **Signing**: the crate's, as FORS's two-hash copy writes it, is the statement's. -/
theorem simulateQ_sign (seed : FORS.MasterSeed) (message : FORS.Message) :
    simulateQ τ (FORS.Crate2.sign seed message) =
      Option.map toModelSignature <$>
        KeyGenerationAndSigning.signFields queryPermutation ⟨seed⟩ message := by
  simp only [FORS.Crate2.sign, KeyGenerationAndSigning.signFields, sim2_bind, simulateQ_expandKey,
    map_bind]
  exact (bind_map_left _ _ _).trans (bind_eq_of rfl fun key ↦
    simulateQ_signWithExpandedKey (ofExpandedKey key) message)

end Sphincs.CrateSim

namespace Sphincs.Model

open HashSig HashSig.OverPermutation Common Common.SufCma
open FORS.Crate2 (xofReading keccakEquiv)

attribute [local instance] params

/-- **The crate's key generation** (`key_gen`, FORS's two-hash copy `FORS.Crate2.keygen`), its
hashes computed over `π`, is the statement's, beside the secret key, through the maps of public and
secret keys. -/
theorem simulateQ_crateKeygen (seed : FORS.MasterSeed) :
    (fun keys ↦ (ofModelPublicKeyBytes keys.1, SecretKey.mk keys.2)) <$>
      simulateQ (Common.TwoHash.twoHashOverPermutation keccakEquiv xofReading.len xofReading.rd)
        (FORS.Crate2.keygen seed) =
    (·, ⟨seed⟩) <$> KeyGenerationAndSigning.keygen queryPermutation ⟨seed⟩ := by
  simp only [FORS.Crate2.keygen, KeyGenerationAndSigning.keygen, CrateSim.sim2_bind,
    CrateSim.sim2_pure, CrateSim.simulateQ_expandKey, bind_map_left, map_bind,
    CrateSim.simulateQ_keygenInternal, CrateSim.toExpandedKey_ofExpandedKey]
  refine bind_congr fun key ↦ ?_
  refine (map_bind _ _ _).trans ((bind_map_left _ _ _).trans ?_)
  exact bind_congr fun keys ↦ map_pure _ _

/-- **The crate's signer** (`sign`, FORS's two-hash copy `FORS.Crate2.sign`), its hashes computed
over `π`, is the statement's, through the map to the statement's signature fields. -/
theorem simulateQ_crateSign (seed : FORS.MasterSeed) (message : FORS.Message) :
    Option.map ofModelSignature <$>
      simulateQ (Common.TwoHash.twoHashOverPermutation keccakEquiv xofReading.len xofReading.rd)
        (FORS.Crate2.sign seed message) =
    KeyGenerationAndSigning.signFields queryPermutation ⟨seed⟩ message := by
  rw [CrateSim.simulateQ_sign, Functor.map_map]
  refine (congrArg (· <$> _) (funext fun signature ↦ ?_)).trans (id_map _)
  rcases signature with _ | signature
  · rfl
  · exact congrArg some (signatureEquiv.right_inv signature)

end Sphincs.Model
