module

public import FORS.LazyRun.PreparedEncodings
public import FORS.Scheme.Crate2

/-!
# The crate with SHAKE256 secrets makes short queries only

Every Keccak-256 input of the crate's two-hash key generation, signer and verifier
(`FORS.Crate2`) has at most `Short.bound = 1336` bytes (`Security.Short.IsShort`), as the one-hash
crate's (`FORS.Crate.Only.keygen`), and every SHAKE256 input has `72` bytes
(`keyDerivationInput_length`, `otsInput`, `forsInput`): `Only2.keygen`, `Only2.sign`,
`Only2.verify`.
-/

@[expose] public section

open OracleComp OracleSpec

namespace FORS.Crate2

variable [Params]

open Concrete Security Security.Short

attribute [local irreducible] digestAttemptLimit encodingAttemptLimit

/-- A long query of the two hashes: Keccak-256 of more than `Short.bound` bytes, SHAKE256 of other
than `72` bytes. -/
def Long2 : Spec2.Domain → Prop
  | .inl x => ¬IsShort x
  | .inr (x, _) => x.length ≠ 72

instance : DecidablePred Long2
  | .inl x => inferInstanceAs (Decidable ¬IsShort x)
  | .inr (x, _) => inferInstanceAs (Decidable (x.length ≠ 72))

/-- Every query of the computation is short. -/
def Only2 {α : Type} (oa : OracleComp Spec2 α) : Prop := oa.IsQueryBoundP Long2 0

theorem Only2.pure' {α : Type} (value : α) : Only2 (pure value : OracleComp Spec2 α) := trivial

theorem Only2.bind {α β : Type} {oa : OracleComp Spec2 α} {next : α → OracleComp Spec2 β}
    (h : Only2 oa) (hnext : ∀ value, Only2 (next value)) : Only2 (oa >>= next) := by
  have := isQueryBoundP_bind (n := 0) (m := 0) h (fun value _ => hnext value)
  simpa [Only2] using this

theorem Only2.map {α β : Type} {oa : OracleComp Spec2 α} (g : α → β) (h : Only2 oa) :
    Only2 (g <$> oa) := by
  rw [map_eq_bind_pure_comp]
  exact Only2.bind h fun _ => Only2.pure' _

theorem Only2.liftH {α : Type} {computation : OracleComp HashSpec α} (h : Short.Only computation) :
    Only2 (liftH computation) := by
  induction computation using OracleComp.inductionOn with
  | pure a =>
      simp only [FORS.Crate2.liftH, simulateQ_pure]
      exact Only2.pure' a
  | query_bind t k ih =>
      rw [Short.Only, isQueryBoundP_query_bind_iff] at h
      have hs : IsShort t := by
        rcases h.1 with h1 | h1
        · exact not_not.mp h1
        · omega
      have hk : ∀ u, Short.Only (k u) := fun u => by
        have := h.2 u
        rwa [ite_eq_right (not_not.mpr hs)] at this
      unfold FORS.Crate2.liftH
      rw [simulateQ_query_bind]
      show (liftM ((Spec2).query (.inl t)) >>= fun u => FORS.Crate2.liftH (k u)).IsQueryBoundP
        Long2 0
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl fun hlong => hlong hs, fun u => ?_⟩
      rw [ite_eq_right fun hlong => hlong hs]
      exact ih u (hk u)

theorem Only2.xofBytes {input : HashInput} (h : input.length = 72) (k : XofKind) :
    Only2 (FORS.Crate2.xofBytes input k) := by
  refine Only2.map _ ?_
  show (liftM ((Spec2).query (.inr (input, k))) : OracleComp Spec2 XofAnswer).IsQueryBoundP Long2 0
  rw [isQueryBoundP_query_iff]
  exact fun hlong => absurd h hlong

theorem Only2.mapM {α β : Type} (φ : α → OracleComp Spec2 β) (h : ∀ a, Only2 (φ a)) :
    ∀ l : List α, Only2 (l.mapM φ)
  | [] => Only2.pure' _
  | a :: l => by
      rw [List.mapM_cons]
      exact Only2.bind (h a) fun _ => Only2.bind (Only2.mapM φ h l) fun _ => Only2.pure' _

theorem Only2.sequenceFin {α : Type} {n : Nat} (computation : Fin n → OracleComp Spec2 α)
    (h : ∀ i, Only2 (computation i)) : Only2 (Concrete.sequenceFin computation) := by
  induction n with
  | zero => exact Only2.pure' _
  | succ n ih =>
      rw [Concrete.sequenceFin]
      exact Only2.bind (h 0) fun _ => Only2.bind (ih _ fun i => h i.succ) fun _ => Only2.pure' _

theorem Only2.sequenceThread {σ : Type} : ∀ {n : Nat} {α : Fin n → Type}
    {computation : (i : Fin n) → σ → OracleComp Spec2 (Option (α i × σ))},
    (∀ i state, Only2 (computation i state)) → ∀ state, Only2 (sequenceThread computation state)
  | 0, _, _, _, _ => Only2.pure' _
  | _ + 1, α, computation, h, state => by
      unfold FORS.Concrete.sequenceThread
      refine Only2.bind (h (Fin.last _) state) fun last => ?_
      rcases last with _ | ⟨last, next⟩
      · exact Only2.pure' _
      · refine Only2.bind (Only2.sequenceThread (α := fun i => α i.castSucc)
          (fun i => h i.castSucc) next) fun init => ?_
        rcases init with _ | init <;> exact Only2.pure' _

theorem keyDerivationInput_length (seed : MasterSeed) : (keyDerivationInput seed).length = 72 := by
  simp [keyDerivationInput, seedTag, adrsBytes_length]

theorem Only2.otsSecrets (key : Crate.ExpandedKey) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) : Only2 (FORS.Crate2.otsSecrets key lay tree leaf) :=
  Only2.map _ (Only2.xofBytes (keygenHashInput_length _ _ _) _)

theorem Only2.forsSecrets (key : Crate.ExpandedKey) (index : Index) (κ : FTree) :
    Only2 (FORS.Crate2.forsSecrets key index κ) :=
  Only2.map _ (Only2.xofBytes (keygenHashInput_length _ _ _) _)

theorem Only2.otsPublicLeaf (key : Crate.ExpandedKey) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) : Only2 (FORS.Crate2.otsPublicLeaf key lay tree leaf) :=
  Only2.bind (Only2.otsSecrets _ _ _ _) fun _ =>
    Only2.bind (Only2.sequenceFin _ fun _ => Only2.liftH (Short.Only.chainWalk _ _ _ _ _ _ _ _))
      fun _ => Only2.liftH (Short.Only.leafHash _ _ _ _ _)

theorem Only2.otsSignFrom (key : Crate.ExpandedKey) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : Digest) :
    ∀ attempts counter, Only2 (FORS.Crate2.otsSignFrom key lay tree leaf message attempts counter)
  | 0, _ => Only2.pure' _
  | attempts + 1, counter => by
      rw [FORS.Crate2.otsSignFrom]
      refine Only2.bind (Only2.liftH (Short.Only.encode _ _ _ _ _ (shortMessage_root _) _))
        fun result => ?_
      rcases result with _ | encoding
      · exact Only2.otsSignFrom key lay tree leaf message attempts (counter + 1)
      · exact Only2.bind (Only2.otsSecrets _ _ _ _) fun _ =>
          Only2.bind (Only2.sequenceFin _ fun _ => Only2.liftH (Short.Only.chainWalk _ _ _ _ _ _ _ _))
            fun _ => Only2.pure' _

theorem Only2.treeLevels (key : Crate.ExpandedKey) (lay : Layer) (tree : TreeIndex) :
    Only2 (FORS.Crate2.treeLevels key lay tree) :=
  Only2.bind (Only2.mapM _ (fun _ => Only2.otsPublicLeaf _ _ _ _) _) fun _ =>
    Only2.liftH (Crate.Only.merkleLevelsFrom _ (fun _ _ _ _ => Short.Only.tweakableHash _ _ _
      (by rw [nodePayload_length]; omega)) _ _ _)

theorem Only2.forsTreeOpen (key : Crate.ExpandedKey) (index : Index) (κ : FTree) (leaf : FLeaf) :
    Only2 (FORS.Crate2.forsTreeOpen key index κ leaf) := by
  refine Only2.bind (Only2.forsSecrets _ _ _) fun _ =>
    Only2.bind (Only2.mapM _ (fun _ => Only2.liftH (Short.Only.forsLeafHash _ _ _ _ _)) _) fun _ =>
      Only2.bind (Only2.liftH (Crate.Only.merkleLevelsFrom _ (fun _ _ _ _ => ?_) _ _ _))
        fun _ => Only2.pure' _
  unfold Crate.forsNodeHash
  split
  · exact Short.Only.tweakableHash _ _ _ (by rw [nodePayload_length]; omega)
  · exact Short.Only.pure' _

theorem Only2.forsOpen (key : Crate.ExpandedKey) (index : Index) (leaves : FTree → FLeaf) :
    Only2 (FORS.Crate2.forsOpen key index leaves) :=
  Only2.bind (Only2.sequenceFin _ fun _ => Only2.forsTreeOpen _ _ _ _) fun _ =>
    Only2.bind (Only2.liftH (Short.Only.forsPublicKey _ _ _)) fun _ => Only2.pure' _

theorem Only2.expandKey (seed : MasterSeed) : Only2 (FORS.Crate2.expandKey seed) :=
  Only2.map _ (Only2.xofBytes (keyDerivationInput_length seed) _)

theorem Only2.keygenInternal (key : Crate.ExpandedKey) :
    Only2 (FORS.Crate2.keygenInternal key) :=
  Only2.bind (Only2.treeLevels _ _ _) fun _ => Only2.pure' _

/-- **Key generation's queries are short.** -/
theorem Only2.keygen (seed : MasterSeed) : Only2 (FORS.Crate2.keygen seed) :=
  Only2.bind (Only2.expandKey seed) fun _ => Only2.bind (Only2.keygenInternal _) fun _ => Only2.pure' _

theorem Only2.signLayer (key : Crate.ExpandedKey) (top : List (List Digest)) (index : Index)
    (lay : Layer) (message : Digest) : Only2 (FORS.Crate2.signLayer key top index lay message) := by
  unfold FORS.Crate2.signLayer FORS.Crate2.otsSign
  refine Only2.bind (Only2.otsSignFrom _ _ _ _ _ _ _) fun result => ?_
  rcases result with _ | ⟨counter, values⟩
  · exact Only2.pure' _
  · dsimp only
    split
    · exact Only2.bind (Only2.pure' _) fun _ => Only2.pure' _
    · exact Only2.bind (Only2.treeLevels _ _ _) fun _ => Only2.pure' _

/-- **The signer's queries are short.** -/
theorem Only2.sign (seed : MasterSeed) (message : Message) : Only2 (FORS.Crate2.sign seed message) := by
  unfold FORS.Crate2.sign FORS.Crate2.signWithExpandedKey
  refine Only2.bind (Only2.expandKey seed) fun key => ?_
  refine Only2.bind (Only2.keygenInternal key) fun pair => ?_
  refine Only2.bind (Only2.liftH (Crate.Only.prfMessage _ _ _)) fun _ => ?_
  refine Only2.bind (Only2.liftH (Short.Only.messageDigest _ _ _ _)) fun digest => ?_
  refine Only2.bind (Only2.forsOpen _ _ _) fun _ => ?_
  refine Only2.bind (Only2.sequenceThread
    (fun i state => Only2.signLayer key pair.2 (digestIndex digest) i state) _) fun layers => ?_
  rcases layers with _ | layers <;> exact Only2.pure' _

/-- **The verifier's queries are short.** -/
theorem Only2.verify (publicKey : PublicKey) (forgery : Forgery) :
    Only2 (scheme.verify publicKey forgery) :=
  Only2.liftH (Short.Only.verify _ _ _)

end FORS.Crate2

end
