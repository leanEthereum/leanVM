module

public import XmssSecurity.Proof.ChainSampling
public import XmssSecurity.Proof.TableHashGame
import Common.SequenceFin
import Common.Codec
import XmssSecurity.SigningFailure.Window

/-!
# Honest operations with installed chain replies

Chain edges return their installed full hash outputs. All other physical hash queries go
to the shared backing oracle. Key generation can use the supplied endpoints, and signing
can read the selected openings. Both still perform the concrete message and tree hashes.
-/

public section
namespace LeanXmss.ProgrammedChains
open HashSig HashSig.OverPermutation Verification DerivationTable VerifierWitness OracleSpec OracleComp

abbrev Position := LeafIndex × ChainIndex × ChainStep
abbrev Ends := LeafIndex → ChainIndex → Digest

/-- The value at a codeword digit, including the public endpoint at digit three. -/
@[expose] def opening (u : Position → Digest) (ends : Ends) (k : LeafIndex) (i : ChainIndex)
    (depth : Fin 4) : Digest :=
  if h : depth.val < 3 then u (k,i,⟨_,h⟩) else ends k i

private def key (p : PublicParameter) (u : Position → Digest) (j : Position) : HashInput :=
  chainInput p j.1 j.2.1 j.2.2 (u j)

private theorem uniqueKey (p : PublicParameter) (u : Position → Digest) : Function.Injective (key p u) := by
  rintro ⟨k,i,s⟩ ⟨l,j,t⟩ eq
  obtain ⟨rfl,rfl,rfl,_⟩ := chainInput_inj p eq
  rfl

private def next (u : Position → Digest) (ends : Ends) (a : Position) : Digest :=
  opening u ends a.1 a.2.1 a.2.2.succ

/-- Interpret honest chain addresses from an installed table while forwarding all misses.
Forwarding preserves caching and the full raw replies supplied by the backing oracle. -/
noncomputable def installed (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) : QueryImpl HashSpec (OracleComp HashSpec) := fun x ↦
  match Function.partialInv (key p u) x with
  | some j => pure (SigningFailure.splitOutput.symm (next u ends j,high j))
  | none => oracleHashWithHash x

/-- A query missing all installed inputs goes to the same backing oracle as any other
ordinary hash query. Repeated guesses therefore receive the cached raw answer. -/
theorem installed_miss (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (x : HashInput)
    (miss : ∀ a : Position, chainInput p a.1 a.2.1 a.2.2 (u a) ≠ x) :
    installed p u ends high x = oracleHashWithHash x := by
  have none : ¬ ∃ a, key p u a = x := fun ⟨a,h⟩ ↦ miss a h
  simp [installed, Function.partialInv, none]

/-- At a chain address a wrong predecessor misses every installed chain in the tree. -/
theorem wrong_predecessor (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (k : LeafIndex) (i : ChainIndex) (s : ChainStep)
    (v : Digest) (wrong : u (k,i,s) ≠ v) :
    installed p u ends high (chainInput p k i s v) = oracleHashWithHash (chainInput p k i s v) := by
  apply installed_miss
  rintro ⟨l,j,t⟩ eq
  obtain ⟨rfl,rfl,rfl,hit⟩ := chainInput_inj p eq
  exact wrong hit

/-- Full raw answer on an installed edge, including the high bits omitted by the signer. -/
theorem installed_hit (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (a : Position) :
    installed p u ends high (chainInput p a.1 a.2.1 a.2.2 (u a)) =
      pure (high a ++ opening u ends a.1 a.2.1 a.2.2.succ) := by
  change installed p u ends high (key p u a) = _
  simp only [installed, Function.partialInv_left (uniqueKey p u)]
  rfl

private theorem step (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (k : LeafIndex) (i : ChainIndex) (s : ChainStep) :
    simulateQ (installed p u ends high)
        (tweakableHashWithHash p (.chain k s) (chainPayload i (u (k,i,s)))) =
      pure (next u ends (k,i,s)) := by
  unfold tweakableHashWithHash thWithHash oracleHashWithHash
  rw [simulateQ_bind, simulateQ_HasQuery_query]
  change (installed p u ends high (key p u (k,i,s)) >>= _) = _
  simp only [installed, Function.partialInv_left (uniqueKey p u), pure_bind, simulateQ_pure]
  exact congrArg pure (congrArg Prod.fst (SigningFailure.splitOutput.apply_symm_apply _))

/-- Evaluating a concrete signing chain from its start reads out the value at its digit. -/
theorem chain_opening (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (k : LeafIndex) (i : ChainIndex) (d : Fin 4) :
    simulateQ (installed p u ends high) (chainWalkWithHash p k i 0 d.val (u (k,i,⟨0,by decide⟩))) =
      pure (opening u ends k i d) := by
  have go (n : Nat) (h : n < 4) :
      simulateQ (installed p u ends high) (chainWalkWithHash p k i 0 n (u (k,i,⟨0,by decide⟩))) =
        pure (opening u ends k i ⟨n,h⟩) := by
    induction n with
    | zero => exact simulateQ_pure ..
    | succ n ih =>
      have lt : n < 3 := by omega
      change simulateQ _ (walkChain _ 0 n _ >>= _) = _
      rw [simulateQ_bind]
      change (simulateQ _ (chainWalkWithHash p k i 0 n _) >>= _) = _
      rw [ih (by omega), pure_bind]
      simp only [Nat.zero_add, show n < chainLength - 1 from lt, dite_true]
      rw [show opening u ends k i ⟨n, by omega⟩ = u (k,i,⟨n,lt⟩) by simp [opening, lt]]
      exact step p u ends high k i ⟨n,lt⟩
  exact go d.val d.isLt

/-- The tag in an addressed hash separates each ordinary signer hash from every
physical chain predecessor, independently of its payload. -/
theorem chainInput_ne_other_domain (p : PublicParameter) (k : LeafIndex) (i : ChainIndex)
    (s : ChainStep) (v : Digest) (dom : HashDomain) (xs : HashInput)
    (outside : (hashDomainFields dom).tag ≠ 1) :
    chainInput p k i s v ≠ thInput p (hashDomainFields dom) xs := by
  intro eq
  simp only [chainInput, thInput, List.append_assoc, List.append_cancel_left_eq] at eq
  have addr := (List.append_inj eq (by simp [addressBytes, littleEndianBytes])).1
  simp only [addressBytes, List.append_cancel_right_eq] at addr
  have byte := (List.append_inj addr (by simp [littleEndianBytes])).2
  have tag := congrArg (fun b ↦ (ofLittleEndianBytes 1 b).extractLsb' 0 5) byte
  have low (s : BitVec 3) (t : BitVec 5) : (s ++ t).extractLsb' 0 5 = t := by
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    simp
  simp only [ofLittleEndianBytes_littleEndianBytes, low] at tag
  exact outside tag.symm

private theorem ordinary (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (dom : HashDomain) (xs : HashInput)
    (outside : (hashDomainFields dom).tag ≠ 1) :
    simulateQ (installed p u ends high) (tweakableHashWithHash p dom xs) =
      (tweakableHashWithHash p dom xs : OracleComp HashSpec Digest) := by
  have miss : ¬ ∃ pos, key p u pos = thInput p (hashDomainFields dom) xs := by
    rintro ⟨⟨k,i,s⟩, eq⟩
    exact chainInput_ne_other_domain p k i s _ dom xs outside eq
  unfold tweakableHashWithHash thWithHash oracleHashWithHash
  rw [simulateQ_bind, simulateQ_HasQuery_query]
  simp only [installed, Function.partialInv, miss, dite_false, simulateQ_pure]
  rfl

private theorem seqPure {α : Type} {n : Nat} (f : Fin n → α) :
    sequenceFin (fun i ↦ pure (f i) : Fin n → OracleComp HashSpec α) = pure f := by
  induction n with
  | zero => exact congrArg pure (Subsingleton.elim (fun i : Fin 0 ↦ i.elim0) f)
  | succ n ih =>
    rw [Common.sequenceFin_succ, pure_bind, ih, pure_bind]
    congr 1
    funext i
    cases i using Fin.cases <;> rfl

/-- The Merkle computation with the prescribed endpoints, using the ordinary leaf and
node hash calls in their original order. -/
def endpointTree (p : PublicParameter) (ends : Ends) : Nat → Nat → OracleComp HashSpec Digest :=
  buildTreeWith nodePayload
    (fun j ↦
      let k : LeafIndex := ⟨j % lifetime, Nat.mod_lt _ (by decide)⟩
      leafHashWithHash p k (ends k))
    (fun l j ↦ tweakableHashWithHash p (.node (l+1) j))

/-- The table supplying the real scheme's parameter, chain starts and randomizer bases. -/
@[expose] def derivations (p : PublicParameter) (u : Position → Digest) (bases : LeafIndex → Message → Randomizer) :
    Values := ⟨p, fun k i ↦ u (k,i,⟨0,by decide⟩), bases⟩

/-- Every subtree computed by key generation or the path builder uses only the endpoints
in the installed experiment. Its remaining hash queries still use the backing oracle. -/
theorem tree_eq (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (h j : Nat) :
    simulateQ (installed p u ends high) (hashTree (derivations p u bases) h j) =
      endpointTree p ends h j := by
  unfold hashTree endpointTree
  rw [simulateQ_buildTree]
  have leaf (k : LeafIndex) :
      simulateQ (installed p u ends high) (do
        let e ← sequenceFin fun i ↦ chainWalkWithHash p k i 0 3 (u (k,i,⟨0,by decide⟩))
        leafHashWithHash p k e) = leafHashWithHash p k (ends k) := by
    rw [simulateQ_bind, simulateQ_sequenceFin]
    have edges : (fun i ↦ simulateQ (installed p u ends high)
        (chainWalkWithHash p k i 0 3 (u (k,i,⟨0,by decide⟩)))) =
        (fun i ↦ pure (ends k i)) := funext fun i ↦ chain_opening p u ends high k i (3 : Fin 4)
    rw [edges]
    rw [seqPure, pure_bind]
    exact ordinary _ _ _ _ _ _ (by decide : (2 : BitVec 5) ≠ 1)
  have node (l j : Nat) (xs : HashInput) := ordinary p u ends high (.node (l+1) j) xs (by decide : (3 : BitVec 5) ≠ 1)
  simp only [derivations, leaf, node]

/-- The real key generator over installed chain edges returns the endpoint-only root and
performs precisely its leaf and node hash calls. -/
theorem keygen_eq (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) :
    simulateQ (installed p u ends high) ((hashScheme (derivations p u bases)).keygen ()) =
      (do let root ← endpointTree p ends logLifetime 0
          return (PublicKeyFields.toPublicKey ⟨root,p⟩, ())) := by
  rw [hashScheme_keygen_apply, simulateQ_bind, tree_eq]
  rfl

attribute [local irreducible] KeyGenerationAndSigning.searchRandomizers Codeword.decode randomizerAttemptLimit

/-- The signing search uses the ordinary message oracle. Successful replies disclose the
selected digit on each chain and use the endpoint tree for every authentication sibling. -/
def signFromOpenings (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (bases : LeafIndex → Message → Randomizer) (r : SigningRequest) :
    OracleComp HashSpec (Option Signature) := do
  let k := r.leafIndex
  let some (rho,d) ← KeyGenerationAndSigning.searchRandomizers (fun x ↦
    Codeword.decode <$> messageDigestWithHash p k r.message x) (bases k r.message) randomizerAttemptLimit 0
    | return none
  let path ← sequenceFin fun i : Fin logLifetime ↦ endpointTree p ends i.val ((k.val / 2^i.val) ^^^ 1)
  return some (SignatureFields.toSignature ⟨k,rho,fun i ↦ opening u ends k i (d i),path⟩)

/-- The result of signing's ordinary hash work: selected randomizer and digits, and
the path of sibling hashes. Failure supplies no openings. -/
def signingData (p : PublicParameter) (ends : Ends) (bases : LeafIndex → Message → Randomizer)
    (r : SigningRequest) : OracleComp HashSpec (Option (Randomizer × Encoding × (Fin logLifetime → Digest))) := do
  let k := r.leafIndex
  let some (rho,d) ← KeyGenerationAndSigning.searchRandomizers (fun x ↦
    Codeword.decode <$> messageDigestWithHash p k r.message x) (bases k r.message) randomizerAttemptLimit 0
    | return none
  let path ← sequenceFin fun i : Fin logLifetime ↦ endpointTree p ends i.val ((k.val / 2^i.val) ^^^ 1)
  return some (rho,d,path)

/-- Only the encoding selected by the ordinary hash computation determines which
chain openings enter the returned signature. -/
theorem signFromOpenings_data (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (bases : LeafIndex → Message → Randomizer) (r : SigningRequest) :
    signFromOpenings p u ends bases r =
      (fun data ↦ data.map fun (rho,d,path) ↦ SignatureFields.toSignature
        ⟨r.leafIndex,rho,fun i ↦ opening u ends r.leafIndex i (d i),path⟩)
        <$> signingData p ends bases r := by
  unfold signFromOpenings signingData
  rw [map_bind]
  apply bind_congr
  rintro (_ | ⟨rho,d⟩) <;> simp

/-- Equality as hash-oracle programs: chain-prefix reads by the honest signer consume
no external queries, including when the search fails or an earlier request primed the
message-hash cache. -/
theorem signing_eq (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (bases : LeafIndex → Message → Randomizer) (r : SigningRequest) :
    simulateQ (installed p u ends high) ((hashScheme (derivations p u bases)).sign () r) =
      signFromOpenings p u ends bases r := by
  let impl := installed p u ends high
  have msg (x : Randomizer) :
      simulateQ impl (messageDigestWithHash p r.leafIndex r.message x) =
        (messageDigestWithHash p r.leafIndex r.message x : OracleComp HashSpec Digest) :=
    ordinary p u ends high (.message _) _ (by decide : (12 : BitVec 5) ≠ 1)
  rw [hashScheme_sign_apply, simulateQ_bind, KeyGenerationAndSigning.searchRandomizers_natural
    (fun z ↦ simulateQ (installed p u ends high) z)
    (fun _ ↦ simulateQ_pure ..) (fun _ _ ↦ simulateQ_bind ..)]
  unfold signFromOpenings
  simp only [derivations, simulateQ_map]
  change (KeyGenerationAndSigning.searchRandomizers (fun x ↦ Codeword.decode <$> simulateQ impl
    (messageDigestWithHash p r.leafIndex r.message x)) _ _ _ >>= _) = _
  simp_rw [msg]
  apply bind_congr
  intro opt
  rcases opt with _ | ⟨rho,d⟩
  · rfl
  · simp only [simulateQ_bind, simulateQ_sequenceFin, simulateQ_pure]
    have edges := funext (fun i ↦ chain_opening p u ends high r.leafIndex i (d i))
    rw [edges, seqPure, pure_bind]
    have paths := funext (fun i : Fin logLifetime ↦ tree_eq p u ends high bases i.val ((r.leafIndex.val / 2^i.val) ^^^ 1))
    simp only [derivations] at paths
    rw [paths]

end LeanXmss.ProgrammedChains
end
