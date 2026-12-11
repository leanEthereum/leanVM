module

public import XmssSecurity.PrunedOracle
import all XmssSecurity.PrunedOracle
import all XmssSecurity.Proof.PackedSetupCache
import all XmssSecurity.Proof.OpeningRead
import all XmssSecurity.Proof.VerifierWitness

/-! # Out-of-range verification after the pruned Merkle tree has been hashed

Chain starts and surrogate digests are parameters. Key setup and verification use the
same lazy hash oracle. Conditioning on setup fixes all reference values without charging
the caller for any hash performed to construct the root.
-/

public section
namespace LeanXmss.Pruned
open HashSig HashSig.OverPermutation Verification VerifierWitness OracleComp OracleSpec Common
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

private def digestQuery (x : HashInput) : OracleComp HashSpec Digest := do
  return (← HashSpec.query x).extractLsb' 0 144

private def openings (p : PublicParameter) (starts : LeafIndex → ChainIndex → Digest)
    (k : LeafIndex) (steps : ChainIndex → Nat) : OracleComp HashSpec (ChainIndex → Digest) :=
  sequenceFin fun i => chainWalkWithHash p k i 0 (steps i) (starts k i)

private theorem openings_eq (π : LeanVM.Semantics.KeccakState → LeanVM.Semantics.KeccakState)
    (p : PublicParameter) (starts : LeafIndex → ChainIndex → Digest) (k : LeafIndex)
    (steps : ChainIndex → Nat) :
    simulateQ (r := Id) (fun x => keccakHash (m := Id) π x) (openings p starts k steps) =
    sequenceFin (m := Id) (fun i => chainWalk (m := Id) π p k i 0 (steps i) (starts k i)) := by
  let h : Hash := fun x => keccakHash (m := Id) π x
  change simulateQ h (sequenceFin _) = _
  rw [sequenceFin_natural (fun z ↦ simulateQ h z)
    (fun _ ↦ simulateQ_pure ..) (fun _ _ ↦ simulateQ_bind ..)]
  apply congrArg (sequenceFin (m := Id))
  funext i
  exact eval_walk ..

private theorem openings_free (r : LeafRange) (p : PublicParameter) (nodes : NodeTable)
    (starts : LeafIndex → ChainIndex → Digest) (k : LeafIndex) (steps : ChainIndex → Nat) :
    QueryCostAtMost (openings p starts k steps) (fun x => pathFee r p nodes (.inr x)) 0 := by
  classical
  unfold openings
  apply (sequenceFin_cost 0 _ _).mono (by simp)
  intro i
  unfold chainWalkWithHash
  apply (walkChain_cost _ 0 _ _ _ _).mono (by simp)
  intro s v
  have zero : pathFee r p nodes (.inr (chainInput p k i s v)) = 0 := by
    apply ite_eq_right
    rintro ⟨site,loc,active⟩
    cases structuralSite_unique loc (chain_atSite p k i s v)
    exact active
  exact ((isWeightBound_query (spec := HashSpec) _ _).bind (b := 0)
    (fun _ => isWeightBound_pure _ _ 0)).mono zero.le

private theorem zero_of_read {α : Type} (h : Hash) (prog : OracleComp HashSpec α)
    (weight : HashInput → Nat) (free : QueryCostAtMost prog weight 0) (x : HashInput)
    (seen : Read h x prog) : weight x = 0 := by
  induction prog using OracleComp.inductionOn with
  | pure => simp [Read] at seen
  | query_bind t k ih =>
    obtain ⟨room,tail⟩ := (isWeightBound_query_bind_iff ..).mp free
    rw [Read,tableQueryLog_query_bind,List.mem_cons] at seen
    obtain head | rest := seen
    · have eq : x = t := congrArg Sigma.fst head
      exact eq ▸ Nat.eq_zero_of_le_zero room
    · exact ih (h t) (by simpa only [Nat.zero_sub] using tail (h t)) rest

/-- Hash the real leaves and parents of the interval. Missing subtrees use their
supplied digest. A reachable real leaf uses the packed hash of its 72 endpoints. -/
def setupNode (r : LeafRange) (p : PublicParameter) (starts : LeafIndex → ChainIndex → Digest)
    (missing : NodeTable) : Nat → Nat → OracleComp HashSpec Digest
  | 0, j => if IsReal r.first r.last 0 j then
      let k : LeafIndex := ⟨j % lifetime, Nat.mod_lt _ (by decide)⟩
      do
        let ends ← openings p starts k (fun _ => chainLength-1)
        digestQuery (leafInput p k ends)
    else pure (missing 0 j)
  | l+1, j => if IsReal r.first r.last (l+1) j then do
      let left ← setupNode r p starts missing l (2*j)
      let right ← setupNode r p starts missing l (2*j+1)
      digestQuery (thInput p (hashDomainFields (.node (l+1) j)) (nodePayload left right))
    else pure (missing (l+1) j)

/-- Specializing the chain-start and surrogate tables and the hash to one concrete permutation
reconstructs the byte specification's range tree at every height and index. -/
theorem setupNode_eq_prunedNode (π : LeanVM.Semantics.KeccakState → LeanVM.Semantics.KeccakState)
    (sk : SecretKey) (r : LeafRange) (p : PublicParameter) (n j : Nat) :
    simulateQ (r := Id) (fun x => keccakHash (m := Id) π x)
      (setupNode r p (fun k => KeyGenerationAndSigning.otsSecrets (m := Id) π p k sk)
        (surrogate (m := Id) π p sk) n j) =
      prunedNode (m := Id) π p sk r.first r.last n j := by
  induction n generalizing j with
  | zero =>
    simp only [setupNode, prunedNode]
    split
    · rw [simulateQ_bind]
      simp only [Common.bind_id,openings_eq]
      rfl
    · rfl
  | succ l ih =>
    simp only [setupNode, prunedNode]
    split
    · simp only [simulateQ_bind,Common.bind_id,ih]
      rfl
    · rfl

private theorem digest_read (h : Hash) (x t : HashInput) (read : Read h t (digestQuery x)) : t = x := by
  unfold digestQuery at read
  obtain first | last := (read_bind ..).mp read
  · rw [Read,tableQueryLog_query,List.mem_singleton] at first
    exact congrArg Sigma.fst first
  · simp [Read] at last

private theorem setup_read (r : LeafRange) (p : PublicParameter) (starts : LeafIndex → ChainIndex → Digest)
    (missing : NodeTable) (h : Hash) (n j : Nat) (hn : n ≤ logLifetime) (hj : j < 2^(logLifetime-n))
    (x : HashInput) (s : StructuralSite) (site : AtSite p s x)
    (read : Read h x (setupNode r p starts missing n j)) :
    ¬ eligible r p (fun a b => simulateQ h (setupNode r p starts missing a b)) s x := by
  induction n generalizing j with
  | zero =>
    rw [setupNode] at read
    split at read
    · next real =>
      let k : LeafIndex := ⟨j % lifetime,Nat.mod_lt _ (by decide)⟩
      obtain chain | leaf := (read_bind ..).mp read
      · intro active
        let nodes : NodeTable := fun a b => simulateQ (r := Id) h (setupNode r p starts missing a b)
        have zero := zero_of_read h _ _ (openings_free r p nodes starts k _) x chain
        classical
        have one : pathFee r p nodes (.inr x) = 1 := ite_eq_left ⟨s,site,active⟩
        omega
      · have eq := digest_read h _ _ leaf
        subst x
        cases structuralSite_unique site (leaf_atSite p k _)
        change ¬ ¬ (r.first.val ≤ k.val ∧ k.val ≤ r.last.val)
        apply not_not_intro
        simpa [k, Nat.mod_eq_of_lt (show j < lifetime from hj), IsReal] using real
    · simp [Read] at read
  | succ l ih =>
    rw [setupNode] at read
    split at read
    · next real =>
      have lt : l < logLifetime := hn
      have pow : 2^(logLifetime-l) = 2^(logLifetime-(l+1))*2 := by
        rw [show logLifetime-l = (logLifetime-(l+1))+1 by omega, pow_succ]
      obtain left | rest := (read_bind ..).mp read
      · exact ih _ lt.le (by rw [pow]; omega) left
      obtain right | atParent := (read_bind ..).mp rest
      · exact ih _ lt.le (by rw [pow]; omega) right
      have idx : j < lifetime := lt_of_lt_of_le hj
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le ..))
      let parent : LeafIndex := ⟨j,idx⟩
      have eq := digest_read h _ _ atParent
      subst x
      cases structuralSite_unique site (node_atSite p ⟨l,lt⟩ parent _ _)
      exact fun bad => bad.elim (fun absent => absent real) (fun ne => ne rfl)
    · simp [Read] at read

/-- The cache of any supported setup run has no match on an absent leaf or an
eligible parent. Its entries arise only from real leaves and canonical parents. -/
theorem setup_clean (r : LeafRange) (p : PublicParameter) (starts : LeafIndex → ChainIndex → Digest)
    (missing : NodeTable) (z : Digest × HashSpec.QueryCache)
    (run : z ∈ support ((simulateQ HashSpec.romImpl (liftM (setupNode r p starts missing logLifetime 0) :
      OracleComp (unifSpec + HashSpec) Digest)).run ∅)) :
    ¬ CachedPathHit r p (fun n j => simulateQ (r := Id) ((fun x => (z.2 x).getD 0) : Hash)
      (setupNode r p starts missing n j)) z.2 := by
  rintro ⟨x,s,w,loc,active,stored,_⟩
  have read := XmssSecurity.Bridge.read_of_insert ((fun y => (z.2 y).getD 0) : Hash)
    _ ∅ run (fun t v ht => by simp [ht]) x w rfl stored
  exact setup_read r p starts missing _ _ _ le_rfl (by decide) x s loc read active

/-- Generate the range tree and pass its public key and reference nodes to the caller.
The filter selects submissions to check against the same hash cache. -/
def setupCheckedPathGame (r : LeafRange) (p : PublicParameter) (starts : LeafIndex → ChainIndex → Digest)
    (missing : NodeTable) (skip : NodeTable → Forgery → Prop) [∀ nodes, DecidablePred (skip nodes)]
    (caller : NodeTable → PublicKey → OracleComp (unifSpec + HashSpec) Forgery) :
    ProbComp (Bool × HashSpec.QueryCache) := do
  let (root,c) ← (simulateQ HashSpec.romImpl (liftM (setupNode r p starts missing logLifetime 0) :
    OracleComp (unifSpec + HashSpec) Digest)).run ∅
  let pk : PublicKeyFields := ⟨root,p⟩
  let nodes : NodeTable := fun n j => simulateQ (r := Id) (fun x => (c x).getD 0)
    (setupNode r p starts missing n j)
  (simulateQ HashSpec.romImpl (checkedPathGame pk (caller nodes pk.toPublicKey) (skip nodes))).run c

/-- Construct the root of the pruned tree, give the reference tree and encoded key to the caller,
and verify its submission with the same random oracle. -/
def setupOutsideGame (r : LeafRange) (p : PublicParameter) (starts : LeafIndex → ChainIndex → Digest)
    (missing : NodeTable) (caller : NodeTable → PublicKey → OracleComp (unifSpec + HashSpec) Forgery) :
    ProbComp (Bool × HashSpec.QueryCache) :=
  setupCheckedPathGame r p starts missing (fun _ f =>
    r.first.val ≤ f.signature.fields.leafIndex.val ∧ f.signature.fields.leafIndex.val ≤ r.last.val) caller

/-- With fixed chain starts and surrogate digests, hashing the pruned tree before
an adaptive attack costs no security loss. Only eligible leaf and parent queries consume the budget, even
when the caller can inspect the complete reference tree. -/
theorem pr_setup_checkedPath_le (r : LeafRange) (p : PublicParameter)
    (starts : LeafIndex → ChainIndex → Digest) (missing : NodeTable)
    (skip : NodeTable → Forgery → Prop) [∀ nodes, DecidablePred (skip nodes)]
    (canonical : ∀ nodes f, (r.first.val ≤ f.signature.fields.leafIndex.val ∧ f.signature.fields.leafIndex.val ≤ r.last.val) →
      (∀ l : Fin logLifetime, f.signature.fields.authenticationPath l =
        nodes l.val (f.signature.fields.leafIndex.val / 2^l.val ^^^ 1)) → skip nodes f)
    (caller : NodeTable → PublicKey → OracleComp (unifSpec + HashSpec) Forgery) (q : Nat)
    (budget : ∀ nodes pk, QueryCostAtMost (caller nodes pk) (pathFee r p nodes) q) :
    Pr{let z ← setupCheckedPathGame r p starts missing skip caller}[z.1 = true] ≤
      ((q+33 : Nat) : ℝ≥0∞)/2^144 := by
  unfold setupCheckedPathGame
  apply prEvent_bind_le_of_forall_le_of_support
  rintro ⟨root,c⟩ supported
  let h : Hash := fun x => (c x).getD 0
  let nodes : NodeTable := fun n j => simulateQ (r := Id) h (setupNode r p starts missing n j)
  have agrees (x : HashInput) (w : HashOutput) (hw : c x = some w) : h x = w := by simp [h,hw]
  have eq : nodes logLifetime 0 = root :=
    (replay_reads h _ ∅ supported agrees).1
  change Pr{let z ← (simulateQ HashSpec.romImpl (checkedPathGame ⟨root,p⟩
    (caller nodes (PublicKeyFields.toPublicKey ⟨root,p⟩)) (skip nodes))).run c}[z.1 = true] ≤ _
  rw [← eq]
  apply pr_checkedPathGame_le r p nodes _ c q
  · exact setup_clean r p starts missing (root,c) supported
  · exact budget nodes _
  · intro hash f kept ok
    exact (accepted_path_or_hit r p nodes hash f.message f.signature.fields ok).resolve_left
      (fun valid => kept (canonical nodes f valid.1 valid.2))

/-- With fixed chain starts and surrogate digests, hashing the pruned tree before
an adaptive attack costs no security loss. Only eligible leaf and parent queries consume the budget, even
when the caller can inspect the complete reference tree. -/
theorem pr_setup_outside_verify_le (r : LeafRange) (p : PublicParameter)
    (starts : LeafIndex → ChainIndex → Digest) (missing : NodeTable)
    (caller : NodeTable → PublicKey → OracleComp (unifSpec + HashSpec) Forgery) (q : Nat)
    (budget : ∀ nodes pk, QueryCostAtMost (caller nodes pk) (pathFee r p nodes) q) :
    Pr{let z ← setupOutsideGame r p starts missing caller}[z.1 = true] ≤
      ((q+33 : Nat) : ℝ≥0∞)/2^144 := by
  apply pr_setup_checkedPath_le r p starts missing
    (fun _ f => r.first.val ≤ f.signature.fields.leafIndex.val ∧ f.signature.fields.leafIndex.val ≤ r.last.val)
    (fun _ _ inside _ => inside) caller q budget

/-- info: 'LeanXmss.Pruned.pr_setup_outside_verify_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pr_setup_outside_verify_le

end LeanXmss.Pruned
end
