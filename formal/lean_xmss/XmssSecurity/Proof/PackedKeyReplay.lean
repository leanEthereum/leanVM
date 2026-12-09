module

public import XmssSecurity.Proof.PackedOpenings
public import XmssSecurity.Proof.PackedSelection

/-!
# Replaying the packed signing key

The key-generation log supplies precisely the hash answers needed by each chain prefix and
authentication subtree. Under the installed oracle, replaying the log therefore yields the
sampled chain openings and the tree obtained from the public endpoints.
-/

public section
namespace XmssSecurity.Bridge
open OracleComp OracleSpec DeterministicSigning LeanXmss.ProgrammedChains LeanXmss.VerifierWitness
set_option backward.isDefEq.respectTransparency false

private theorem extend_logged_agrees {α : Type} (c : OracleComp HashSpec α)
    (f : QueryImpl HashSpec Id) (initial : QueryCache HashSpec) (agree : initial.AgreesWithFn f) :
    (extendHashCacheWithLog initial (evalWithAnswerFn f c.withQueryLog).2).AgreesWithFn f := by
  induction c using OracleComp.inductionOn generalizing initial with
  | pure x => exact agree
  | query_bind t k ih =>
    change (extendHashCacheWithLog initial
      (simulateQ f ((simulateQ loggingOracle (liftM (HashSpec.query t) >>= k)).run)).2).AgreesWithFn f
    rw [run_simulateQ_loggingOracle_query_bind, simulateQ_bind, simulateQ_spec_query]
    simp only [Common.bind_id, simulateQ_map]
    change (extendHashCacheWithLog initial (⟨t,f t⟩ ::
      (evalWithAnswerFn f (k (f t)).withQueryLog).2)).AgreesWithFn f
    apply ih
    intro x r hr
    by_cases hx : x = t
    · subst x
      simpa only [QueryCache.cacheQuery_self, Option.some.injEq] using hr
    · exact agree (by simpa only [QueryCache.cacheQuery_of_ne _ _ hx] using hr)

/-- The cache obtained from a fixed-answer run agrees with those answers and covers
every query that the run actually made. -/
private theorem log_resolves {α : Type} (c : OracleComp HashSpec α) (f : QueryImpl HashSpec Id) :
    let z := evalWithAnswerFn f c.withQueryLog
    (hashCacheOfLog z.2).AgreesWithFn f ∧ Resolves (hashCacheOfLog z.2) c z.1 := by
  let z := evalWithAnswerFn f c.withQueryLog
  have emptyAgree : (∅ : QueryCache HashSpec).AgreesWithFn f := by intro x r hr; cases hr
  refine ⟨extend_logged_agrees c f ∅ emptyAgree, ?_⟩
  obtain ⟨cache, hc⟩ :=
    (exists_agreesWithFn_evalWithAnswerFn_eq_iff_mem_support c.withQueryLog ∅ z).mp ⟨f,emptyAgree,rfl⟩
  have covered : (z.1,cache) ∈ support ((simulateQ randomOracle c).run ∅) := by
    rw [← withQueryLog_run_forget, support_map]
    exact ⟨(z,cache),hc,rfl⟩
  have h := resolves_of_run c ∅ _ covered
  have hc' : cache = hashCacheOfLog z.2 := withQueryLog_finalCache c ∅ (z,cache) hc
  exact hc' ▸ h

private noncomputable def installedAnswer (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (f : QueryImpl HashSpec Id) : QueryImpl HashSpec Id :=
  fun x => evalWithAnswerFn f (installed p u ends high x)

/-- For each packed secret key prepared by key generation, replay at any digit returns the
installed opening. This applies to the value read by the signer at its selected codeword. -/
theorem logged_opening (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (rnd : Seeded.RandomizerOutputs) (f : QueryImpl HashSpec Id)
    (k : LeafIndex) (i : ChainIndex) (digit : Digit) :
    let d : Derivations := ⟨p, fun k i => u (k,i,⟨0,by decide⟩),rnd⟩
    let result := evalWithAnswerFn f (simulateQ (installed p u ends high) (honestRun d).withQueryLog)
    (modelSecretKey d result).chainValue k i digit = opening u ends k i digit := by
  dsimp only
  let d : Derivations := ⟨p,fun k i => u (k,i,⟨0,by decide⟩),rnd⟩
  let h := installedAnswer p u ends high f
  let z := evalWithAnswerFn h (honestRun d).withQueryLog
  rw [evalWithAnswerFn_simulateQ]
  change evalWithAnswerFn (Concrete.replayHash (hashCacheOfLog z.2))
    (Concrete.chainWalk p k i 0 digit.val (d.secret k i)) = _
  obtain ⟨agree,root⟩ := log_resolves (honestRun d) h
  have leaf := Prepared.subtree_of_root (cache := hashCacheOfLog z.2) (d := d)
    ⟨_,root⟩ 32 le_rfl k.val k.isLt
  have key : Concrete.merkleNodeOfNat k.val = k :=
    Fin.ext (Nat.mod_eq_of_lt k.isLt)
  rw [Nat.sub_self, key, Concrete.treeNode_zero_eq] at leaf
  obtain ⟨v,hv⟩ := Prepared.prefix_of_leaf k i digit leaf
  have actual := hv.eval h fun _ _ hx => agree hx
  have replay := hv.eval (Concrete.replayHash (hashCacheOfLog z.2)) (fun _ _ hx => by simp [Concrete.replayHash,hx])
  rw [replay, ← actual]
  change evalWithAnswerFn (fun t => evalWithAnswerFn f (installed p u ends high t)) _ = _
  rw [← evalWithAnswerFn_simulateQ, installed_chainWalk]
  rfl

/-- For a node inside the full tree the logged key replays just the endpoint tree. -/
theorem logged_node (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (rnd : Seeded.RandomizerOutputs) (f : QueryImpl HashSpec Id)
    (h : Nat) (hh : h ≤ 32) (j : Nat) (hj : j < 2 ^ (32-h)) :
    let d : Derivations := ⟨p, fun k i => u (k,i,⟨0,by decide⟩),rnd⟩
    let result := evalWithAnswerFn f (simulateQ (installed p u ends high) (honestRun d).withQueryLog)
    (modelSecretKey d result).treeValue ⟨h,by simp [treeHeight]; omega⟩ (Concrete.merkleNodeOfNat j) =
      evalWithAnswerFn f (endpointNode p ends h (Concrete.merkleNodeOfNat j)) := by
  dsimp only
  let d : Derivations := ⟨p,fun k i => u (k,i,⟨0,by decide⟩),rnd⟩
  let ans := installedAnswer p u ends high f
  let z := evalWithAnswerFn ans (honestRun d).withQueryLog
  rw [evalWithAnswerFn_simulateQ]
  change evalWithAnswerFn (Concrete.replayHash (hashCacheOfLog z.2))
    (Concrete.treeNode p d.secret h (Concrete.merkleNodeOfNat j)) = _
  obtain ⟨agree,root⟩ := log_resolves (honestRun d) ans
  have subtree := Prepared.subtree_of_root (cache := hashCacheOfLog z.2) (d := d)
    ⟨_,root⟩ (32-h) (by omega) j hj
  rw [show 32-(32-h) = h by omega] at subtree
  obtain ⟨v,hv⟩ := subtree
  have actual := hv.eval ans fun _ _ hx => agree hx
  have replay := hv.eval (Concrete.replayHash (hashCacheOfLog z.2)) (fun _ _ hx => by simp [Concrete.replayHash,hx])
  rw [replay, ← actual]
  change evalWithAnswerFn (fun t => evalWithAnswerFn f (installed p u ends high t)) _ = _
  rw [← evalWithAnswerFn_simulateQ, installed_treeNode]

/-- The sibling the signer needs at each level is inside the full tree. -/
private theorem sibling_lt (k : LeafIndex) (h : MerkleLevel) :
    k.val / 2 ^ h.val ^^^ 1 < 2 ^ (32 - h.val) := by
  have hh : h.val < 32 := h.isLt
  apply xor_one_lt _ (by omega)
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
    show 32 - h.val + h.val = 32 by omega]
  exact k.isLt

/-- A signature assembled from the logged key contains exactly the selected chain openings
and the public endpoint subtree at each sibling position. -/
theorem logged_signature (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (rnd : Seeded.RandomizerOutputs) (f : QueryImpl HashSpec Id)
    (k : LeafIndex) (rho : Randomness) (encoding : Encoding) :
    let d : Derivations := ⟨p, fun k i => u (k,i,⟨0,by decide⟩),rnd⟩
    let result := evalWithAnswerFn f (simulateQ (installed p u ends high) (honestRun d).withQueryLog)
    Concrete.precomputedSignWithEncoding (modelSecretKey d result) k rho encoding =
      ⟨rho, fun i => opening u ends k i (encoding i),
        fun h => evalWithAnswerFn f (endpointNode p ends h.val (Concrete.authenticationPathNode k h))⟩ := by
  dsimp only [Concrete.precomputedSignWithEncoding]
  congr 1
  · funext i
    exact logged_opening p u ends high rnd f k i (encoding i)
  · funext h
    exact logged_node p u ends high rnd f h.val (Nat.le_of_lt h.isLt)
      _ (sibling_lt k h)

/-- The root returned by installed key generation is the root of the endpoint tree. -/
theorem logged_root (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (rnd : Seeded.RandomizerOutputs) (f : QueryImpl HashSpec Id) :
    let d : Derivations := ⟨p, fun k i => u (k,i,⟨0,by decide⟩),rnd⟩
    (evalWithAnswerFn f (simulateQ (installed p u ends high) (honestRun d).withQueryLog)).1 =
      evalWithAnswerFn f (endpointNode p ends treeHeight Concrete.rootNode) := by
  dsimp only
  rw [← installed_treeNode p u ends high]
  change _ = evalWithAnswerFn f (simulateQ (installed p u ends high) (honestRun (⟨p,fun k i => u (k,i,⟨0,by decide⟩),rnd⟩ : Derivations)))
  rw [evalWithAnswerFn_simulateQ,evalWithAnswerFn_simulateQ]
  have erase := loggingOracle.fst_map_run_simulateQ (honestRun
    (⟨p, fun k i => u (k,i,⟨0,by decide⟩),rnd⟩ : Derivations))
  conv_rhs => rw [← erase]
  simp only [evalWithAnswerFn, simulateQ_map]
  rfl

/-- Signing with installed chain answers performs the ordinary message search. Only a
successful search reads the chain openings, at the returned digits. -/
theorem installed_tableSignFrom (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (rnd : Seeded.RandomizerOutputs) (f : QueryImpl HashSpec Id)
    (k : LeafIndex) (m : Message) (base : Randomness) (n t : Nat) :
    let d : Derivations := ⟨p, fun k i => u (k,i,⟨0,by decide⟩),rnd⟩
    let result := evalWithAnswerFn f (simulateQ (installed p u ends high) (honestRun d).withQueryLog)
    let root := evalWithAnswerFn f (endpointNode p ends treeHeight Concrete.rootNode)
    simulateQ (installed p u ends high) (Seeded.tableSignFrom (m := OracleComp HashSpec) base
      (modelSecretKey d result) k m n t) =
      (Option.map fun (rho,digits) => (⟨rho,fun i => opening u ends k i (digits i),
        fun h => evalWithAnswerFn f (endpointNode p ends h.val (Concrete.authenticationPathNode k h))⟩ : Signature))
        <$> packedSelection p root k m base n t := by
  dsimp only
  induction n generalizing t with
  | zero => simp only [Seeded.tableSignFrom, packedSelection, simulateQ_pure, map_pure, Option.map_none]
  | succ n ih =>
    rw [Seeded.tableSignFrom, packedSelection, simulateQ_bind, Concrete.precomputedSignAttempt,
      simulateQ_bind, map_bind]
    simp only [bind_assoc]
    change (simulateQ (installed p u ends high) (Concrete.encodingHash (m := OracleComp HashSpec) p _ k m _) >>= _) = _
    rw [← messageDigest_eq, installed_message, messageDigest_eq]
    let d : Derivations := ⟨p,fun k i => u (k,i,⟨0,by decide⟩),rnd⟩
    let z := evalWithAnswerFn f (simulateQ (installed p u ends high) (honestRun d).withQueryLog)
    have hr : (modelSecretKey d z).root = _ := logged_root p u ends high rnd f
    rw [hr]
    apply bind_congr
    intro digest
    cases hd : TargetSum.decodeDigest digest with
    | none => simpa only [hd,simulateQ_pure,pure_bind] using ih (t+1)
    | some digits =>
      simp only [simulateQ_pure,pure_bind,map_pure,Option.map_some]
      rw [logged_signature p u ends high rnd f]

end XmssSecurity.Bridge
end
