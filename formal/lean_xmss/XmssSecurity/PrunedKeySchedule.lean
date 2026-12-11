module

public import XmssSecurity.PrunedTwoHash
import all XmssSecurity.PrunedTwoHash
import XmssSecurity.Proof.Bridge.Real
import all XmssSecurity.Proof.ChainSampling
import Common.RomComm
import Common.Codec

/-! # SHAKE key derivation for a family of packed ranges -/

public section
namespace LeanXmss.Pruned
set_option backward.isDefEq.respectTransparency false
open OracleComp OracleSpec HashSig KeyGenerationAndSigning Common

/-- A fixed secret seed and two distinct intervals give distinct SHAKE inputs,
including when the intervals overlap or share an endpoint. -/
theorem rangeKeyInput_injective (sk : SecretKey) :
    Function.Injective (fun r : LeafRange => rangeKeyInput sk r.first r.last) := by
  rintro ⟨a,b,hab⟩ ⟨c,d,hcd⟩ eq
  simp only [rangeKeyInput,List.append_assoc,List.append_cancel_left_eq] at eq
  obtain ⟨left,right⟩ := List.append_inj eq (by simp [bigEndianBytes])
  have same {x y : LeafIndex} (h : bigEndianBytes 4 (BitVec.ofNat 32 x.val) =
      bigEndianBytes 4 (BitVec.ofNat 32 y.val)) : x = y := by
    have bits := congrArg BitVec.toNat (VerifierWitness.bigEndianBytes_injective 4 h)
    change x.val % lifetime = y.val % lifetime at bits
    exact Fin.ext (by simpa only [Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using bits)
  cases same left
  cases same (List.append_cancel_right right)
  rfl

/-- Distinct range parameters separate all addressed hash inputs, including the
one-time-key derivations at an overlapping leaf and the surrogate-node derivations. -/
theorem thInput_ne_of_parameter_ne {p t : PublicParameter} (different : p ≠ t)
    (a b : AddressFields) (u v : HashInput) : thInput p a u ≠ thInput t b v := by
  intro same
  simp only [thInput,hasherInput,List.append_assoc] at same
  obtain ⟨eq,_⟩ := List.append_inj same (by simp only [length_littleEndianBytes])
  apply different
  simpa only [ofLittleEndianBytes_littleEndianBytes_digest] using congrArg (ofLittleEndianBytes 18) eq

abbrev ShakeCache := (HashInput →ₒ ShakeOutput).QueryCache

/-- Read each range's public parameter and PRF key from the same lazy SHAKE table. -/
def rangeKeySchedule (sk : SecretKey) (rs : List LeafRange) :
    StateT ShakeCache ProbComp (List (PublicParameter × List UInt8)) :=
  rs.mapM fun r => do
    let v ← (fun c => roStep (hs := HashInput →ₒ ShakeOutput) (rangeKeyInput sk r.first r.last) c :
      StateT ShakeCache ProbComp ShakeOutput)
    pure (keysOfOutput (cut .keys v))

open Common.TwoHash (RoSpec hashW)

private theorem rangeKeys_step (sk : SecretKey) (r : LeafRange) (c : HashSpec.QueryCache) (d : ShakeCache) :
    (simulateQ (RoSpec HashOutput ShakeOutput).romImpl (simulateQ (hashW cut) (rangeKeys r sk))).run
        (QueryCache.addEquiv _ _ (c,d)) =
      (fun z => (keysOfOutput (cut .keys z.1),QueryCache.addEquiv _ _ (c,z.2))) <$>
        roStep (hs := HashInput →ₒ ShakeOutput) (rangeKeyInput sk r.first r.last) d := by
  rw [rangeKeys, simulateQ_map, shakeWithHash, simulateQ_shakeQuery]
  change (simulateQ (RoSpec HashOutput ShakeOutput).romImpl (keysOfOutput <$> (cut .keys <$> (liftM ((Common.TwoHash.World HashOutput ShakeOutput).query
    (.inr (.inr (rangeKeyInput sk r.first r.last)))) : OracleComp (Common.TwoHash.World HashOutput ShakeOutput) ShakeOutput)))).run _ = _
  rw [simulateQ_map,simulateQ_map, simulateQ_spec_query,StateT.run_map,StateT.run_map,
    romImpl_inr_run,Common.TwoHash.roStep_addEquiv_inr]
  simp only [Functor.map_map]

/-- Evaluate the same SHAKE reads as the packed signer's and key generator's key
derivations. Both final caches are preserved for subsequent interactive queries. -/
theorem rangeKeys_run (sk : SecretKey) (rs : List LeafRange) (c : HashSpec.QueryCache) (d : ShakeCache) :
    (simulateQ (RoSpec HashOutput ShakeOutput).romImpl (simulateQ (hashW cut) (rs.mapM (fun r => rangeKeys r sk)))).run
      (QueryCache.addEquiv _ _ (c,d)) =
    (fun z => (z.1,QueryCache.addEquiv _ _ (c,z.2))) <$> (rangeKeySchedule sk rs).run d := by
  induction rs generalizing d with
  | nil => simp [rangeKeySchedule]
  | cons r rs ih =>
    rw [List.mapM_cons]
    simp only [simulateQ_bind, StateT.run_bind]
    rw [rangeKeys_step,bind_map_left]
    have cons_run : (rangeKeySchedule sk (r :: rs)).run d =
        (roStep (rangeKeyInput sk r.first r.last) d >>= fun (v,d') =>
          (fun z => (keysOfOutput (cut .keys v) :: z.1,z.2)) <$> (rangeKeySchedule sk rs).run d') := by
      simp [rangeKeySchedule,List.mapM_cons,StateT.run_bind]
      rfl
    rw [cons_run,map_bind]
    apply bind_congr
    rintro ⟨v,d'⟩
    simp only [ih,simulateQ_pure,StateT.run_pure,Functor.map_map,
      bind_pure_comp]

/-- One independent public parameter and signing PRF key. -/
noncomputable def independentRangeKey : ProbComp (PublicParameter × List UInt8) := do
  let p ← XmssSecurity.Concrete.samplePublicParameter
  let key ← XmssSecurity.Bridge.samplePrf
  pure (p,key.toList)

private theorem rangeKeySchedule_cons (sk : SecretKey) (r : LeafRange) (rs : List LeafRange)
    (c : ShakeCache) :
    (rangeKeySchedule sk (r :: rs)).run' c =
      (roStep (rangeKeyInput sk r.first r.last) c >>= fun (v,c') =>
        List.cons (keysOfOutput (cut .keys v)) <$> (rangeKeySchedule sk rs).run' c') := by
  simp [rangeKeySchedule,List.mapM_cons,StateT.run'_eq,StateT.run_bind]
  rfl

/-- On distinct, previously unread labels the joint distribution of the range-key
material equals independent uniform public parameters and independent uniform PRF keys. -/
theorem rangeKeySchedule_independent (sk : SecretKey) (rs : List LeafRange) (c : ShakeCache)
    (distinct : rs.Nodup)
    (fresh : ∀ r ∈ rs, c (rangeKeyInput sk r.first r.last) = none) :
    (rangeKeySchedule sk rs).run' c =ᵈ rs.mapM (fun _ => independentRangeKey) := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp distinct
    let x := rangeKeyInput sk r.first r.last
    have hmiss : c x = none := fresh r List.mem_cons_self
    have tail (v : ShakeOutput) := ih (c.cacheQuery x v) rest (by
      intro t ht
      have ne : rangeKeyInput sk t.first t.last ≠ x := fun eq => absent (rangeKeyInput_injective sk eq ▸ ht)
      simpa [ne,Ne.symm ne] using fresh t (List.mem_cons_of_mem _ ht))
    rw [rangeKeySchedule_cons,roStep_of_none hmiss,List.mapM_cons]
    simp only [bind_assoc,pure_bind]
    let T := rs.mapM fun _ => independentRangeKey
    calc
      _ =ᵈ ($ᵗ ShakeOutput : ProbComp _) >>= fun v =>
            List.cons (keysOfOutput (cut .keys v)) <$> T := by
        apply EvalDistEq.bind_right
        intro v
        exact (tail v).map _
      _ =ᵈ _ := by
        simpa [T,independentRangeKey,bind_assoc] using XmssSecurity.Bridge.evalDist_keys
          (β := List (PublicParameter × List UInt8)) (fun keys => List.cons keys <$> T)

/-- The actual packed two-hash derivations for a list of distinct ranges give
independent key material when their SHAKE inputs are fresh. Marginalizing the final
oracle caches leaves a product distribution on the derived values. -/
theorem rangeKeys_independent (sk : SecretKey) (rs : List LeafRange) (c : HashSpec.QueryCache)
    (d : ShakeCache) (distinct : rs.Nodup)
    (fresh : ∀ r ∈ rs, d (rangeKeyInput sk r.first r.last) = none) :
    (simulateQ (RoSpec HashOutput ShakeOutput).romImpl
      (simulateQ (hashW cut) (rs.mapM (fun r => rangeKeys r sk)))).run'
        (QueryCache.addEquiv _ _ (c,d)) =ᵈ rs.mapM (fun _ => independentRangeKey) := by
  rw [StateT.run'_eq,rangeKeys_run,Functor.map_map]
  exact rangeKeySchedule_independent sk rs d distinct fresh

private theorem pr_parameter (p : PublicParameter) :
    Pr{let keys ← independentRangeKey}[p = keys.1] = 1 / (2:ENNReal)^144 := by
  unfold independentRangeKey
  have drop (a : XmssSecurity.PublicParameter) :
      ((fun _ => p = a) <$> XmssSecurity.Bridge.samplePrf) =ᵈ (pure (p = a) : ProbComp Prop) := by
    apply EvalDistEq.of_forall_prEvent_eq
    intro ev
    simp only [prEvent_norm]
    rw [← bind_pure_comp,OracleComp.prEvent_bind_const]
  have eq := (EvalDistEq.bind_right XmssSecurity.Concrete.samplePublicParameter drop).prEvent_eq id
  simp only [prEvent_norm,id] at eq
  simp only [bind_pure_comp,prEvent_norm]
  rw [eq]
  let : SampleableType XmssSecurity.PublicParameter := XmssSecurity.Concrete.instSampleableTypePublicParameter
  unfold XmssSecurity.Concrete.samplePublicParameter
  rw [SampleableType.prEvent_uniformSample_eq_singleton']
  change ((Fintype.card (BitVec 144) : Nat) : ENNReal)⁻¹ = _
  rw [Fintype.card_bitVec,Nat.cast_pow,Nat.cast_ofNat]
  rw [one_div]

/-- The two range-specific public parameters coincide with probability exactly
`2^-144` in a fresh SHAKE oracle, even for overlapping intervals. -/
theorem pr_two_parameters_equal (sk : SecretKey) (r t : LeafRange) (ne : r ≠ t) :
    Pr{let keys ← (simulateQ (RoSpec HashOutput ShakeOutput).romImpl
      (simulateQ (hashW cut) ([r,t].mapM (fun u => rangeKeys u sk)))).run'
        (QueryCache.addEquiv _ _ (∅,∅))}[
      (keys.map Prod.fst).head? = (keys.map Prod.fst)[1]?] = 1 / (2:ENNReal)^144 := by
  rw [(rangeKeys_independent sk [r,t] ∅ ∅ (by simp [ne]) (by simp)).prEvent_eq]
  simp only [List.mapM_cons,List.mapM_nil,bind_pure_comp]
  refine prEvent_bind_eq_of_forall_eq _ (prEvent_true_eq_one _) _ _ fun k => ?_
  simpa using pr_parameter k.1

private noncomputable abbrev independentKeys (rs : List LeafRange) := rs.mapM fun _ => independentRangeKey

private theorem pr_parameter_mem (rs : List LeafRange) (p : PublicParameter) :
    Pr{let keys ← independentKeys rs}[p ∈ keys.map Prod.fst] ≤ rs.length / (2:ENNReal)^144 := by
  induction rs with
  | nil => simp [independentKeys]
  | cons r rs ih =>
    rw [show independentKeys (r::rs) = (do let k ← independentRangeKey
                                           let ks ← independentKeys rs
                                           pure (k,ks)) >>= (fun (k,ks) => pure (k :: ks)) by
          simp [independentKeys,List.mapM_cons]]
    simp only [bind_pure_comp,prEvent_map,List.map_cons,List.mem_cons]
    refine (prEvent_or_le _ _ _).trans ?_
    have head : Pr{let ks ← (do let k ← independentRangeKey
                                 let rest ← independentKeys rs
                                 pure (k,rest))}[p = ks.1.1] = 1 / (2:ENNReal)^144 := by
      rw [← pr_parameter p, OracleComp.prEvent_bind_eq_tsum,OracleComp.prEvent_eq_tsum_ite]
      congr 1
      funext k
      by_cases eq : p = k.1 <;> simp [eq,prEvent_true_eq_one]
    simp only [bind_pure_comp] at head
    rw [head]
    have tail := prEvent_bind_le_of_forall_le independentRangeKey (fun k => Prod.mk k <$> independentKeys rs)
      (fun x => p ∈ x.2.map Prod.fst) (fun _ => by simpa using ih)
    apply (add_le_add le_rfl tail).trans_eq
    simp [div_eq_mul_inv,add_mul,add_comm]

private theorem pr_repeated (rs : List LeafRange) :
    Pr{let ks ← independentKeys rs}[¬(ks.map Prod.fst).Nodup] ≤
      (rs.length.choose 2 : Nat) / (2:ENNReal)^144 := by
  induction rs with
  | nil => simp [independentKeys]
  | cons r rs ih =>
    rw [show independentKeys (r::rs) = (do let k ← independentRangeKey
                                           let ks ← independentKeys rs
                                           pure (k,ks)) >>= (fun (k,ks) => pure (k :: ks)) by
          simp [independentKeys,List.mapM_cons]]
    simp only [bind_pure_comp,prEvent_map,List.map_cons,List.nodup_cons,not_and_or,not_not]
    refine (prEvent_or_le _ _ _).trans ?_
    have head := prEvent_bind_le_of_forall_le independentRangeKey (fun k => Prod.mk k <$> independentKeys rs)
      (fun x => x.1.1 ∈ x.2.map Prod.fst) (fun k => by simpa using pr_parameter_mem rs k.1)
    have tail := prEvent_bind_le_of_forall_le independentRangeKey (fun k => Prod.mk k <$> independentKeys rs)
      (fun x => ¬(x.2.map Prod.fst).Nodup) (fun _ => by simpa using ih)
    apply (add_le_add head tail).trans_eq
    simp [Nat.choose_succ_succ,div_eq_mul_inv,add_mul]

/-- Among a fixed family of distinct ranges derived from one seed, the probability
that any public parameter repeats is at most one 144-bit collision per pair of ranges.
All SHAKE labels are relative to the same cache. -/
theorem pr_range_parameter_collision_le (sk : SecretKey) (rs : List LeafRange) (c : HashSpec.QueryCache)
    (d : ShakeCache) (distinct : rs.Nodup) (fresh : ∀ r ∈ rs, d (rangeKeyInput sk r.first r.last) = none) :
    Pr{let keys ← (simulateQ (RoSpec HashOutput ShakeOutput).romImpl
      (simulateQ (hashW cut) (rs.mapM (fun r => rangeKeys r sk)))).run' (QueryCache.addEquiv _ _ (c,d))}[
        ¬(keys.map Prod.fst).Nodup] ≤ (rs.length.choose 2 : Nat) / (2:ENNReal)^144 := by
  rw [(rangeKeys_independent sk rs c d distinct fresh).prEvent_eq]
  exact pr_repeated rs


/-- In the two-hash model the same bound covers a shared addressed input at any
two range keys. Addresses and payloads can be chosen after the parameters are seen. -/
theorem pr_range_shared_input_le (sk : SecretKey) (rs : List LeafRange) (c : HashSpec.QueryCache)
    (d : ShakeCache) (distinct : rs.Nodup) (fresh : ∀ r ∈ rs, d (rangeKeyInput sk r.first r.last) = none) :
    Pr{let keys ← (simulateQ (RoSpec HashOutput ShakeOutput).romImpl
      (simulateQ (hashW cut) (rs.mapM (fun r => rangeKeys r sk)))).run' (QueryCache.addEquiv _ _ (c,d))}[
        ¬keys.Pairwise (fun k t => ∀ a b u v, thInput k.1 a u ≠ thInput t.1 b v)] ≤
          (rs.length.choose 2 : Nat) / (2:ENNReal)^144 := by
  refine (prEvent_mono _ _ _ ?_).trans (pr_range_parameter_collision_le sk rs c d distinct fresh)
  intro keys shared unique
  apply shared
  have pairs := List.pairwise_map.mp (show List.Pairwise (· ≠ ·) (keys.map Prod.fst) from unique)
  exact pairs.imp fun ne => thInput_ne_of_parameter_ne ne


end LeanXmss.Pruned
end
