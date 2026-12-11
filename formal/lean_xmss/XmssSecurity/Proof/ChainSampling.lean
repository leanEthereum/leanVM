module

public import XmssSecurity.Proof.VerifierWitness
public import XmssSecurity.Proof.Bridge.Verify
import Common.XmssCost
import Common.Codec
import XmssSecurity.SigningFailure.Window

/-!
# Sampling an addressed chain in the lazy hash oracle

Each of the three chain steps has a different physical address. For a chain whose inputs
are absent from the initial cache, sampling three independent full answers produces the
same endpoint and the same cache as executing the chain. The cache retains all 256 bits
of every answer, including the 112 bits discarded by the chain.
-/

public section
namespace LeanXmss.VerifierWitness
open OracleSpec OracleComp HashSig HashSig.OverPermutation Verification

/-- Fixed-width words at the nonconstant positions of a verification address. -/
@[expose] def domainWords : HashDomain → XmssSecurity.TweakFields
  | .chain k i s => XmssSecurity.tweakFields 0 k i s
  | .leaf k => XmssSecurity.tweakFields 1 k 0 0
  | .node l j => XmssSecurity.tweakFields 2 0 l j

private theorem address_eq_words (d : HashDomain) :
    hashDomainAddress d = XmssSecurity.fieldBytes (domainWords d) := by
  cases d <;> apply XmssSecurity.Bridge.address_eq_fieldBytes

/-- Equal serialized verification addresses agree at every fixed-width word. -/
theorem domainWords_eq_of_address_eq {d e : HashDomain} (h : hashDomainAddress d = hashDomainAddress e) :
    domainWords d = domainWords e :=
  XmssSecurity.fieldBytes_injective ((address_eq_words d).symm.trans (h.trans (address_eq_words e)))

/-- A physical chain query identifies its key, chain, step and predecessor. -/
theorem chainInput_inj (p : PublicParameter) {k l : LeafIndex} {i j : ChainIndex}
    {s t : ChainStep} {v w : Digest} (eq : chainInput p k i s v = chainInput p l j t w) :
    k = l ∧ i = j ∧ s = t ∧ v = w := by
  simp only [chainInput, hasherInput, List.append_assoc, List.append_cancel_left_eq] at eq
  have ⟨addr, payload⟩ := List.append_inj eq (by simp [Common.XmssCost.hashDomainAddress_length])
  have h := domainWords_eq_of_address_eq addr
  have field {n : Nat} (bound : n ≤ 2^32) (a b : Fin n)
      (eq : BitVec.ofNat 32 a.val = BitVec.ofNat 32 b.val) : a = b := by
    apply Fin.ext
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le a.isLt bound),
      Nat.mod_eq_of_lt (lt_of_lt_of_le b.isLt bound)] using congrArg BitVec.toNat eq
  exact ⟨field (by decide) k l (congrArg XmssSecurity.TweakFields.keyPair h),
    field (by decide) i j (congrArg XmssSecurity.TweakFields.word2 h),
    field (by decide) s t (congrArg XmssSecurity.TweakFields.word3 h),
    (ofLittleEndianBytes_littleEndianBytes_digest v).symm.trans
      ((congrArg (ofLittleEndianBytes 18) payload).trans (ofLittleEndianBytes_littleEndianBytes_digest w))⟩

private theorem step_distinct (p : PublicParameter) (k : LeafIndex) (i : ChainIndex)
    {s t : ChainStep} (ne : s ≠ t) (v w : Digest) :
    chainInput p k i s v ≠ chainInput p k i t w := fun eq ↦ ne (chainInput_inj p eq).2.2.1

local notation "s₀" => (⟨0,by decide⟩ : ChainStep)
local notation "s₁" => (⟨1,by decide⟩ : ChainStep)
local notation "s₂" => (⟨2,by decide⟩ : ChainStep)

private abbrev low (w : HashOutput) : Digest := w.extractLsb' 0 144

private theorem step_cold (p : PublicParameter) (k : LeafIndex) (i : ChainIndex)
    (s : ChainStep) (v : Digest) (c : HashSpec.QueryCache)
    (hc : c (chainInput p k i s v) = none) :
    (simulateQ randomOracle (tweakableHashWithHash p (.chain k i s) (littleEndianBytes 18 v))).run c =
      (fun w ↦ (low w,c.cacheQuery (chainInput p k i s v) w)) <$> ($ᵗ HashOutput) := by
  unfold tweakableHashWithHash thWithHash oracleHashWithHash
  change c (hasherInput p (hashDomainAddress (.chain k i s)) (littleEndianBytes 18 v)) = none at hc
  rw [simulateQ_bind, StateT.run_bind, simulateQ_HasQuery_query, randomOracle.run_eq, hc]
  simp only [simulateQ_pure, StateT.run_pure, bind_pure_comp]
  rfl

/-- Three independent raw answers, installed at their actual addressed inputs. The result
includes the cache that all later signing, hash and verification calls will share. -/
def sampleChain (p : PublicParameter) (k : LeafIndex) (i : ChainIndex) (start : Digest)
    (c : HashSpec.QueryCache) : ProbComp (Digest × HashSpec.QueryCache) := do
  let x ← $ᵗ HashOutput
  let y ← $ᵗ HashOutput
  let z ← $ᵗ HashOutput
  let c₁ := c.cacheQuery (chainInput p k i s₀ start) x
  let c₂ := c₁.cacheQuery (chainInput p k i s₁ (low x)) y
  return (low z,c₂.cacheQuery (chainInput p k i s₂ (low y)) z)

/-- From a cache cold on this chain, eager sampling is exactly the lazy-oracle execution
of the concrete three-step chain, including its final cache. -/
theorem run_chain_eq_sample (p : PublicParameter) (k : LeafIndex) (i : ChainIndex) (start : Digest)
    (c : HashSpec.QueryCache) (cold : ∀ s v, c (chainInput p k i s v) = none) :
    (simulateQ randomOracle (chainWalkWithHash p k i 0 3 start)).run c = sampleChain p k i start c := by
  let a := chainInput p k i
  have cold₁ (x : HashOutput) :
      (c.cacheQuery (a s₀ start) x) (a s₁ (low x)) = none := by
    dsimp only [a]
    rw [QueryCache.cacheQuery_of_ne _ _ (step_distinct p k i (by decide : s₁ ≠ s₀) _ _), cold]
  have cold₂ (x y : HashOutput) :
      ((c.cacheQuery (a s₀ start) x).cacheQuery (a s₁ (low x)) y) (a s₂ (low y)) = none := by
    dsimp only [a]
    rw [QueryCache.cacheQuery_of_ne _ _ (step_distinct p k i (by decide : s₂ ≠ s₁) _ _),
      QueryCache.cacheQuery_of_ne _ _ (step_distinct p k i (by decide : s₂ ≠ s₀) _ _), cold]
  simp only [chainWalkWithHash, walkChain, Nat.zero_add, show 0 < chainLength-1 by decide,
    show 1 < chainLength-1 by decide, show 2 < chainLength-1 by decide, dite_true, pure_bind,
    simulateQ_bind, StateT.run_bind, step_cold p k i s₀ start c (cold ..), bind_map_left]
  unfold sampleChain
  rw [bind_assoc]
  apply bind_congr
  intro x
  rw [step_cold _ _ _ _ _ _ (cold₁ x), bind_map_left]
  apply bind_congr
  intro y
  rw [step_cold _ _ _ _ _ _ (cold₂ x y), bind_pure_comp]

/-- A start and the three raw replies of one chain. -/
abbrev RawChain := Digest × HashOutput × HashOutput × HashOutput

/-- Three predecessors may be concealed. The endpoint and high bits of all replies can
be fixed without reducing the entropy of any of those predecessors. -/
abbrev ChainRest := Digest × BitVec 112 × BitVec 112 × BitVec 112

private abbrev split := SigningFailure.splitOutput

/-- Reindex all 912 bits of one chain's draws as hidden predecessors and remaining bits. -/
def splitChain : RawChain ≃ (Fin 3 → Digest) × ChainRest where
  toFun
    | (v,x,y,z) => (![v,(split x).1,(split y).1], (split z).1, (split x).2, (split y).2, (split z).2)
  invFun
    | (u,e,hx,hy,hz) => (u 0,split.symm (u 1,hx),split.symm (u 2,hy),split.symm (e,hz))
  left_inv := by
    rintro ⟨v,x,y,z⟩
    change (v,split.symm (split x),split.symm (split y),split.symm (split z)) = _
    simp
  right_inv := by
    rintro ⟨u,e,hx,hy,hz⟩
    simp only [Equiv.apply_symm_apply]
    refine Prod.ext ?_ rfl
    funext j
    fin_cases j <;> rfl

/-- Coordinates of a raw chain under the permutation of its sampled bits. -/
theorem splitChain_apply (v : Digest) (x y z : HashOutput) :
    splitChain (v,x,y,z) =
      (![v,x.extractLsb' 0 144,y.extractLsb' 0 144], z.extractLsb' 0 144,
        x.extractLsb' 144 112,y.extractLsb' 144 112,z.extractLsb' 144 112) := by
  rfl

/-- Convert independent precursors, endpoint and high bits to an endpoint and a full
honest cache. Each installed raw answer carries the next precursor (or the endpoint). -/
def installChain (p : PublicParameter) (k : LeafIndex) (i : ChainIndex) (c : HashSpec.QueryCache)
    (cells : (Fin 3 → Digest) × ChainRest) : Digest × HashSpec.QueryCache :=
  let (u,e,hx,hy,hz) := cells
  let c₁ := c.cacheQuery (chainInput p k i s₀ (u 0)) (split.symm (u 1,hx))
  let c₂ := c₁.cacheQuery (chainInput p k i s₁ (u 1)) (split.symm (u 2,hy))
  (e,c₂.cacheQuery (chainInput p k i s₂ (u 2)) (split.symm (e,hz)))

/-- Sampling a uniform chain start and running the real chain from a cold cache has the
same joint law as independent uniform predecessors, endpoint and high bits installed at
the physical hash addresses. Later computations may use the entire resulting cache. -/
theorem chain_factorization (p : PublicParameter) (k : LeafIndex) (i : ChainIndex)
    (c : HashSpec.QueryCache) (cold : ∀ s v, c (chainInput p k i s v) = none) :
    (do let start ← $ᵗ Digest
        (simulateQ randomOracle (chainWalkWithHash p k i 0 3 start)).run c) =ᵈ
      installChain p k i c <$> ($ᵗ ((Fin 3 → Digest) × ChainRest)) := by
  have draws : (do let start ← $ᵗ Digest
                   (simulateQ randomOracle (chainWalkWithHash p k i 0 3 start)).run c) =
      (fun raw ↦ installChain p k i c (splitChain raw)) <$> ($ᵗ RawChain) := by
    simp_rw [run_chain_eq_sample p k i _ c cold]
    simp only [sampleChain, SampleableType.uniformSample_prod_eq_bind, map_bind, map_pure,
      bind_assoc, pure_bind]
    repeat' (apply bind_congr; intro)
    simp [installChain,splitChain]
    exact ⟨rfl,rfl⟩
  rw [draws, ← Function.comp_def (g := splitChain) (f := installChain p k i c), ← Functor.map_map]
  exact (SampleableType.map_uniformSample_evalDistEq_of_bijective splitChain.bijective).map _

private def putVisible (depth step : Nat) (c : HashSpec.QueryCache) (key : HashInput)
    (reply : HashOutput) : HashSpec.QueryCache :=
  if depth ≤ step then c.cacheQuery key reply else c

/-- The cache available after a signer discloses the suffix starting at `depth`.
Depth three leaves all three edges concealed. A visible edge returns its full raw reply. -/
def suffixCache (p : PublicParameter) (k : LeafIndex) (i : ChainIndex)
    (c : HashSpec.QueryCache) (depth : Fin 4) (u : Fin 3 → Digest) (r : ChainRest) :
    HashSpec.QueryCache :=
  let (e,hx,hy,hz) := r
  let c₁ := putVisible depth 0 c (chainInput p k i s₀ (u 0)) (split.symm (u 1,hx))
  let c₂ := putVisible depth 1 c₁ (chainInput p k i s₁ (u 1)) (split.symm (u 2,hy))
  putVisible depth 2 c₂ (chainInput p k i s₂ (u 2)) (split.symm (e,hz))

private theorem lookup_visible (depth step : Nat) (a b : HashSpec.QueryCache)
    (key input : HashInput) (reply : HashOutput) (prev : a input = b input)
    (avoid : step < depth → input ≠ key) :
    (a.cacheQuery key reply) input = (putVisible depth step b key reply) input := by
  by_cases visible : depth ≤ step
  · by_cases same : input = key
    · subst input
      simp [putVisible, visible]
    · simpa [putVisible, visible, QueryCache.cacheQuery_of_ne _ _ same] using prev
  · simpa [putVisible, visible, QueryCache.cacheQuery_of_ne _ _ (avoid (by omega))] using prev

/-- Away from still-concealed edge inputs, looking up a physical hash query in the suffix
cache gives exactly the fully installed result, including the high bits of the answer. -/
theorem lookup_suffix (p : PublicParameter) (k : LeafIndex) (i : ChainIndex)
    (c : HashSpec.QueryCache) (depth : Fin 4) (u : Fin 3 → Digest) (r : ChainRest)
    (input : HashInput) (avoid : ∀ s : Fin 3, s.val < depth.val → input ≠ chainInput p k i s (u s)) :
    (installChain p k i c (u,r)).2 input = suffixCache p k i c depth u r input := by
  rcases r with ⟨e,hx,hy,hz⟩
  apply lookup_visible _ _ _ _ _ _ _ _ (avoid 2)
  apply lookup_visible _ _ _ _ _ _ _ _ (avoid 1)
  exact lookup_visible _ _ _ _ _ _ _ rfl (avoid 0)

/-- The suffix cache depends only on disclosed positions. This covers the successor
digest inside every visible raw reply as well as the digest in each query input. -/
theorem suffixCache_congr (p : PublicParameter) (k : LeafIndex) (i : ChainIndex)
    (c : HashSpec.QueryCache) (depth : Fin 4) (u v : Fin 3 → Digest) (r : ChainRest)
    (same : ∀ s : Fin 3, depth.val ≤ s.val → u s = v s) :
    suffixCache p k i c depth u r = suffixCache p k i c depth v r := by
  rcases r with ⟨e,hx,hy,hz⟩
  fin_cases depth
  · have h : u = v := funext fun s ↦ same s (Nat.zero_le _)
    rw [h]
  · let build (x y : Digest) := (c.cacheQuery (chainInput p k i s₁ x) (split.symm (y,hy))).cacheQuery
        (chainInput p k i s₂ y) (split.symm (e,hz))
    exact congrArg₂ build (same 1 (by decide)) (same 2 (by decide))
  · exact congrArg (fun y ↦ c.cacheQuery (chainInput p k i s₂ y) (split.symm (e,hz))) (same 2 (by decide))
  · rfl

end LeanXmss.VerifierWitness
end
