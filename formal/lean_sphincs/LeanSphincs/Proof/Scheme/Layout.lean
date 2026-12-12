module

public import LeanSphincs.Proof.Scheme.Bytes
public import LeanSphincs.Proof.Scheme.Lemmas

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! The signature's byte layout: the randomizer, per FORS tree the secret and the `a` path nodes,
then per layer from the bottom up the counter (big-endian), the chain values and the path. -/

namespace leanSphincs

variable [Params]

/-- One tree's opening: the secret, then the path. -/
def serializeTree (opening : TreeOpening) : List UInt8 :=
  bytesLE hashBytes opening.secret ++ (List.ofFn opening.path).flatMap (bytesLE hashBytes)

/-- One layer: the counter (big-endian), the `v` chain values, the path. -/
def serializeLayer {lay : Layer} (part : LayerSignature lay) : List UInt8 :=
  bytesBE 4 part.counter ++ (List.ofFn part.chainValues).flatMap (bytesLE hashBytes) ++
    (List.ofFn part.path).flatMap (bytesLE hashBytes)

def serializeSignature (signature : Signature) : List UInt8 :=
  bytesBE hashBytes signature.randomness ++
  (List.ofFn fun κ : FTree => serializeTree (signature.fors κ)).flatten ++
  (List.ofFn fun k : Fin numLayers => serializeLayer (signature.layers (layerUp k.val))).flatten

theorem digest_vector_length {n : Nat} (values : Fin n → Digest) :
    ((List.ofFn values).flatMap (bytesLE hashBytes)).length = n * hashBytes := by
  simp [List.length_flatMap, bytesLE_length, List.sum_ofFn]

theorem serializeTree_length (opening : TreeOpening) :
    (serializeTree opening).length = hashBytes * (forsHeight + 1) := by
  simp only [serializeTree, List.length_append, bytesLE_length, digest_vector_length]
  ring

theorem serializeLayer_length {lay : Layer} (part : LayerSignature lay) :
    (serializeLayer part).length = 4 + hashBytes * numChains + hashBytes * layerHeight lay := by
  simp only [serializeLayer, List.length_append, bytesBE_length, digest_vector_length]
  ring

theorem sum_layerHeight : ∑ lay : Layer, layerHeight lay = totalHeight := by
  have h1 := Params.lower_le
  have h2 := Params.numLayers_pos
  have hmax : lowerHeight ≤ maxLayerHeight := by
    unfold maxLayerHeight
    have : lowerHeight * numLayers = lowerHeight * (numLayers - 1) + lowerHeight := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega
  have hsplit : ∀ lay : Layer, layerHeight lay =
      lowerHeight + (if lay = topLayer then maxLayerHeight - lowerHeight else 0) := by
    intro lay
    unfold layerHeight
    by_cases h : lay.val = 0
    · have hl : lay = topLayer := Fin.ext h
      rw [ite_eq_left h, ite_eq_left hl]
      omega
    · have hl : lay ≠ topLayer := fun e => h (congrArg Fin.val e)
      rw [ite_eq_right h, ite_eq_right hl, Nat.add_zero]
  rw [Finset.sum_congr rfl fun lay _ => hsplit lay, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  unfold maxLayerHeight at hmax ⊢
  have : lowerHeight * numLayers = lowerHeight * (numLayers - 1) + lowerHeight := by
    rw [← Nat.mul_succ]; congr 1; omega
  rw [Nat.mul_comm numLayers lowerHeight]
  omega

theorem layerUp_bijective : Function.Bijective fun k : Fin numLayers => layerUp k.val := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b h => ?_, rfl⟩
  have h := congrArg Fin.val h
  simp only [layerUp] at h
  have := a.isLt; have := b.isLt
  exact Fin.ext (by omega)

/-- Every signature, malformed or not, serializes to `n + n k (a + 1) + (4 + n v) d + n h` bytes
(`d` layers): 5,646. -/
theorem signature_size (signature : Signature) :
    (serializeSignature signature).length =
      hashBytes + hashBytes * forsTrees * (forsHeight + 1) + (4 + hashBytes * numChains) * numLayers +
        hashBytes * totalHeight := by
  simp only [serializeSignature, List.length_append, bytesBE_length, List.length_flatten,
    List.map_ofFn, Function.comp_def, serializeTree_length, serializeLayer_length, List.sum_ofFn,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum,
    Function.Bijective.sum_comp layerUp_bijective (fun lay => layerHeight lay), sum_layerHeight]
  ring

end leanSphincs
