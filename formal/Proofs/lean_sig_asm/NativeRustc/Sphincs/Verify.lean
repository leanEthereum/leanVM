module

public import NativeRustc.Sphincs.Layers
public import Bridge.Native.Sphincs.Layout

/-!
# `sphincs_verify` is leanSPHINCS verification

The Rust model of `sphincs_verify` on raw byte buffers (`sphincsVerifyBytes`) is the statement's
verification on bytes for every 36-byte key, 36-byte message and 5646-byte signature
(`sphincsVerifyBytes_eq_verifyWithKeccak`): the parsed signature's layers are slices of the bytes
(`verifyLayer_fromBytes`), and the digest, FORS and the three layers are the statement's.
-/

@[expose] public section

namespace NativeRustc.Sphincs

open NativeRustc.Keccak Native.Keccak

/-- Layer `l`'s nodes of the three layers' paths, one after the other. -/
theorem path_flatMap {α : Type} (f : Nat → List α)
    (hf : ∀ k, k < 3 → (f k).length = layerHeights.getD k 0) {l : Nat} (hl : l < 3) :
    (((List.range 3).flatMap f).drop (layerHeights.take l).sum).take (layerHeights.getD l 0) =
      f l := by
  have h0 : (f 0).length = 5 := hf 0 (by omega)
  have h1 : (f 1).length = 5 := hf 1 (by omega)
  have h2 : (f 2).length = 18 := hf 2 (by omega)
  simp only [show List.range 3 = [0, 1, 2] from rfl, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at *
  interval_cases l
  · exact List.take_left' h0
  · rw [show (layerHeights.take 1).sum = 5 from rfl, List.drop_left' h0]
    exact List.take_left' h1
  · rw [show (layerHeights.take 2).sum = 5 + 5 from rfl, ← List.drop_drop, List.drop_left' h0,
      List.drop_left' h1]
    exact List.take_of_length_le (by rw [h2]; exact le_refl 18)

/-- **A parsed signature's path** for layer `l` is slices of the bytes. -/
theorem path_fromBytes (sb : List UInt8) {l : Nat} (hl : l < 3) :
    (Signature.fromBytes sb).path l =
      (List.range (layerHeights.getD l 0)).map fun z ↦ slice sb (sigLayerOff l + 652 + 18 * z) 18 := by
  rw [Signature.path, Signature.fromBytes]
  exact path_flatMap (fun k ↦ (List.range (layerHeights.getD k 0)).map fun z ↦
    slice sb (sigLayerOff k + 652 + 18 * z) 18) (fun k _ ↦ by simp) hl

/-- **The statement's `verifyLayer`** on layer `l`'s bytes of the signature `sb` is `verify`'s
step on the parsed signature's layer. -/
theorem verifyLayer_fromBytes (P : List UInt8) {idx : UInt64} {index : Nat} (h : idx.toNat = index)
    {l : Nat} (hl : l < 3) (sb : List UInt8) (hsb : sb.length = 5646) (M : List UInt8) :
    Id.run (_root_.Sphincs.verifyLayer (m := Id) LeanVM.Semantics.keccakF1600 P index l M
      (slice sb (sigLayerOff l) (652 + 18 * layerHeights.getD l 0))) =
      (wotsLeaf P (OtsKey.ofIndex l idx) M
        ((Signature.fromBytes sb).layers.getD l ⟨0, []⟩).counter
        ((Signature.fromBytes sb).layers.getD l ⟨0, []⟩).wots).map fun lf ↦
        treeFold P (OtsKey.ofIndex l idx) lf.2 ((Signature.fromBytes sb).path l) := by
  have hle := sigLayerOff_le hl
  have hL : (slice sb (sigLayerOff l) (652 + 18 * layerHeights.getD l 0)).length =
      652 + 18 * layerHeights.getD l 0 := length_slice (by omega)
  rw [verifyLayer_eq P h hl M _ hL, SigMemBytes.layers_getD sb hl, path_fromBytes sb hl, take_slice,
    show min 4 (652 + 18 * layerHeights.getD l 0) = 4 by omega]
  have hw : ((List.range 36).map fun i ↦
      slice (slice sb (sigLayerOff l) (652 + 18 * layerHeights.getD l 0)) (4 + 18 * i) 18) =
      (List.range 36).map fun i ↦ slice sb (sigLayerOff l + 4 + 18 * i) 18 := by
    refine List.map_congr_left fun i hi ↦ ?_
    rw [List.mem_range] at hi
    rw [slice_slice _ _ _ _ _ (by omega), Nat.add_assoc]
  have hp : ((List.range (layerHeights.getD l 0)).map fun z ↦
      slice (slice sb (sigLayerOff l) (652 + 18 * layerHeights.getD l 0)) (652 + 18 * z) 18) =
      (List.range (layerHeights.getD l 0)).map fun z ↦ slice sb (sigLayerOff l + 652 + 18 * z) 18 := by
    refine List.map_congr_left fun z hz ↦ ?_
    rw [List.mem_range] at hz
    rw [slice_slice _ _ _ _ _ (by omega), Nat.add_assoc]
  rw [hw, hp]

/-- **`sphincs_verify` on raw bytes** is the statement's `verifyBytes`, for a 36-byte key, a
36-byte message and a 5646-byte signature. -/
theorem sphincsVerifyBytes_eq_verifyBytes (pk msg sb : List UInt8) (hpk : pk.length = 36)
    (hmsg : msg.length = 36) (hsb : sb.length = 5646) :
    sphincsVerifyBytes pk msg sb =
      Id.run (_root_.Sphincs.verifyBytes (m := Id) LeanVM.Semantics.keccakF1600 pk msg sb) := by
  have hc : ¬(pk.length ≠ 2 * 18 ∨ msg.length ≠ 36 ∨
      sb.length ≠ _root_.Sphincs.signatureByteCount) := by
    simp only [hpk, hmsg, hsb]
    decide
  have hv : _root_.Sphincs.valueBytes = 18 := rfl
  unfold _root_.Sphincs.verifyBytes
  simp only [hv, hc, ↓reduceIte, Id.run_bind]
  have hrand : (Signature.fromBytes sb).randomizer = sb.take 18 := by
    simp [Signature.fromBytes, slice]
  rw [messageDigest_eq]
  unfold sphincsVerifyBytes verify messageDigest
  simp only [hrand, PublicKey.fromBytes]
  have hlen : (digestFields (hMsg (sb.take 18) (pk.take 18) (pk.drop 18) msg)).2.length = 16 := by
    simp [digestFields]
  generalize digestFields (hMsg (sb.take 18) (pk.take 18) (pk.drop 18) msg) = d at hlen ⊢
  have e3 : _root_.Sphincs.forsTreeCount * (_root_.Sphincs.forsTreeHeight + 1) * 18 = 3168 := rfl
  have e3186 : 18 + 3168 = 3186 := rfl
  have e742 : 4 + _root_.Sphincs.chainCount * 18 + 5 * 18 = 742 := rfl
  have e0 : List.take 742 (List.drop 3186 sb) =
      slice sb (sigLayerOff 0) (652 + 18 * layerHeights.getD 0 0) := rfl
  have e1 : List.take 742 (List.drop 742 (List.drop 3186 sb)) =
      slice sb (sigLayerOff 1) (652 + 18 * layerHeights.getD 1 0) := by
    rw [List.drop_drop]; rfl
  have e2 : List.drop 742 (List.drop 742 (List.drop 3186 sb)) =
      slice sb (sigLayerOff 2) (652 + 18 * layerHeights.getD 2 0) := by
    rw [List.drop_drop, List.drop_drop]
    exact (List.take_of_length_le (by rw [show layerHeights.getD 2 0 = 18 from rfl]; simp; omega)).symm
  simp only [e3, e742, e3186, e0, e1, e2,
    forsRecover_eq (pk.take 18) (rfl : d.1.toNat = d.1.toNat) d.2 hlen sb hsb,
    verifyLayer_fromBytes (pk.take 18) (rfl : d.1.toNat = d.1.toNat) (by decide : 0 < 3) sb hsb,
    layersFrom]
  generalize forsRecover (List.take 18 pk) d.1 d.2 (Signature.fromBytes sb).fors = M0
  generalize hA : wotsLeaf (List.take 18 pk) (OtsKey.ofIndex 0 d.1) M0
    ((Signature.fromBytes sb).layers.getD 0 { counter := 0, wots := [] }).counter
    ((Signature.fromBytes sb).layers.getD 0 { counter := 0, wots := [] }).wots = A
  cases A with
  | none => rfl
  | some p0 =>
    simp only [Option.bind_some, Option.map_some, Id.run_bind,
      verifyLayer_fromBytes (pk.take 18) (rfl : d.1.toNat = d.1.toNat) (by decide : 1 < 3) sb hsb]
    generalize hB : wotsLeaf (List.take 18 pk) (OtsKey.ofIndex 1 d.1)
      (treeFold (List.take 18 pk) (OtsKey.ofIndex 0 d.1) p0.2 ((Signature.fromBytes sb).path 0))
      ((Signature.fromBytes sb).layers.getD 1 { counter := 0, wots := [] }).counter
      ((Signature.fromBytes sb).layers.getD 1 { counter := 0, wots := [] }).wots = B
    cases B with
    | none => rfl
    | some p1 =>
      simp only [Option.bind_some, Option.map_some, Id.run_bind,
        verifyLayer_fromBytes (pk.take 18) (rfl : d.1.toNat = d.1.toNat) (by decide : 2 < 3) sb hsb]
      generalize hC : wotsLeaf (List.take 18 pk) (OtsKey.ofIndex 2 d.1)
        (treeFold (List.take 18 pk) (OtsKey.ofIndex 1 d.1) p1.2 ((Signature.fromBytes sb).path 1))
        ((Signature.fromBytes sb).layers.getD 2 { counter := 0, wots := [] }).counter
        ((Signature.fromBytes sb).layers.getD 2 { counter := 0, wots := [] }).wots = C
      cases C with
      | none => rfl
      | some p2 => rfl

/-- **`sphincs_verify` is leanSPHINCS verification**: on the raw bytes of a key, a message and a
signature, the Rust model is the statement's `verifyWithKeccak`. -/
theorem sphincsVerifyBytes_eq_verifyWithKeccak (pk msg : Vector UInt8 36)
    (sig : Vector UInt8 _root_.Sphincs.signatureByteCount) :
    sphincsVerifyBytes pk.toList msg.toList sig.toList =
      _root_.Sphincs.verifyWithKeccak ⟨pk⟩ ⟨msg⟩ ⟨sig⟩ :=
  sphincsVerifyBytes_eq_verifyBytes _ _ _ (by simp) (by simp)
    (by rw [Vector.length_toList]; rfl)

end NativeRustc.Sphincs
