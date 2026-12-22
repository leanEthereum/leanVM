module

public import NativeRustc.Sphincs.Layers
public import Bridge.Native.Sphincs.Layout

/-!
# `sphincs_verify` is leanSPHINCS verification

The Rust model of `sphincs_verify` on raw byte buffers (`sphincsVerifyBytes`) is the statement's
verification for every 40-byte key, 40-byte message and 6772-byte signature
(`sphincsVerifyBytes_eq_verify`): the parsed signature's layers are slices of the bytes
(`layerRoot_fromBytes`), and the digest, FORS and the three layers are the statement's
(`layersFrom_eq`).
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
  have h2 : (f 2).length = 20 := hf 2 (by omega)
  simp only [show List.range 3 = [0, 1, 2] from rfl, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at *
  interval_cases l
  · exact List.take_left' h0
  · rw [show (layerHeights.take 1).sum = 5 from rfl, List.drop_left' h0]
    exact List.take_left' h1
  · rw [show (layerHeights.take 2).sum = 5 + 5 from rfl, ← List.drop_drop, List.drop_left' h0,
      List.drop_left' h1]
    exact List.take_of_length_le (by rw [h2]; exact le_refl 20)

/-- **A parsed signature's path** for layer `l` is slices of the bytes. -/
theorem path_fromBytes (sb : List UInt8) {l : Nat} (hl : l < 3) :
    (Signature.fromBytes sb).path l =
      (List.range (layerHeights.getD l 0)).map fun z ↦ slice sb (sigLayerOff l + 804 + 20 * z) 20 := by
  rw [Signature.path, Signature.fromBytes]
  exact path_flatMap (fun k ↦ (List.range (layerHeights.getD k 0)).map fun z ↦
    slice sb (sigLayerOff k + 804 + 20 * z) 20) (fun k _ ↦ by simp) hl

/-- **The statement's `layerRoot`** on layer `l`'s bytes of the signature `sb` is `verify`'s step
on the parsed signature's layer. -/
theorem layerRoot_fromBytes (P : List UInt8) {idx : UInt64} {index : Nat} (h : idx.toNat = index)
    {l : Nat} (hl : l < 3) (sb : List UInt8) (hsb : sb.length = 6772) (M : List UInt8) :
    _root_.Sphincs.layerRoot P index l M (slice sb (sigLayerOff l) (804 + 20 * layerHeights.getD l 0)) =
      (wotsLeaf P (OtsKey.ofIndex l idx) M
        ((Signature.fromBytes sb).layers.getD l ⟨0, []⟩).counter
        ((Signature.fromBytes sb).layers.getD l ⟨0, []⟩).wots).map fun lf ↦
        treeFold P (OtsKey.ofIndex l idx) lf.2 ((Signature.fromBytes sb).path l) := by
  have hle := sigLayerOff_le hl
  have hL : (slice sb (sigLayerOff l) (804 + 20 * layerHeights.getD l 0)).length =
      804 + 20 * layerHeights.getD l 0 := length_slice (by omega)
  rw [layerRoot_eq P h hl M _ (by omega), SigMemBytes.layers_getD sb hl, path_fromBytes sb hl,
    take_slice, show min 4 (804 + 20 * layerHeights.getD l 0) = 4 by omega]
  have hw : ((List.range 40).map fun i ↦
      slice (slice sb (sigLayerOff l) (804 + 20 * layerHeights.getD l 0)) (4 + 20 * i) 20) =
      (List.range 40).map fun i ↦ slice sb (sigLayerOff l + 4 + 20 * i) 20 := by
    refine List.map_congr_left fun i hi ↦ ?_
    rw [List.mem_range] at hi
    rw [slice_slice _ _ _ _ _ (by omega), Nat.add_assoc]
  have hp : ((List.range (layerHeights.getD l 0)).map fun z ↦
      slice (slice sb (sigLayerOff l) (804 + 20 * layerHeights.getD l 0)) (804 + 20 * z) 20) =
      (List.range (layerHeights.getD l 0)).map fun z ↦ slice sb (sigLayerOff l + 804 + 20 * z) 20 := by
    refine List.map_congr_left fun z hz ↦ ?_
    rw [List.mem_range] at hz
    rw [slice_slice _ _ _ _ _ (by omega), Nat.add_assoc]
  rw [hw, hp]

/-- **The statement's layer** `l` of a signature is a slice of its bytes. -/
theorem layer_eq (sig : Vector UInt8 _root_.Sphincs.signatureByteCount) {l : Nat} (hl : l < 3) :
    (⟨sig⟩ : _root_.Sphincs.Signature).layer l =
      slice sig.toList (sigLayerOff l) (804 + 20 * layerHeights.getD l 0) := by
  interval_cases l <;> rfl

/-- **`verify`'s loop over the layers** is the statement's, layer by layer from `M`. -/
theorem layersFrom_eq (P : List UInt8) {idx : UInt64} {index : Nat} (h : idx.toNat = index)
    (sig : Vector UInt8 _root_.Sphincs.signatureByteCount) :
    ∀ (layers : List Nat), (∀ l ∈ layers, l < 3) → ∀ M : List UInt8,
      layersFrom P idx (Signature.fromBytes sig.toList) layers M =
        layers.foldlM (fun M l ↦ _root_.Sphincs.layerRoot P index l M
          ((⟨sig⟩ : _root_.Sphincs.Signature).layer l)) M
  | [], _, _ => rfl
  | l :: layers, hls, M => by
    have hl := hls l List.mem_cons_self
    rw [layersFrom, List.foldlM_cons, layer_eq sig hl,
      layerRoot_fromBytes P h hl _ (by simp; rfl) M]
    cases wotsLeaf P (OtsKey.ofIndex l idx) M
        ((Signature.fromBytes sig.toList).layers.getD l ⟨0, []⟩).counter
        ((Signature.fromBytes sig.toList).layers.getD l ⟨0, []⟩).wots with
    | none => rfl
    | some lf =>
      exact layersFrom_eq P h sig layers (fun l' hl' ↦ hls l' (List.mem_cons_of_mem _ hl')) _

/-- **`sphincs_verify` is leanSPHINCS verification**: on the raw bytes of a key, a message and a
signature, the Rust model is the statement's `verify`. -/
theorem sphincsVerifyBytes_eq_verify (pk msg : Vector UInt8 40)
    (sig : Vector UInt8 _root_.Sphincs.signatureByteCount) :
    sphincsVerifyBytes pk.toList msg.toList sig.toList =
      _root_.Sphincs.verify ⟨pk⟩ ⟨msg⟩ ⟨sig⟩ := by
  have hseed : (⟨pk⟩ : _root_.Sphincs.PublicKey).seed = pk.toList.take 20 := rfl
  have hroot : (⟨pk⟩ : _root_.Sphincs.PublicKey).root = pk.toList.drop 20 := rfl
  have hrand : (⟨sig⟩ : _root_.Sphincs.Signature).randomizer =
      (Signature.fromBytes sig.toList).randomizer := by
    rw [_root_.Sphincs.Signature.randomizer, SigMemBytes.sig_randomizer]
    simp [slice, _root_.HashSig.valueBytes]
  have hfors : (⟨sig⟩ : _root_.Sphincs.Signature).forsOpenings =
      _root_.HashSig.chunks _root_.Sphincs.forsTreeCount _root_.Sphincs.forsOpeningBytes
        (sig.toList.drop _root_.HashSig.valueBytes) := rfl
  have hlayers : List.range _root_.Sphincs.layerHeights.length = [0, 1, 2] := rfl
  unfold sphincsVerifyBytes verify messageDigest
  simp only [_root_.Sphincs.verify, hseed, hroot, hrand, hfors, hlayers, messageDigest_eq,
    PublicKey.fromBytes]
  have hlen : (digestFields (hMsg (Signature.fromBytes sig.toList).randomizer (pk.toList.take 20)
      (pk.toList.drop 20) msg.toList)).2.length = 17 := by
    simp [digestFields]
  generalize digestFields (hMsg (Signature.fromBytes sig.toList).randomizer (pk.toList.take 20)
    (pk.toList.drop 20) msg.toList) = d at hlen ⊢
  rcases hpos : _root_.Sphincs.position d.1.toNat 0 with ⟨tree, leaf⟩
  have hk : IsKey (OtsKey.ofIndex 0 d.1) 0 tree leaf := by
    simpa only [hpos] using isKey_ofIndex (l := 0) (by omega) (rfl : d.1.toNat = d.1.toNat)
  simp only [forsRecover_eq _ hk d.2 hlen,
    ← layersFrom_eq (pk.toList.take 20) (rfl : d.1.toNat = d.1.toNat) sig [0, 1, 2] (by native_decide)]
  cases layersFrom (pk.toList.take 20) d.1 (Signature.fromBytes sig.toList) [0, 1, 2]
      (forsRecover (pk.toList.take 20) d.1 d.2 (Signature.fromBytes sig.toList).fors) <;> rfl

end NativeRustc.Sphincs
