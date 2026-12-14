module

public import NativeRustc.Sphincs.Spec

/-!
# A layer of `verify`'s loop is the statement's `layerRoot`

On a layer's bytes `s` (`wotsLeaf` of its counter and chain values, then `tree_fold` up its path),
the statement's `layerRoot` is `verify`'s step (`layerRoot_eq`); on the layer of a signature
parsed from raw bytes, the fields are slices of the signature (`layerRoot_fromBytes`).
-/

@[expose] public section

namespace NativeRustc.Sphincs

open NativeRustc.Keccak Native.Keccak

theorem slice_take (s : List UInt8) (n a m : Nat) (h : a + m ≤ n) :
    slice (s.take n) a m = slice s a m := by
  simp only [slice, List.drop_take, List.take_take]
  congr 1
  omega

/-- **The statement's `layerRoot`** on a layer's bytes is `verify`'s step: the one-time leaf of the
counter and the chain values, folded up the path. -/
theorem layerRoot_eq (P : List UInt8) {idx : UInt64} {index : Nat} (h : idx.toNat = index)
    {l : Nat} (hl : l < 3) (M s : List UInt8) (hs : 4 ≤ s.length) :
    _root_.Sphincs.layerRoot P index l M s =
      (wotsLeaf P (OtsKey.ofIndex l idx) M (be32Of (s.take 4))
        ((List.range 36).map fun i ↦ slice s (4 + 18 * i) 18)).map fun lf ↦
        treeFold P (OtsKey.ofIndex l idx) lf.2
          ((List.range (layerHeights.getD l 0)).map fun z ↦ slice s (652 + 18 * z) 18) := by
  have hheight : _root_.Sphincs.layerHeights.getD l 0 = layerHeights.getD l 0 := rfl
  have hpath : _root_.HashSig.chunks (_root_.Sphincs.layerHeights.getD l 0) _root_.HashSig.valueBytes
      (s.drop (4 + _root_.Sphincs.chainCount * _root_.HashSig.valueBytes)) =
      (List.range (layerHeights.getD l 0)).map fun z ↦ slice s (652 + 18 * z) 18 := by
    rw [chunks_eq_slices, hheight]
    simp only [slice, List.drop_drop, _root_.HashSig.valueBytes, _root_.Sphincs.chainCount]
  rcases hpos : _root_.Sphincs.position index l with ⟨tree, leaf⟩
  have hk : IsKey (OtsKey.ofIndex l idx) l tree leaf := by
    simpa only [hpos] using isKey_ofIndex hl h
  have hsnd : ∀ (o : Option (List UInt8 × List UInt8)) (f : List UInt8 → List UInt8),
      o.map (fun lf ↦ f lf.2) = (o.map Prod.snd).map f := fun o _ ↦ by cases o <;> rfl
  rw [hsnd _ (fun v ↦ treeFold P (OtsKey.ofIndex l idx) v
    ((List.range (layerHeights.getD l 0)).map fun z ↦ slice s (652 + 18 * z) 18)), wotsLeaf_eq P hk M s hs]
  simp only [_root_.Sphincs.layerRoot, hpos, hpath]
  split_ifs <;> simp [treeFold_eq P hk]

end NativeRustc.Sphincs
