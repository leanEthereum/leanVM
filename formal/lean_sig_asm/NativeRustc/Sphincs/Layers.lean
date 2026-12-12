module

public import NativeRustc.Sphincs.Spec

/-!
# A layer of `verify`'s loop is the statement's `verifyLayer`

On a layer's bytes `s` (`wotsLeaf` of its counter and chain values, then `tree_fold` up its path),
the statement's `verifyLayer` is `verify`'s step (`verifyLayer_eq`); on the layer of a signature
parsed from raw bytes, the fields are slices of the signature (`verifyLayer_fromBytes`).
-/

@[expose] public section

namespace NativeRustc.Sphincs

open NativeRustc.Keccak Native.Keccak

theorem slice_take (s : List UInt8) (n a m : Nat) (h : a + m ≤ n) :
    slice (s.take n) a m = slice s a m := by
  simp only [slice, List.drop_take, List.take_take]
  congr 1
  omega

/-- **The statement's `verifyLayer`** on a layer's `652 + 18 h` bytes is `verify`'s step: the
one-time leaf of the counter and the chain values, folded up the path. -/
theorem verifyLayer_eq (P : List UInt8) {idx : UInt64} {index : Nat} (h : idx.toNat = index)
    {l : Nat} (hl : l < 3) (M s : List UInt8) (hs : s.length = 652 + 18 * layerHeights.getD l 0) :
    Id.run (_root_.Sphincs.verifyLayer (m := Id) LeanVM.Semantics.keccakF1600 P index l M s) =
      (wotsLeaf P (OtsKey.ofIndex l idx) M (be32Of (s.take 4))
        ((List.range 36).map fun i ↦ slice s (4 + 18 * i) 18)).map fun lf ↦
        treeFold P (OtsKey.ofIndex l idx) lf.2
          ((List.range (layerHeights.getD l 0)).map fun z ↦ slice s (652 + 18 * z) 18) := by
  have hk := isKey_ofIndex hl h
  have h652 : (s.take 652).length = 652 := by simp; omega
  have hw := wotsLeaf_eq P hk M (s.take 652) h652
  have hs4 : (s.take 652).take 4 = s.take 4 := by simp [List.take_take]
  have hws : ((List.range 36).map fun i ↦ slice (s.take 652) (4 + 18 * i) 18) =
      (List.range 36).map fun i ↦ slice s (4 + 18 * i) 18 := by
    refine List.map_congr_left fun i hi ↦ ?_
    rw [List.mem_range] at hi
    exact slice_take s 652 _ _ (by omega)
  have hc : 4 + _root_.Sphincs.chainCount * _root_.Sphincs.valueBytes = 652 := rfl
  have hv : _root_.Sphincs.valueBytes = 18 := rfl
  have hpath : _root_.Sphincs.chunks (List.drop 652 s) 18 =
      (List.range (layerHeights.getD l 0)).map fun z ↦ slice s (652 + 18 * z) 18 := by
    rw [chunks_eq _ (n := layerHeights.getD l 0) (by omega) (by rw [List.length_drop]; omega)]
    refine List.map_congr_left fun z _ ↦ ?_
    simp only [slice, List.drop_drop]
  unfold _root_.Sphincs.verifyLayer
  simp only [Id.run_bind]
  rw [hc, hv, hw, hs4, hws]
  cases hl' : wotsLeaf P (OtsKey.ofIndex l idx) M (be32Of (s.take 4))
      ((List.range 36).map fun i ↦ slice s (4 + 18 * i) 18) with
  | none => rfl
  | some lf =>
    simp only [Option.map_some, Id.run_map]
    rw [treeFold_eq P hk, hpath]

end NativeRustc.Sphincs
