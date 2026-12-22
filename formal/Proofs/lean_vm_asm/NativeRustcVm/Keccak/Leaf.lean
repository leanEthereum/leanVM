module

public import NativeRustcVm.Keccak.Words

/-!
# A leaf's hash, as `keccak256_words` computes it

`query_openings` hashes leaf `k` of its rows by `keccak256_words(width, 8 width, |i|
rows.leaf_word(k, i))`: the model's `hashWords (rows.leafAt k)` (`hashWords_leafAt`). Its four
words are the first lanes of `finalState` (`keccak256Words_toList`).
-/

namespace NativeRustcVm.Keccak

open LeanVM.Semantics NativeVm.Model

public section

/-- **A leaf's hash** is `keccak256_words` of its words. -/
theorem hashWords_leafAt (r : RowsW) (k : Nat) :
    hashWords (r.leafAt k) =
      keccak256Words (r.zeros + r.row) (8 * (r.zeros + r.row)) (r.leafWord k) := by
  have h := hashWords_eq (r.leafAt k).toList
  rw [Array.toArray_toList, Array.length_toList,
    show (r.leafAt k).size = r.zeros + r.row by simp [RowsW.leafAt]] at h
  have hf : (fun i ↦ if i < r.zeros + r.row then (r.leafAt k).toList.getD i 0 else 0) =
      fun i ↦ if i < r.zeros + r.row then r.leafWord k i else 0 := by
    funext i
    split
    · rename_i hi
      rw [List.getD_eq_getElem?_getD, Array.getElem?_toList,
        Array.getElem?_eq_getElem (by simp [RowsW.leafAt]; omega)]
      simp [RowsW.leafAt]
    · rfl
  rw [h, keccak256Words, keccak256Words, hf]

/-- `keccak256_words`' four words: the first lanes of the final state. -/
theorem keccak256Words_toList (count len : Nat) (word : Nat → UInt64) :
    (keccak256Words count len word).toList =
      let F := finalState (fun i ↦ if i < count then word i else 0) len
      [Keccak.lane F 0, Keccak.lane F 1, Keccak.lane F 2, Keccak.lane F 3] := by
  simp [keccak256Words, Vector.toList_ofFn]

end

end NativeRustcVm.Keccak
