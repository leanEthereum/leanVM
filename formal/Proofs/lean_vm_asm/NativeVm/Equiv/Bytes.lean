module

public import NativeVm.Model.Transcript
public import Mathlib.Tactic.Ring

/-!
# The proof's bytes: the model's reads are the statement's

A little-endian word reads only its eight bytes (`littleEndianLane_congr`), so the model's `wordAt`
at `8 i` is the statement's `littleEndianLane … i` (`wordAt_eq`), and a word taken off the front is
`wordAt` there (`takeWord_eq`). Then each of the statement's reads is the model's: a scalar off the
front (`takeScalar_eq`, `takeDigest_eq`), `n` words (`takeWords_eq`), the last `n` bytes
(`takeBytesBack`, the model's `back`), a digest (`takeDigestBack_eq`) and a row (`takeRowBack_eq`).
-/

@[expose] public section

namespace NativeVm.Equiv

open NativeVm.Model LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

/-- A little-endian word reads its eight bytes only. -/
theorem littleEndianLane_congr {l l' : List UInt8} {i i' : ℕ}
    (h : ∀ k < 8, l.getD (8 * i + k) 0 = l'.getD (8 * i' + k) 0) :
    littleEndianLane l i = littleEndianLane l' i' := by
  unfold littleEndianLane
  apply List.foldl_ext
  intro acc k hk
  rw [h k (List.mem_range.mp hk)]

theorem getD_take_of_lt {l : List UInt8} {n k : ℕ} (hk : k < n) :
    (l.take n).getD k 0 = l.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem getD_drop' (l : List UInt8) (n k : ℕ) : (l.drop n).getD k 0 = l.getD (n + k) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- `wordAt` at `8 i` is the statement's word `i`. -/
theorem wordAt_eq (l : List UInt8) (i : ℕ) : wordAt l (8 * i) = littleEndianLane l i := by
  unfold wordAt
  apply littleEndianLane_congr
  intro k _
  rw [getD_drop', Nat.mul_zero, Nat.zero_add]

theorem wordAt_drop (l : List UInt8) (a b : ℕ) : wordAt (l.drop a) b = wordAt l (a + b) := by
  unfold wordAt
  rw [List.drop_drop]

theorem wordAt_take (l : List UInt8) (n start : ℕ) (h : start + 8 ≤ n) :
    wordAt (l.take n) start = wordAt l start := by
  unfold wordAt
  apply littleEndianLane_congr
  intro k hk
  rw [getD_drop', getD_drop', getD_take_of_lt (by omega)]

/-- A word off the front. -/
theorem takeWord_eq (l : List UInt8) :
    takeWord l = if 8 ≤ l.length then some (K.ofLane (wordAt l 0), l.drop 8) else none := by
  unfold takeWord takeBytes
  by_cases h : 8 ≤ l.length
  · have hl : (l.take 8).length = 8 := by simp; omega
    simp only [hl, ↓reduceIte, Option.map_some, h]
    congr 3
    rw [← wordAt_take l 8 0 (by omega)]
    unfold wordAt
    rw [List.drop_zero]
  · simp [h]

/-- A scalar off the front: its three words, if there are 24 bytes. -/
theorem takeScalar_eq (l : List UInt8) :
    takeScalar l = if 24 ≤ l.length then
      some ((⟨wordAt l 0, wordAt l 8, wordAt l 16⟩ : EW).toE, l.drop 24) else none := by
  have enough (n : ℕ) : 8 ≤ (l.drop n).length ↔ n + 8 ≤ l.length := by
    simp only [List.length_drop]
    omega
  simp only [takeScalar, takeWord_eq]
  by_cases h8 : 8 ≤ l.length
  · simp only [h8, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, enough]
    by_cases h16 : 16 ≤ l.length
    · simp only [show (8 : ℕ) + 8 = 16 from rfl, h16, ↓reduceIte, Option.bind_some, List.drop_drop,
        enough, show (16 : ℕ) + 8 = 24 from rfl]
      split
      · simp only [Option.pure_def, wordAt_drop]
        rfl
      · rfl
    · simp [show (8 : ℕ) + 8 = 16 from rfl, h16, show ¬ 24 ≤ l.length by omega]
  · simp [h8, show ¬ 24 ≤ l.length by omega]

private theorem digestWords_eq (l : List UInt8) :
    digestWords l =
      #v[littleEndianLane l 0, littleEndianLane l 1, littleEndianLane l 2, littleEndianLane l 3] := by
  unfold digestWords
  rw [show (0 : ℕ) = 8 * 0 from rfl, show (8 : ℕ) = 8 * 1 from rfl,
    show (16 : ℕ) = 8 * 2 from rfl, show (24 : ℕ) = 8 * 3 from rfl,
    wordAt_eq, wordAt_eq, wordAt_eq, wordAt_eq]

private theorem digestWords_take (l : List UInt8) : digestWords (l.take 32) = digestWords l := by
  simp only [digestWords, wordAt_take _ _ _ (by decide : 0 + 8 ≤ 32),
    wordAt_take _ _ _ (by decide : 8 + 8 ≤ 32), wordAt_take _ _ _ (by decide : 16 + 8 ≤ 32),
    wordAt_take _ _ _ (by decide : 24 + 8 ≤ 32)]

/-- A digest off the front. -/
theorem takeDigest_eq (l : List UInt8) :
    takeDigest l = if 32 ≤ l.length then some (digestWords l, l.drop 32) else none := by
  have enough : (l.take 32).length = 32 ↔ 32 ≤ l.length := by
    simp [List.length_take]
  simp only [takeDigest, takeBytes, enough]
  split
  · simp only [Option.map_some, ← digestWords_eq, digestWords_take]
  · rfl

/-- `n` words off the front, if there are `8 n` bytes. -/
theorem takeWords_eq : ∀ (n : ℕ) (l : List UInt8), 8 * n ≤ l.length →
    takeWords n l = some ((List.range n).map fun j ↦ K.ofLane (wordAt l (8 * j)), l.drop (8 * n))
  | 0, l, _ => by simp [takeWords]
  | n + 1, l, h => by
    have h8 : 8 ≤ l.length := by omega
    have ih := takeWords_eq n (l.drop 8) (by simp; omega)
    simp only [takeWords, takeWord_eq, h8, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, ih,
      List.drop_drop, Option.pure_def, wordAt_drop]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 3
    · apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      congr 2
      ring
    · ring

/-- The last `n` bytes and those before them: the model's `back`. -/
theorem takeBytesBack_eq (n : ℕ) (l : List UInt8) :
    takeBytesBack n l =
      if n ≤ l.length then some (l.drop (l.length - n), l.take (l.length - n)) else none := rfl

/-- **A digest off the back.** -/
theorem takeDigestBack_eq (l : List UInt8) :
    takeDigestBack l = if 32 ≤ l.length then
      some (digestWords (l.drop (l.length - 32)), l.take (l.length - 32)) else none := by
  unfold takeDigestBack
  rw [takeBytesBack_eq]
  split
  · simp only [Option.map_some, digestWords_eq]
  · rfl

/-- **A row of `n` words off the back.** -/
theorem takeRowBack_eq (n : ℕ) (l : List UInt8) :
    takeRowBack n l = if 8 * n ≤ l.length then
      some ((List.range n).map (fun j ↦ K.ofLane (wordAt (l.drop (l.length - 8 * n)) (8 * j))),
        l.take (l.length - 8 * n)) else none := by
  unfold takeRowBack
  rw [takeBytesBack_eq]
  split
  · simp only [Option.bind_eq_bind, Option.bind_some]
    rw [takeWords_eq n _ (by simp; omega)]
    rfl
  · rfl

end NativeVm.Equiv
