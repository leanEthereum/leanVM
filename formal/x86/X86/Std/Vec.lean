module

public import X86.Std.Win
public import X86.Pilot.PushKit

/-!
# Std: the Rust view of a `Vec<T>`

The vocabulary of every contract over a vector. The header at `v` is `(cap, ptr, len)` (`PushKit.capAt`, `ptrAt`,
`lenAt`), `PushKit.VecAt d v e` its invariant for `e`-byte elements (length at most the capacity, the block owned
when the capacity is nonzero). Its items are decoded from the block by a decoder of `T` (`Dec`: `e` bytes at an
address, reading only those bytes): `items D d v`, the first `len` of `itemsAt D d p n`. Decoders: `Dec.word`
(`u64`, `usize`, pointers), `Dec.words w` (`w` words, `PushKit.elem`: `itemsAt_words` is `PushKit.elems`), `Dec.byte`.
`itemsAt_keep` carries items through writes that miss them, `itemsAt_push` through a write of the next slot,
`itemsAt_set` through a write of one item.
-/

namespace X86.RustStd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit

@[expose] public section

/-- **A decoder** of `T` from the `e` bytes at an address, reading only those bytes. -/
structure Dec (α : Type) where
  e : Nat
  get : DataMem → BitVec 64 → α
  loc : ∀ d d' a, (∀ i < e, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) → get d' a = get d a

/-- A word: `u64`, `usize`, a pointer. -/
def Dec.word : Dec (BitVec 64) := ⟨8, X86.word, fun _ _ _ h => word_shift h⟩

/-- A byte, `none` where not data memory. -/
def Dec.byte : Dec (Option UInt8) := ⟨1, fun d a => d.get? a, fun _ _ a h => by
  have := h 0 (by decide)
  simpa only [BitVec.add_zero] using this⟩

/-- `w` words: a `[u64; w]`, an `F128` (`w = 2`), a struct of `w` words. -/
def Dec.words (w : Nat) : Dec (List (BitVec 64)) :=
  ⟨8 * w, fun d a => (List.range w).map fun i => X86.word d (a + BitVec.ofNat 64 (8 * i)), fun _ _ a h =>
    List.map_congr_left fun i hi => word_shift fun k hk => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h _ (by have := List.mem_range.mp hi; omega)⟩

/-- The first `n` items at `p`. -/
def itemsAt {α : Type} (D : Dec α) (d : DataMem) (p : BitVec 64) (n : Nat) : List α :=
  (List.range n).map fun j => D.get d (p + BitVec.ofNat 64 (D.e * j))

/-- **The items of the vector at `v`**. -/
def items {α : Type} (D : Dec α) (d : DataMem) (v : BitVec 64) : List α := itemsAt D d (ptrAt d v) (lenAt d v)

theorem itemsAt_length {α : Type} (D : Dec α) (d : DataMem) (p : BitVec 64) (n : Nat) :
    (itemsAt D d p n).length = n := by
  unfold itemsAt; simp

/-- **Items through writes** that miss them. -/
theorem itemsAt_keep {α : Type} {D : Dec α} {d d' : DataMem} {p : BitVec 64} {n : Nat} {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ i < D.e * n, ¬X (p + BitVec.ofNat 64 i)) :
    itemsAt D d' p n = itemsAt D d p n := by
  unfold itemsAt
  refine List.map_congr_left fun j hj => D.loc _ _ _ fun i hi => ?_
  have hj := List.mem_range.mp hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine hf _ (hX _ ?_)
  have : D.e * j + D.e ≤ D.e * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
  omega

/-- **A push**: the slot after the first `n` items written, the rest kept. -/
theorem itemsAt_push {α : Type} {D : Dec α} {d d' : DataMem} {p : BitVec 64} {n : Nat} (he : 0 < D.e)
    (hnw : NoWrap p (D.e * n + D.e)) (hf : SameOutside d d' (InRange (p + BitVec.ofNat 64 (D.e * n)) D.e)) :
    itemsAt D d' p (n + 1) = itemsAt D d p n ++ [D.get d' (p + BitVec.ofNat 64 (D.e * n))] := by
  unfold itemsAt
  rw [List.range_succ, List.map_append]
  congr 1
  refine itemsAt_keep hf fun i hi hin => ?_
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
    toNat_add_ofNat _ _ (by omega)] at hin
  omega

/-- **A write of item `j`** of the first `n`: the others kept. -/
theorem itemsAt_set {α : Type} {D : Dec α} {d d' : DataMem} {p : BitVec 64} {n j : Nat} (hj : j < n)
    (he : 0 < D.e) (hnw : NoWrap p (D.e * n)) (hf : SameOutside d d' (InRange (p + BitVec.ofNat 64 (D.e * j)) D.e)) :
    itemsAt D d' p n = (itemsAt D d p n).set j (D.get d' (p + BitVec.ofNat 64 (D.e * j))) := by
  unfold itemsAt
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_set]
  split
  · next h => rw [h]
  · next h =>
    refine D.loc _ _ _ fun k hk => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine hf _ fun hin => ?_
    simp only [List.length_map, List.length_range] at h1
    have a1 : D.e * i + D.e ≤ D.e * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h1
    have a2 : D.e * j + D.e ≤ D.e * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    unfold NoWrap at hnw
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
      toNat_add_ofNat _ _ (by omega)] at hin
    rcases Nat.lt_or_gt_of_ne h with hl | hl
    · have : D.e * j + D.e ≤ D.e * i := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hl
      omega
    · have : D.e * i + D.e ≤ D.e * j := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hl
      omega

/-- Item `j` of `Dec.words w` is `PushKit.elem`. -/
theorem words_get (d : DataMem) (p : BitVec 64) (w j : Nat) :
    (Dec.words w).get d (p + BitVec.ofNat 64 ((Dec.words w).e * j)) = elem d p w j := by
  rw [elem_eq]
  refine List.map_congr_left fun i _ => ?_
  show X86.word d (p + BitVec.ofNat 64 (8 * w * j) + BitVec.ofNat 64 (8 * i)) = _
  rw [Nat.mul_assoc]

/-- `Dec.words w`'s items are `PushKit.elems`. -/
theorem itemsAt_words (d : DataMem) (p : BitVec 64) (w n : Nat) : itemsAt (Dec.words w) d p n = elems d p w n :=
  List.map_congr_left fun j _ => words_get d p w j

section
variable [AllocModel]

/-- **The vector's block owned at an allocator call** whose window lies in the caller's stack range. -/
theorem vecOwned {m : MachineData} {v W : BitVec 64} {N e : Nat} (hV : VecAt m.dmem v e) (hw : Within W N m)
    (hc : capAt m.dmem v ≠ 0) (ha : Apart (ptrAt m.dmem v) (capAt m.dmem v * e) W N) :
    Owned m (ptrAt m.dmem v) (capAt m.dmem v * e) := by
  obtain ⟨-, o2, o3, o4, o5, -⟩ := hV.own hc
  exact StackRange.owned hw o2 o3 o4 o5 ha

end

end

end X86.RustStd
