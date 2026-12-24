module

public import ProverAsm.Bus.X64.LayoutTables.Heap

/-!
# Bytes copied

`bytesOf d a n` lists the `n` bytes at `a`; a buffer that holds a prefix's bytes then a range's, as `Vec::push`
leaves it, holds that range's bytes after the prefix (`get?_of_bytesOf`).
-/

namespace ProverAsm.Bus.X64.LayoutTables

open NativeRustcX64 ProverAsm.Statement.Commit

@[expose] public section

theorem bytesAt_left {d : DataMem} {a : BitVec 64} {xs ys : List UInt8} (h : BytesAt d a (xs ++ ys)) :
    BytesAt d a xs := fun i hi => by
  rw [h i (by simp only [List.length_append]; omega), List.getElem_append_left hi]

/-- **Bytes copied after a prefix**: the `n` bytes after `n0` from `a` in `d` are those at `q` in `d1`. -/
theorem get?_of_bytesOf {d d0 d1 : DataMem} {a p q : BitVec 64} {n0 n : Nat}
    (h : BytesAt d a (bytesOf d0 p n0 ++ bytesOf d1 q n)) (hmap : Mapped d1 q n) :
    ∀ i < n, d.get? (off a n0 + BitVec.ofNat 64 i) = d1.get? (q + BitVec.ofNat 64 i) := fun i hi => by
  have hl : ∀ d a m, (NativeRustcX64.bytesOf d a m).length = m := by simp [NativeRustcX64.bytesOf]
  have hget : ∀ d a m j (hj : j < (NativeRustcX64.bytesOf d a m).length),
      (NativeRustcX64.bytesOf d a m)[j] = (d.get? (a + BitVec.ofNat 64 j)).getD 0 := by
    simp [NativeRustcX64.bytesOf]
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add,
    h (n0 + i) (by rw [List.length_append, hl, hl]; omega), List.getElem_append_right (by rw [hl]; omega),
    hget]
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hmap i hi)
  simp only [hl, Nat.add_sub_cancel_left, hy, Option.getD_some]

end

end ProverAsm.Bus.X64.LayoutTables
