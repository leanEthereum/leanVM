module

public import X86.Pilot.PushKit

/-!
# Small lemmas for push sites

Ranges and bytes (`inRange_le`, `in_below`, `mapped_in`, `keepM`), a byte outside `grow_one`'s frame (`out_grow`),
the slot offset of a 16-byte element (`shl4`) and its two words (`elem2`).
-/

namespace X86.Pilot.PushSiteKit

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit

@[expose] public section

theorem inRange_le {a q : BitVec 64} {n n' : Nat} (h : InRange a n q) (hle : n ≤ n') : InRange a n' q := by
  unfold InRange at *
  omega

theorem in_below {a b q : BitVec 64} {n N o : Nat} (hb : b.toNat = a.toNat + o) (hN : o + n ≤ N)
    (h : InRange b n q) : InRange a N q := by
  unfold InRange at *
  rw [BitVec.toNat_sub] at h ⊢
  have := q.isLt
  have := a.isLt
  have := b.isLt
  omega

theorem mapped_in {d : DataMem} {a q : BitVec 64} {n : Nat} (hm : Mapped d a n) (h : InRange a n q) :
    (d.get? q).isSome := by
  have e : a + BitVec.ofNat 64 (q - a).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  unfold InRange at h
  rw [← e]
  exact hm _ h

/-- An address in a range is the range's base plus its offset. -/
theorem of_inRange {a q : BitVec 64} {n : Nat} (h : InRange a n q) :
    ∃ i < n, q = a + BitVec.ofNat 64 i := by
  refine ⟨(q - a).toNat, h, ?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem keepM {d1 d2 : DataMem} {R : BitVec 64 → Prop} (h : ∀ q, ¬R q → (d1.get? q).isSome → (d2.get? q).isSome)
    {a : BitVec 64} {n : Nat} (hm : Mapped d1 a n) (ho : ∀ i < n, ¬R (a + BitVec.ofNat 64 i)) : Mapped d2 a n :=
  fun i hi => h _ (ho i hi) (hm i hi)

theorem if_neg' {c : Nat} {x : Nat} (h : c ≠ 0) : (if c = 0 then 0 else x) = x := by
  split
  · next h' => exact absurd h' h
  · rfl

theorem shl4 {n : Nat} (hn : n < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * n) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mul_comm]

/-- A two-word element. -/
theorem elem2 (d : DataMem) (p : BitVec 64) (j : Nat) :
    elem d p 2 j =
      [word d (p + BitVec.ofNat 64 (16 * j)), word d (p + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8)] := by
  show [word d (p + BitVec.ofNat 64 (8 * (2 * j + 0))), word d (p + BitVec.ofNat 64 (8 * (2 * j + 1)))] = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (2 * j + 0) = 16 * j by omega,
    show 8 * (2 * j + 1) = 16 * j + 8 by omega]

/-- The elements as words of a copy of their bytes. -/
theorem elems_of_bytes {d d' : DataMem} {p p' : BitVec 64} {w n : Nat}
    (h : bytesOf d' p' (8 * (w * n)) = bytesOf d p (8 * (w * n))) (hm : Mapped d p (8 * (w * n)))
    (hm' : Mapped d' p' (8 * (w * n))) : elems d' p' w n = elems d p w n := by
  unfold elems elem
  refine List.map_congr_left fun j hj => List.map_congr_left fun i hi => ?_
  have := word_of_bytesOf h hm hm' (o := 8 * (w * j + i)) (bound (List.mem_range.mp hj) (List.mem_range.mp hi)
    (by decide : 7 < 8))
  exact this

variable [AllocModel]

/-- A byte of data memory outside the old block, the header, the registry and `grow_one`'s window misses its frame. -/
theorem out_grow {d1 d2 : DataMem} {v p0 p2 W : BitVec 64} {n0 n2 nW al : Nat}
    (hM : GrowKit.Moved d1 d2 p0 n0 p2 n2 al) {q : BitVec 64} (hq1 : ¬InRange v 16 q) (hq2 : ¬InRange p0 n0 q)
    (hq3 : (d1.get? q).isSome) (hq4 : ¬InRange base size q) (hq5 : ¬InRange W nW q) :
    ¬(InRange v 16 q ∨ InRange p0 n0 q ∨ InRange p2 n2 q ∨ InRange base size q ∨ InRange W nW q) := by
  rintro (h | h | h | h | h)
  · exact hq1 h
  · exact hq2 h
  · exact hM.not_new hq3 hq2 h
  · exact hq4 h
  · exact hq5 h

end

end X86.Pilot.PushSiteKit
