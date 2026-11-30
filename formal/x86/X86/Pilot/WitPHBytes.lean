module

public import X86.Pilot.StackOpenHeadKit3
public import X86.Pilot.ConcatDefs
import all Kraken.Mem

/-!
# Words and elements from equal bytes

Two mapped ranges with equal `bytesOf` hold equal words (`bytes_word`) and equal `F128` elements (`esAt_bytes`);
`esAt_append` splits a run of elements.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Model X86.Pilot.PushKit
open X86.Pilot.StackOpenDefs (esAt eAt)

@[expose] public section

/-- **A word from its bytes**, at two addresses. -/
theorem word_shift {d d' : DataMem} {a b : BitVec 64} (ha : Mapped d' a 8) (hb : Mapped d b 8)
    (h : ∀ i < 8, (d'.get? (a + BitVec.ofNat 64 i)).getD 0 = (d.get? (b + BitVec.ofNat 64 i)).getD 0) :
    word d' a = word d b := by
  have e : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = d.get? (b + BitVec.ofNat 64 i) := fun i hi => by
    have h1 := ha i hi
    have h2 := hb i hi
    have h3 := h i hi
    revert h1 h2 h3
    cases d'.get? (a + BitVec.ofNat 64 i) <;> cases d.get? (b + BitVec.ofNat 64 i) <;> simp
  unfold word Mem.loadInt Mem.loadBytes
  rw [List.map_congr_left fun i hi => e i (List.mem_range.mp hi)]

/-- **Words from equal bytes.** -/
theorem bytes_word {d d' : DataMem} {a b : BitVec 64} {n : Nat} (hby : bytesOf d' a n = bytesOf d b n)
    (hm' : Mapped d' a n) (hm : Mapped d b n) {x : Nat} (hx : x + 8 ≤ n) :
    word d' (a + BitVec.ofNat 64 x) = word d (b + BitVec.ofNat 64 x) := by
  refine word_shift (fun i hi => ?_) (fun i hi => ?_) fun i hi => ?_
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm' (x + i) (by omega)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm (x + i) (by omega)
  · have := congrArg (·[x + i]?) hby
    simp only [bytesOf, List.getElem?_map, List.getElem?_range (show x + i < n by omega), Option.map_some,
      Option.some.injEq] at this
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact this

/-- **Elements from equal bytes.** -/
theorem esAt_bytes {d d' : DataMem} {a b : BitVec 64} {n : Nat} (hby : bytesOf d' a (16 * n) = bytesOf d b (16 * n))
    (hm' : Mapped d' a (16 * n)) (hm : Mapped d b (16 * n)) : esAt d' a n = esAt d b n := by
  unfold esAt
  refine List.map_congr_left fun k hk => ?_
  have hk' := List.mem_range.mp hk
  unfold eAt
  rw [bytes_word hby hm' hm (x := 16 * k + 8) (by omega), bytes_word hby hm' hm (x := 16 * k) (by omega)]

theorem eAt_shift (d : DataMem) (p : BitVec 64) (a k : Nat) :
    eAt d p (a + k) = eAt d (p + BitVec.ofNat 64 (16 * a)) k := by
  unfold eAt
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    show 16 * (a + k) + 8 = 16 * a + (16 * k + 8) by omega, show 16 * (a + k) = 16 * a + 16 * k by omega]

/-- A run of elements split. -/
theorem esAt_append (d : DataMem) (p : BitVec 64) (a b : Nat) :
    esAt d p (a + b) = esAt d p a ++ esAt d (p + BitVec.ofNat 64 (16 * a)) b := by
  unfold esAt
  rw [List.range_add, List.map_append, List.map_map]
  exact congrArg (List.map (eAt d p) (List.range a) ++ ·) (List.map_congr_left fun k _ => eAt_shift d p a k)

theorem esAt_drop (d : DataMem) (p : BitVec 64) {n k : Nat} (h : k ≤ n) :
    (esAt d p n).drop k = esAt d (p + BitVec.ofNat 64 (16 * k)) (n - k) := by
  have e := esAt_append d p k (n - k)
  rw [Nat.add_sub_cancel' h] at e
  rw [e, List.drop_left' (by simp [esAt])]

end

end X86.Pilot.WitPHead
