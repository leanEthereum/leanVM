module

public import X86.Spec.Image
public import X86.Sym.Facts

/-!
# Memory with bytes written, for the end statement's gate

`writeBytes d a bs`: `bs` written from `a`, every other byte as in `d` (`writeBytes_out`, `writeBytes_at`).
`dirBytes a ds`: the bytes `DirsAt d a ds` asks for, so that writing them loads a list of directives
(`dirsAt_of_bytesAt`); `DirsAt.split` reads a part of such a list.
-/

namespace X86.Pilot.EndGate

open X86

@[expose] public section

/-- `bs` written from `a` into `d`. -/
def writeBytes (d : DataMem) (a : BitVec 64) : List UInt8 → DataMem
  | [] => d
  | b :: bs => writeBytes (d.insert a b) (a + BitVec.ofNat 64 1) bs

theorem get?_insert_ne {d : DataMem} {a q : BitVec 64} {b : UInt8} (h : a ≠ q) :
    (d.insert a b).get? q = d.get? q := by
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, beq_iff_eq, h, ite_false]

theorem get?_insert_self {d : DataMem} {a : BitVec 64} {b : UInt8} : (d.insert a b).get? a = some b := by
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, beq_self_eq_true, ite_true]

/-- **Bytes outside the written range are kept.** -/
theorem writeBytes_out : ∀ (bs : List UInt8) (d : DataMem) (a q : BitVec 64), bs.length < 2 ^ 64 →
    ¬ InRange a bs.length q → (writeBytes d a bs).get? q = d.get? q
  | [], _, _, _, _, _ => rfl
  | b :: bs, d, a, q, hl, hq => by
    simp only [List.length_cons] at hl hq
    have h1 : ¬ InRange (a + BitVec.ofNat 64 1) bs.length q := by
      unfold InRange at hq ⊢
      bv_omega
    have h2 : a ≠ q := by
      rintro rfl
      exact hq (by unfold InRange; simp)
    rw [writeBytes, writeBytes_out bs _ _ q (by omega) h1, get?_insert_ne h2]

/-- **The written bytes are there**, if they do not wrap onto themselves. -/
theorem writeBytes_at : ∀ (bs : List UInt8) (d : DataMem) (a : BitVec 64), bs.length < 2 ^ 64 →
    BytesAt (writeBytes d a bs) a bs
  | [], _, _, _ => fun i hi => absurd hi (Nat.not_lt_zero _)
  | b :: bs, d, a, hl => fun i hi => by
    simp only [List.length_cons] at hl
    cases i with
    | zero =>
      have h1 : ¬ InRange (a + BitVec.ofNat 64 1) bs.length (a + BitVec.ofNat 64 0) := by
        unfold InRange
        bv_omega
      rw [writeBytes, writeBytes_out bs _ _ _ (by omega) h1, BitVec.add_zero, get?_insert_self]
      rfl
    | succ k =>
      have := writeBytes_at bs (d.insert a b) (a + BitVec.ofNat 64 1) (by omega) k (by simp at hi; omega)
      rw [writeBytes, show a + BitVec.ofNat 64 (k + 1) = a + BitVec.ofNat 64 1 + BitVec.ofNat 64 k by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]]
      simpa using this

/-- **Writing keeps data memory.** -/
theorem writeBytes_keep : ∀ (bs : List UInt8) {d : DataMem} {a q : BitVec 64}, (d.get? q).isSome →
    ((writeBytes d a bs).get? q).isSome
  | [], _, _, _, h => h
  | b :: bs, d, a, q, h => writeBytes_keep bs (by
    by_cases he : a = q
    · subst he; rw [get?_insert_self]; rfl
    · rw [get?_insert_ne he]; exact h)

theorem Mapped.writeBytes {d : DataMem} {x : BitVec 64} {n : Nat} (h : Mapped d x n) (a : BitVec 64)
    (bs : List UInt8) : Mapped (EndGate.writeBytes d a bs) x n := fun i hi => writeBytes_keep bs (h i hi)

/-- Apart ranges that do not wrap share no byte. -/
theorem not_inRange_of_apart {x a : BitVec 64} {n k : Nat} (h : x.toNat + n ≤ a.toNat ∨ a.toNat + k ≤ x.toNat)
    (hx : x.toNat + n ≤ 2 ^ 64) (ha : a.toNat + k ≤ 2 ^ 64) :
    ∀ i < n, ¬ InRange a k (x + BitVec.ofNat 64 i) := by
  intro i hi
  unfold InRange
  bv_omega

/-- **Bytes apart from a write are kept.** -/
theorem BytesAt.writeBytes {d : DataMem} {x a : BitVec 64} {xs bs : List UInt8} (h : BytesAt d x xs)
    (hb : bs.length < 2 ^ 64) (hout : ∀ i < xs.length, ¬ InRange a bs.length (x + BitVec.ofNat 64 i)) :
    BytesAt (EndGate.writeBytes d a bs) x xs := fun i hi => by
  rw [writeBytes_out bs d a _ hb (hout i hi)]
  exact h i hi

/-- The bytes `bytesOf` reads are the ones there. -/
theorem bytesOf_of_bytesAt {d : DataMem} {p : BitVec 64} {bs : List UInt8} (h : BytesAt d p bs) :
    bytesOf d p bs.length = bs := by
  apply List.ext_getElem (by simp [bytesOf])
  intro i h1 h2
  simp only [bytesOf, List.getElem_map, List.getElem_range, h i h2, Option.getD_some]

/-! ## Directives as bytes -/

/-- The bytes `DirsAt d a ds` asks for from `a` (none for an instruction, where it asks for `False`). -/
def dirBytes [Labels] : Int64 → List Directive → List UInt8
  | _, [] => []
  | a, .label _ :: ds => dirBytes a ds
  | a, .byteArray bs :: ds => bs.data.toList ++ dirBytes (a + .ofNat bs.size) ds
  | a, .word n e :: ds => leBytesOf n (e.interp ⟨a, a + .ofNat n⟩).toBitVec ++ dirBytes (a + .ofNat n) ds
  | _, .instr _ :: _ => []

theorem usizes_append (xs ys : List Directive) : usizes (xs ++ ys) = usizes xs + usizes ys := by
  simp [usizes, List.map_append, List.sum_append]

theorem instrFree_append {xs ys : List Directive} : instrFree (xs ++ ys) = (instrFree xs && instrFree ys) := by
  simp [instrFree, List.all_append]

theorem dirBytes_length [Labels] : ∀ {ds : List Directive} (a : Int64), instrFree ds = true →
    (dirBytes a ds).length = usizes ds
  | [], _, _ => rfl
  | .label _ :: ds, a, h => by
    simp only [instrFree, List.all_cons, Bool.true_and] at h
    simpa [dirBytes, usizes, usize] using dirBytes_length (ds := ds) a h
  | .byteArray bs :: ds, a, h => by
    simp only [instrFree, List.all_cons, Bool.true_and] at h
    have := dirBytes_length (ds := ds) (a + .ofNat bs.size) h
    simp only [dirBytes, List.length_append, Array.length_toList, this, usizes, List.map_cons, List.sum_cons,
      usize]
    rfl
  | .word n e :: ds, a, h => by
    simp only [instrFree, List.all_cons, Bool.true_and] at h
    have := dirBytes_length (ds := ds) (a + .ofNat n) h
    simp only [dirBytes, List.length_append, this, usizes, List.map_cons, List.sum_cons, usize, leBytesOf,
      List.length_map, List.length_range]
  | .instr _ :: _, _, h => by simp [instrFree] at h

/-- Bytes at `a` of a concatenation: the first part's at `a`, the second's after it. -/
theorem BytesAt.split {d : DataMem} {a : BitVec 64} {xs ys : List UInt8} (h : BytesAt d a (xs ++ ys)) :
    BytesAt d a xs ∧ BytesAt d (a + BitVec.ofNat 64 xs.length) ys := by
  refine ⟨?_, ?_⟩
  · have := h.take xs.length
    rwa [List.take_left] at this
  · have := h.drop xs.length
    rwa [List.drop_left] at this

/-- **Writing a list's bytes loads it.** -/
theorem dirsAt_of_bytesAt [Labels] {d : DataMem} : ∀ {ds : List Directive} {a : Int64}, instrFree ds = true →
    BytesAt d a.toBitVec (dirBytes a ds) → DirsAt d a ds
  | [], _, _, _ => trivial
  | .label _ :: ds, a, hf, h => by
    simp only [instrFree, List.all_cons, Bool.true_and] at hf
    exact dirsAt_of_bytesAt (ds := ds) hf h
  | .byteArray bs :: ds, a, hf, h => by
    simp only [instrFree, List.all_cons, Bool.true_and] at hf
    obtain ⟨h1, h2⟩ := BytesAt.split h
    refine ⟨h1, dirsAt_of_bytesAt hf ?_⟩
    rwa [toBitVec_add_ofNat, ByteArray.size, ← Array.length_toList]
  | .word n e :: ds, a, hf, h => by
    simp only [instrFree, List.all_cons, Bool.true_and] at hf
    obtain ⟨h1, h2⟩ := BytesAt.split h
    refine ⟨h1, dirsAt_of_bytesAt hf ?_⟩
    rw [toBitVec_add_ofNat]
    simpa [leBytesOf] using h2
  | .instr _ :: _, _, hf, _ => by simp [instrFree] at hf

/-- **A part of a loaded list is loaded**, after the parts before it. -/
theorem DirsAt.split [Labels] {d : DataMem} : ∀ {xs ys : List Directive} {a : Int64}, instrFree xs = true →
    DirsAt d a (xs ++ ys) → DirsAt d a xs ∧ DirsAt d (a + .ofNat (usizes xs)) ys
  | [], ys, a, _, h => ⟨trivial, by simpa [usizes] using h⟩
  | .label _ :: xs, ys, a, hf, h => by
    simp only [instrFree, List.all_cons, Bool.true_and] at hf
    obtain ⟨h1, h2⟩ := DirsAt.split (xs := xs) (ys := ys) hf h
    exact ⟨h1, by simpa [usizes, usize] using h2⟩
  | .byteArray bs :: xs, ys, a, hf, ⟨h0, h⟩ => by
    simp only [instrFree, List.all_cons, Bool.true_and] at hf
    obtain ⟨h1, h2⟩ := DirsAt.split (xs := xs) (ys := ys) hf h
    refine ⟨⟨h0, h1⟩, ?_⟩
    have hadd : a + .ofNat (usizes (.byteArray bs :: xs)) = a + .ofNat bs.size + .ofNat (usizes xs) := by
      simp only [usizes, List.map_cons, List.sum_cons, usize]
      rw [Int64.ofNat_add, Int64.add_assoc]
    rw [hadd]
    exact h2
  | .word n e :: xs, ys, a, hf, ⟨h0, h⟩ => by
    simp only [instrFree, List.all_cons, Bool.true_and] at hf
    obtain ⟨h1, h2⟩ := DirsAt.split (xs := xs) (ys := ys) hf h
    refine ⟨⟨h0, h1⟩, ?_⟩
    have hadd : a + .ofNat (usizes (.word n e :: xs)) = a + .ofNat n + .ofNat (usizes xs) := by
      simp only [usizes, List.map_cons, List.sum_cons, usize]
      rw [Int64.ofNat_add, Int64.add_assoc]
    rw [hadd]
    exact h2
  | .instr _ :: _, _, _, hf, _ => by simp [instrFree] at hf

end

end X86.Pilot.EndGate
