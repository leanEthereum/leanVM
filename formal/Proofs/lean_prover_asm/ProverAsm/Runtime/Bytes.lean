module

public import Bridge.ProverAsm.Statement.Runtime.Basic
public import Elf.X64.Sym.Bytes

/-!
# Bytes written to memory

`writeBytes d a f n` writes the bytes `f 0, …, f (n - 1)` to the `n` addresses from `a`; a read of
it is `f` at the offset inside them and `d` outside (`get?_writeBytes`). A word written
little-endian reads back as itself (`digits_sum`, `wordOf_congr`), and a word's byte `i` is its digit
`i` (`WordAt.byte`), so a GOT slot's word is the loader's bytes (`bytesAt_of_word`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- The bytes `f 0, …, f (n - 1)` written to the `n` addresses from `a`. -/
def writeBytes (d : DataMem) (a : BitVec 64) (f : Nat → UInt8) : Nat → DataMem
  | 0 => d
  | n + 1 => (writeBytes d a f n).insert (a + BitVec.ofNat 64 n) (f n)

theorem writeBytes_zero (d : DataMem) (a : BitVec 64) (f : Nat → UInt8) :
    writeBytes d a f 0 = d := rfl

theorem writeBytes_succ (d : DataMem) (a : BitVec 64) (f : Nat → UInt8) (n : Nat) :
    writeBytes d a f (n + 1) = (writeBytes d a f n).insert (a + BitVec.ofNat 64 n) (f n) := rfl

attribute [irreducible] writeBytes

/-- **A read of written bytes.** -/
theorem get?_writeBytes (d : DataMem) (a p : BitVec 64) (f : Nat → UInt8) :
    ∀ n, n ≤ 2 ^ 64 → (writeBytes d a f n).get? p =
      if (p - a).toNat < n then some (f (p - a).toNat) else d.get? p
  | 0, _ => by simp [writeBytes_zero]
  | n + 1, hn => by
    rw [writeBytes_succ, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert,
      ← Std.ExtHashMap.get?_eq_getElem?, get?_writeBytes d a p f n (by omega)]
    by_cases h : (p - a).toNat = n
    · have : (a + BitVec.ofNat 64 n == p) = true := by
        simp only [beq_iff_eq]; bv_omega
      rw [ite_eq_left this, ite_eq_left (by omega), h]
    · have : ¬ (a + BitVec.ofNat 64 n == p) = true := by
        simp only [beq_iff_eq]; bv_omega
      rw [ite_eq_right this]
      by_cases h' : (p - a).toNat < n
      · rw [ite_eq_left h', ite_eq_left (by omega)]
      · rw [ite_eq_right h', ite_eq_right (by omega)]

/-- Writing bytes keeps mapped memory mapped. -/
theorem kept_writeBytes (d : DataMem) (a : BitVec 64) (f : Nat → UInt8) :
    ∀ n, Kept d (writeBytes d a f n)
  | 0 => fun _ h ↦ by rw [writeBytes_zero]; exact h
  | n + 1 => fun p h ↦ by
    rw [writeBytes_succ, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    split
    · rfl
    · rw [← Std.ExtHashMap.get?_eq_getElem?]; exact kept_writeBytes d a f n p h

/-- The digits of `v` in base `256` sum back to `v` modulo `256 ^ n`. -/
theorem digits_sum (v : Nat) : ∀ n,
    ((List.range n).map fun i ↦ v / 256 ^ i % 256 * 256 ^ i).sum = v % 256 ^ n
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, digits_sum v n, Nat.mod_pow_succ]
    simp [Nat.mul_comm]

theorem wordOf_congr {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = d'.get? (a + BitVec.ofNat 64 i)) :
    wordOf d a n = wordOf d' a n := by
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [h i (List.mem_range.mp hi)]

/-- A word survives a change of memory that keeps its bytes. -/
theorem WordAt.of_agree {d d' : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (he : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    WordAt d' a n v :=
  ⟨fun i hi ↦ by rw [he i hi]; exact h.1 i hi,
    (wordOf_congr fun i hi ↦ (he i hi).symm).symm.trans h.2⟩

/-- **A word written little-endian reads back**: the `n` bytes from `a`, each the digit of `v` at
its offset, are `v` for `v < 256 ^ n`. -/
theorem wordAt_of_digits {d : DataMem} {a : BitVec 64} {v n : Nat} (hv : v < 256 ^ n)
    (h : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some (UInt8.ofNat (v / 256 ^ i))) :
    WordAt d a n v := by
  refine ⟨fun i hi ↦ by rw [h i hi]; rfl, ?_⟩
  unfold wordOf
  rw [List.map_congr_left (g := fun i ↦ v / 256 ^ i % 256 * 256 ^ i)
    (fun i hi ↦ by rw [h i (List.mem_range.mp hi)]; simp), digits_sum, Nat.mod_eq_of_lt hv]

/-- Digit `i` of a little-endian sum of digits below `256`. -/
theorem digit_sum (f : Nat → Nat) (hf : ∀ j, f j < 256) : ∀ n, ∀ i < n,
    ((List.range n).map fun j ↦ f j * 256 ^ j).sum / 256 ^ i % 256 = f i
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi => by
    have hlt : ∀ n, ((List.range n).map fun j ↦ f j * 256 ^ j).sum < 256 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, Nat.pow_succ]
        have h1 : f n * 256 ^ n ≤ 255 * 256 ^ n := Nat.mul_le_mul_right _ (by have := hf n; omega)
        generalize 256 ^ n = X at *
        generalize f n * X = Y at *
        omega
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases hin : i = n
    · subst hin
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (n := i) (by decide : 0 < 256)),
        Nat.div_eq_of_lt (hlt i), Nat.zero_add, Nat.mod_eq_of_lt (hf i)]
    · have hi' : i < n := by omega
      have hp : 256 ^ n = 256 ^ i * 256 ^ (n - i) := by
        rw [← Nat.pow_add]; congr 1; omega
      obtain ⟨e, he⟩ : ∃ e, n - i = e + 1 := ⟨n - i - 1, by omega⟩
      have hq : f n * 256 ^ n = 256 ^ i * (256 * (256 ^ e * f n)) := by
        rw [hp, he, Nat.pow_succ, Nat.mul_comm (256 ^ e) 256, Nat.mul_comm (f n), Nat.mul_assoc, Nat.mul_assoc 256]
      rw [hq, Nat.add_mul_div_left _ _ (Nat.pow_pos (n := i) (by decide : 0 < 256)), Nat.add_mul_mod_self_left]
      exact digit_sum f hf n i hi'

/-- **A byte of a word**: byte `i` of a word `v` at `a` is digit `i` of `v`. -/
theorem WordAt.byte {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) {i : Nat}
    (hi : i < n) : d.get? (a + BitVec.ofNat 64 i) = some (UInt8.ofNat (v / 256 ^ i)) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h.1 i hi)
  rw [hb]
  have hsum := h.2
  unfold wordOf at hsum
  have hf : ∀ j, ((d.get? (a + BitVec.ofNat 64 j)).getD 0).toNat < 256 := fun j ↦ UInt8.toNat_lt _
  have hd := digit_sum (fun j ↦ ((d.get? (a + BitVec.ofNat 64 j)).getD 0).toNat) hf n i hi
  rw [hsum, hb] at hd
  simp only [Option.getD_some] at hd
  congr 1
  apply UInt8.toNat_inj.mp
  rw [← hd]
  simp

/-- **A GOT slot as the loader's**: the word the runtime's `GotSlots` gives, as `GotAt`'s bytes. -/
theorem bytesAt_of_word {d : DataMem} {a v : BitVec 64} (h : WordAt d a 8 v.toNat) :
    BytesAt d a (Int.toBytes 8 v.toInt) := fun i hi ↦ by
  have hi' : i < 8 := by simpa only [Int.toBytes_length] using hi
  have hv := Sym.toBytes_setWidth v 8 i hi'
  simp only [BitVec.setWidth_eq] at hv
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hv
  rw [hv, WordAt.byte h hi', Sym.byteOf, Nat.pow_mul]

/-- The labels of the runtime's GOT slots (`gotLabel`). -/
def gotLabels : List Label := runtimeSyms.map gotLabel

/-- A runtime symbol's index is below the number of slots. -/
theorem runtimeSyms_idxOf_lt (l : Label) (h : l ∈ runtimeSyms) : runtimeSyms.idxOf l < 13 :=
  List.idxOf_lt_length_of_mem h

/-- **The runtime's GOT slots are pairwise apart** when the slot of the `j`-th of `runtimeSyms` is
at `base + 8 j`, as a linker lays out a GOT. -/
theorem gotPairwise_of [Kraken.Labels] {base : Nat}
    (h : ∀ l ∈ runtimeSyms, (gotAddr l).toNat = base + 8 * runtimeSyms.idxOf l) :
    runtimeSyms.Pairwise (fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8) := by
  have hp : runtimeSyms.Pairwise (fun l l' ↦ runtimeSyms.idxOf l < runtimeSyms.idxOf l') := by
    decide
  refine hp.imp_of_mem fun {l l'} hl hl' hlt ↦ .inl ?_
  rw [h l hl, h l' hl']
  omega


/-- Digit `i` of a little-endian sum of digits below `256`. -/
theorem digit_sum (f : Nat → Nat) (hf : ∀ j, f j < 256) : ∀ n, ∀ i < n,
    ((List.range n).map fun j ↦ f j * 256 ^ j).sum / 256 ^ i % 256 = f i
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi => by
    have hlt : ∀ n, ((List.range n).map fun j ↦ f j * 256 ^ j).sum < 256 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, Nat.pow_succ]
        have h1 : f n * 256 ^ n ≤ 255 * 256 ^ n := Nat.mul_le_mul_right _ (by have := hf n; omega)
        generalize 256 ^ n = X at *
        generalize f n * X = Y at *
        omega
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases hin : i = n
    · subst hin
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (n := i) (by decide : 0 < 256)),
        Nat.div_eq_of_lt (hlt i), Nat.zero_add, Nat.mod_eq_of_lt (hf i)]
    · have hi' : i < n := by omega
      have hp : 256 ^ n = 256 ^ i * 256 ^ (n - i) := by
        rw [← Nat.pow_add]; congr 1; omega
      obtain ⟨e, he⟩ : ∃ e, n - i = e + 1 := ⟨n - i - 1, by omega⟩
      have hq : f n * 256 ^ n = 256 ^ i * (256 * (256 ^ e * f n)) := by
        rw [hp, he, Nat.pow_succ, Nat.mul_comm (256 ^ e) 256, Nat.mul_comm (f n), Nat.mul_assoc, Nat.mul_assoc 256]
      rw [hq, Nat.add_mul_div_left _ _ (Nat.pow_pos (n := i) (by decide : 0 < 256)), Nat.add_mul_mod_self_left]
      exact digit_sum f hf n i hi'

/-- **A byte of a word**: byte `i` of a word `v` at `a` is digit `i` of `v`. -/
theorem WordAt.byte {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) {i : Nat}
    (hi : i < n) : d.get? (a + BitVec.ofNat 64 i) = some (UInt8.ofNat (v / 256 ^ i)) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h.1 i hi)
  rw [hb]
  have hsum := h.2
  unfold wordOf at hsum
  have hf : ∀ j, ((d.get? (a + BitVec.ofNat 64 j)).getD 0).toNat < 256 := fun j ↦ UInt8.toNat_lt _
  have hd := digit_sum (fun j ↦ ((d.get? (a + BitVec.ofNat 64 j)).getD 0).toNat) hf n i hi
  rw [hsum, hb] at hd
  simp only [Option.getD_some] at hd
  congr 1
  apply UInt8.toNat_inj.mp
  rw [← hd]
  simp

end

end ProverAsm.Runtime
