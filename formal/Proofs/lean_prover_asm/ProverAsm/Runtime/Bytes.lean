module

public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# Bytes written to memory

`writeBytes d a f n` writes the bytes `f 0, …, f (n - 1)` to the `n` addresses from `a`; a read of
it is `f` at the offset inside them and `d` outside (`get?_writeBytes`). A word written
little-endian reads back as itself (`digits_sum`, `wordOf_congr`).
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

/-- The index of each of the 12 `runtimeSyms`. -/
theorem runtimeSyms_idxOf_lt : ∀ l ∈ runtimeSyms, runtimeSyms.idxOf l < 12 := by decide

/-- The address a witness gives the label `sym@GOTPCREL` of the `j`-th of `runtimeSyms`: `base + 8 j`, as a
linker lays out a GOT; `0` for a label that is not one's. -/
def gotSlotAt (base : Nat) (l : Label) : Int64 :=
  Int64.ofNat (base + 8 * (runtimeSyms.map gotLabel).idxOf l)

/-- A label's `@GOTPCREL` suffix (on character lists, which `decide` reduces). -/
abbrev isGot (l : Label) : Bool := "@GOTPCREL".toList.isSuffixOf l.toList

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

end

end ProverAsm.Runtime
