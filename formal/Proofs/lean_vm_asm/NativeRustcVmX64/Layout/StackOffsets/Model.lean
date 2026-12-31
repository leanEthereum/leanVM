module

public import NativeRustcVmX64.Spec.Layout
public import NativeVm.Math.Layout
public import NativeRustcVm.Layout.StackOffsets
public import NativeRustcVm.Arrays.ReadLemmas
public import NativeRustcVm.Transcript.Frame

/-!
# `stack_offsets` on x86-64: the sizes, the order array, the offsets

- The model: `NativeRustcVm.Layout.StackOffsets`' order `ord` and layouts `P`, for the `n`
  log-sizes the code reads (`sizes`).
- Memory: the order array's first `j` words (`Ords`), the offsets placed so far (`OutAt`), each
  kept by the writes of the next block (`Ords.step`, `OutAt.step`) and complete at the end
  (`OutAt.words`).
-/

namespace NativeRustcVmX64.Layout.StackOffsets

open NativeRustcX64 NativeVm.Model NativeRustcVm.Layout
open NativeRustcVm (wordOf wordsOf WordAt WordsAt)
open NativeRustcVm.Layout.StackOffsets

@[expose] public section

/-! ## The sizes -/

/-- The number of blocks. -/
abbrev n (m : MachineData) : Nat := (reg m .rsi).toNat
/-- The sizes. -/
abbrev sizes (m : MachineData) : Array Nat := natsOf m (reg m .rdi) (reg m .rsi).toNat

theorem toNat_toUInt64 {x : Nat} (h : x < 2 ^ 64) : x.toUInt64.toNat = x := by
  rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem size_sizes (m : MachineData) : (sizes m).size = n m := by
  simp [sizes, natsOf, NativeRustcVm.wordsOf]

/-! ## Memory -/

/-- The order array: byte `8` of the frame. -/
def ob (m : MachineData) : BitVec 64 := stackBelow m 912 + BitVec.ofNat 64 16
/-- `offsets`. -/
abbrev out (m : MachineData) : BitVec 64 := reg m .rdx
/-- `offsets`' length. -/
abbrev cap (m : MachineData) : Nat := (reg m .rcx).toNat

/-- **The order array's first `j` words**: `0`, …, `j - 1`. -/
def Ords (m0 : MachineData) (j : Nat) (d : Mem 64) : Prop :=
  ∀ t < j, WordAt d (ob m0 + BitVec.ofNat 64 (8 * t)) t.toUInt64

/-- **`c` more words of the order array**, written by a block into `8 c` bytes from word `j`. -/
theorem Ords.step {m0 : MachineData} {j c : Nat} {d d' : Mem 64} (h : Ords m0 j d)
    (hnw : NativeRustcVm.NoWrap (ob m0) 848) (hle : 8 * (j + c) ≤ 848)
    (hs : ∀ p, ¬NativeRustcVm.InRange (ob m0 + BitVec.ofNat 64 (8 * j)) (8 * c) p →
      d'.get? p = d.get? p)
    (hnew : ∀ t, j ≤ t → t < j + c → WordAt d' (ob m0 + BitVec.ofNat 64 (8 * t)) t.toUInt64) :
    Ords m0 (j + c) d' := fun t ht ↦ by
  by_cases htj : t < j
  · refine NativeRustcVm.Transcript.bytesAt_congr (h t htj) fun q hq ↦ hs _ ?_
    have hq8 : q < 8 := by simpa [NativeRustcVm.length_wordBytes] using hq
    rw [NativeRustcVm.addr_add]
    exact NativeRustcVm.not_inRange_sub (a := ob m0) (N := 848) (o := 8 * j) (m := 8 * c)
      (i := 8 * t + q) hnw (by omega) (by omega) (by omega)
  · exact hnew t (by omega) ht

/-- The order array's words: `natsOf` reads the indices. -/
theorem natsOf_ords {m0 st : MachineData} {a : BitVec 64} (ha : a = ob m0) {j : Nat}
    (hj : j < 2 ^ 64) (h : Ords m0 j st.dmem) : natsOf st a j = Array.range j := by
  have hl : (wordsOf st.dmem a j).map UInt64.toNat = List.range j := by
    apply List.ext_getElem (by simp [NativeRustcVm.wordsOf])
    intro t h1 h2
    have ht : t < j := by simpa using h2
    simp only [NativeRustcVm.wordsOf, List.getElem_map, List.getElem_range]
    rw [ha, NativeRustcVm.wordOf_of_wordAt (h t ht)]
    exact toNat_toUInt64 (by omega)
  rw [natsOf, hl]
  apply Array.ext'
  simp

/-- **The offsets placed after `k` blocks.** -/
def OutAt (m0 : MachineData) (k : Nat) (d : Mem 64) : Prop :=
  ∀ i ∈ (ord (n m0) (sizes m0)).toList.take k,
    WordAt d (out m0 + BitVec.ofNat 64 (8 * i)) ((P (n m0) (sizes m0) k).1.getD i 0).toUInt64

theorem outAt_zero (m0 : MachineData) (d : Mem 64) : OutAt m0 0 d := by
  intro i hi; simp at hi

/-- **Block `k` placed**: `P k`'s sum stored at its offset, the others kept. -/
theorem OutAt.step {m0 : MachineData} {k : Nat} {d d' : Mem 64} (h : OutAt m0 k d)
    (hk : k < (ord (n m0) (sizes m0)).size) (hnw : NativeRustcVm.NoWrap (out m0) (8 * cap m0))
    (hcap : n m0 ≤ cap m0)
    (hw : WordAt d' (out m0 + BitVec.ofNat 64 (8 * (ord (n m0) (sizes m0))[k])) (P (n m0) (sizes m0) k).2.toUInt64)
    (hs : ∀ p, ¬NativeRustcVm.InRange (out m0 + BitVec.ofNat 64 (8 * (ord (n m0) (sizes m0))[k])) 8 p →
      d'.get? p = d.get? p) : OutAt m0 (k + 1) d' := by
  intro i hi
  rw [P_succ_getD hk]
  have hik := ord_lt hk
  rw [List.take_add_one, List.mem_append, Array.getElem?_toList, Array.getElem?_eq_getElem hk] at hi
  by_cases he : i = (ord (n m0) (sizes m0))[k]
  · simp only [he, ↓reduceIte]; exact hw
  · simp only [he, ↓reduceIte]
    have hi' : i ∈ (ord (n m0) (sizes m0)).toList.take k := by
      rcases hi with hi | hi
      · exact hi
      · simp at hi; exact absurd hi he
    have hin : i < n m0 := ord_mem (List.mem_of_mem_take hi')
    refine NativeRustcVm.Transcript.bytesAt_congr (h i hi') fun q hq ↦ hs _ ?_
    have hq8 : q < 8 := by simpa [NativeRustcVm.length_wordBytes] using hq
    rw [NativeRustcVm.addr_add]
    refine NativeRustcVm.not_inRange_sub (a := out m0) (N := 8 * cap m0) (o := 8 * (ord (n m0) (sizes m0))[k])
      (m := 8) (i := 8 * i + q) hnw (by omega) (by omega) ?_
    omega

/-- **Every block placed**: the offsets are `P`'s. -/
theorem OutAt.words {m0 : MachineData} {d : Mem 64} (h : OutAt m0 (n m0) d) :
    WordsAt d (out m0) (natWords (P (n m0) (sizes m0) (n m0)).1) := by
  rw [NativeRustcVm.wordsAt_iff]
  intro t ht
  have ht' : t < (P (n m0) (sizes m0) (n m0)).1.size := by simpa [natWords] using ht
  have hmem : t ∈ (ord (n m0) (sizes m0)).toList.take (n m0) := by
    rw [take_length_ord]
    exact (ord_perm _ _).mem_iff.mpr (List.mem_range.mpr (by rw [P_size] at ht'; exact ht'))
  have := h t hmem
  simp only [natWords, List.getElem_map, Array.getElem_toList]
  rw [show (P (n m0) (sizes m0) (n m0)).1[t] = (P (n m0) (sizes m0) (n m0)).1.getD t 0 by simp [Array.getD, ht']]
  exact this

/-- Word `j` of the order array. -/
theorem ord_word {m0 : MachineData} {d : Mem 64} (h : WordsAt d (ob m0) (natWords (ord (n m0) (sizes m0))))
    {j : Nat} (hj : j < (ord (n m0) (sizes m0)).size) :
    WordAt d (ob m0 + BitVec.ofNat 64 (8 * j)) (ord (n m0) (sizes m0))[j].toUInt64 := by
  have := NativeRustcVm.WordsAt.getElem h (i := j) (by simp [natWords]; exact hj)
  simpa [natWords] using this

/-- Entry `t` of `natsOf`. -/
theorem natsOf_getD (m : MachineData) (a : BitVec 64) {n t : Nat} (ht : t < n) :
    (natsOf m a n).getD t 0 = (wordOf m.dmem (a + BitVec.ofNat 64 (8 * t))).toNat := by
  simp [natsOf, NativeRustcVm.wordsOf, Array.getD, ht]

end

end NativeRustcVmX64.Layout.StackOffsets
