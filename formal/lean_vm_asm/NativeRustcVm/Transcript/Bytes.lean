module

public import NativeRustcVm.Transcript.Frame
public import NativeRustcVm.Arrays.ReadLemmas
public import NativeVm.Equiv.Bytes
public import NativeRustc.Bytes

/-!
# The proof's bytes in memory, as the model reads them

Bytes `bs` from `q` hold, at each offset `o` with eight bytes left, the model's little-endian word
`wordAt bs o` (`wordAt_of_bytesAt`); a part of them is at its offset (`bytesAt_drop`,
`bytesAt_take`).
-/

namespace NativeRustcVm.Transcript

open NativeVm NativeVm.Model

public section

variable {d : Mem 64} {q : BitVec 64} {bs : List UInt8}

theorem bytesAt_drop (h : BytesAt d q bs) (o : Nat) : BytesAt d (off q o) (bs.drop o) :=
  fun i hi ↦ by
    rw [List.length_drop] at hi
    rw [off_add, List.getElem_drop]
    exact h (o + i) (by omega)

theorem bytesAt_take (h : BytesAt d q bs) (n : Nat) : BytesAt d q (bs.take n) :=
  fun i hi ↦ by
    rw [List.length_take] at hi
    rw [List.getElem_take]
    exact h i (by omega)

/-- **The model's word at offset `o`** of bytes in memory. -/
theorem wordAt_of_bytesAt (h : BytesAt d q bs) {o : Nat} (ho : o + 8 ≤ bs.length) :
    WordAt d (off q o) (wordAt bs o) := by
  have hd := bytesAt_drop h o
  have hm : Mapped d (off q o) 8 := fun i hi ↦ by
    rw [hd i (by rw [List.length_drop]; omega)]
    rfl
  have hw := wordAt_of_mapped hm
  suffices e : wordAt bs o = wordOf d (off q o) by rw [e]; exact hw
  unfold wordAt
  rw [show bs.drop o = bs.drop o from rfl]
  refine (NativeVm.Equiv.littleEndianLane_congr (l' := wordBytes (wordOf d (off q o))) (i' := 0)
    fun k hk ↦ ?_).trans (NativeRustc.littleEndianLane_wordBytes _)
  have hk' : k < (bs.drop o).length := by rw [List.length_drop]; omega
  have hk2 : k < (wordBytes (wordOf d (off q o))).length := by
    rw [length_wordBytes]; exact hk
  have h1 := hd k hk'
  have h2 := hw k hk2
  rw [h1] at h2
  rw [Nat.mul_zero, Nat.zero_add, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk', List.getElem?_eq_getElem hk2, Option.getD_some,
    Option.getD_some]
  exact Option.some.inj h2

/-- The first three words are the scalar returned by a successful front read. -/
theorem scalarAt_of_bytesAt (h : BytesAt d q bs) (hlen : 24 ≤ bs.length) :
    EWAt d q ⟨wordAt bs 0, wordAt bs 8, wordAt bs 16⟩ := by
  refine ewAt_iff.mpr ⟨?_, wordAt_of_bytesAt h (by omega), wordAt_of_bytesAt h (by omega)⟩
  simpa only [off_zero] using wordAt_of_bytesAt h (o := 0) (by omega)

/-- The first four words are the model's digest, whether the token came from the front or back. -/
theorem digestAt_of_bytesAt (h : BytesAt d q bs) (hlen : 32 ≤ bs.length) :
    WordsAt d q (digestWords bs).toList := by
  change WordsAt d q [wordAt bs 0, wordAt bs 8, wordAt bs 16, wordAt bs 24]
  simp only [wordsAt_cons, off_off]
  exact ⟨by simpa only [off_zero] using wordAt_of_bytesAt h (o := 0) (by omega),
    wordAt_of_bytesAt h (by omega), wordAt_of_bytesAt h (by omega), wordAt_of_bytesAt h (by omega),
    wordsAt_nil _ _⟩

/-- Advancing the front cursor preserves the proof area and produces a non-null address, even
when it consumes the last byte. -/
theorem sliceAt_advance {d' : Mem 64} {p : BitVec 64} {a : Region} {n : Nat}
    (hn : n ≤ bs.length) (hend : a.addr.toNat + a.size < 2 ^ 64) (hq : q ≠ 0)
    (ha : InArea a q bs.length) (hb : BytesAt d' q bs)
    (hp : WordAt d' p (UInt64.ofBitVec (off q n)))
    (hl : WordAt d' (off p 8) (bs.drop n).length.toUInt64) :
    SliceAt d' p a (bs.drop n) := by
  by_cases hn0 : n = 0
  · subst n
    rw [off_zero] at hp
    exact ⟨q, hq, hp, hl, hb, ha⟩
  · obtain ⟨hstart, hstop⟩ := ha (by omega)
    have hnat := toNat_off (b := q) (j := n) (by omega)
    refine ⟨off q n, ?_, hp, hl, bytesAt_drop hb n, ?_⟩
    · intro hz
      rw [hz] at hnat
      have hz0 : (0 : BitVec 64).toNat = 0 := rfl
      omega
    · intro _
      rw [hnat, List.length_drop]
      omega

/-- Retreating the back cursor leaves the proof slice's address unchanged. -/
theorem sliceAt_retreat {d' : Mem 64} {p : BitVec 64} {a : Region} {n : Nat}
    (hq : q ≠ 0) (ha : InArea a q bs.length) (hb : BytesAt d' q bs)
    (hp : WordAt d' p (UInt64.ofBitVec q))
    (hl : WordAt d' (off p 8) (bs.take n).length.toUInt64) :
    SliceAt d' p a (bs.take n) := by
  refine ⟨q, hq, hp, hl, bytesAt_take hb n, ?_⟩
  rw [InArea, List.length_take]
  intro h
  obtain ⟨hstart, hstop⟩ := ha (by omega)
  exact ⟨hstart, by omega⟩

end

end NativeRustcVm.Transcript
