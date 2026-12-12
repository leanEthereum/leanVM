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

end

end NativeRustcVm.Transcript
