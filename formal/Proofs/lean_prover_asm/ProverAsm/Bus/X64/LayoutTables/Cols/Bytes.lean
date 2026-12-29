module

public import Common.ByteArray
public import ProverAsm.Model.Layout.Verifier.Words

/-!
# `cols`: strings as their bytes

The code compares a column with a name byte by byte (`Res`): the bytes matched, `r`, are at most the shorter length,
the bytes below `r` agree, and below the shorter length byte `r` differs. The test after it, `r` both lengths, holds
exactly when the two byte lists are equal (`res_iff`), that is when the strings are (`bytes_inj`). The first column
equal to a name is its index (`colIndex_eq`), and a name among the columns is equal to one of them (`miss_all`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Cols

open ProverAsm.Model.Layout.Verifier

@[expose] public section

/-- A string's UTF-8 bytes. -/
abbrev bytes (s : String) : List UInt8 := s.toUTF8.toList

theorem toList_loop (b : ByteArray) :
    ∀ (n i : Nat) (r : List UInt8), b.size - i = n → ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i
  | 0, i, r, h => by
    rw [ByteArray.toList.loop]
    split
    · omega
    · rw [List.drop_eq_nil_of_le (by simp only [Array.length_toList]; exact Nat.le_of_not_lt ‹_›), List.append_nil]
  | n + 1, i, r, h => by
    rw [ByteArray.toList.loop]
    split
    · rename_i hi
      rw [toList_loop b n (i + 1) _ (by omega), List.reverse_cons, List.append_assoc]
      congr 1
      rw [List.drop_eq_getElem_cons (i := i) (by simpa using hi)]
      simp only [Array.getElem_toList, List.singleton_append]
      congr 1
      exact getElem!_pos b.data i hi
    · omega

theorem toList_eq (b : ByteArray) : b.toList = b.data.toList := by
  rw [ByteArray.toList, toList_loop b _ 0 [] rfl, List.reverse_nil, List.nil_append, List.drop_zero]

theorem bytes_length (s : String) : (bytes s).length = s.utf8ByteSize := String.length_toList_toUTF8 s

/-- **A string is its bytes.** -/
theorem bytes_inj {s t : String} (h : bytes s = bytes t) : s = t := by
  rw [bytes, bytes, toList_eq, toList_eq] at h
  exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp h))

/-- What the byte compare of `a` with `b` gives: `r` bytes matched. -/
def Res (a b : List UInt8) (r : Nat) : Prop :=
  r ≤ min a.length b.length ∧ (∀ t < r, a[t]? = b[t]?) ∧ (r < min a.length b.length → a[r]? ≠ b[r]?)

/-- **The test after the compare**: `r` both lengths exactly when the bytes are equal. -/
theorem res_iff {a b : List UInt8} {r : Nat} (h : Res a b r) : (r = a.length ∧ r = b.length) ↔ a = b := by
  obtain ⟨hle, heq, hne⟩ := h
  constructor
  · rintro ⟨ha, hb⟩
    refine List.ext_getElem? fun t => ?_
    by_cases ht : t < r
    · exact heq t ht
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · rintro rfl
    by_cases hr : r < a.length
    · exact absurd rfl (hne (by omega))
    · omega

/-- No byte compared: both lengths `0` or not. -/
theorem res_zero {a b : List UInt8} (h : min a.length b.length = 0) : Res a b 0 :=
  ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _), fun h' => absurd h' (by omega)⟩

/-- The column at `i`, `""` past the end. -/
abbrev colAt (cs : List String) (i : Nat) : String := cs.getD i ""

theorem colAt_eq {cs : List String} {i : Nat} (hi : i < cs.length) : colAt cs i = cs[i] := by
  simp [colAt, hi]

/-- **The first column equal to a name is its index.** -/
theorem colIndex_eq {cs : List String} {x : String} {i : Nat} (hi : i < cs.length) (heq : colAt cs i = x)
    (hmiss : ∀ i' < i, colAt cs i' ≠ x) : colIndex cs x = i := by
  unfold colIndex
  rw [List.findIdx_eq hi]
  refine ⟨by rw [beq_iff_eq, ← colAt_eq hi]; exact heq, fun i' hi' => ?_⟩
  rw [beq_eq_false_iff_ne, ← colAt_eq (by omega)]
  exact hmiss i' hi'

/-- **A name among the columns is one of them.** -/
theorem miss_all {cs : List String} {x : String} (hx : x ∈ cs) (hmiss : ∀ i' < cs.length, colAt cs i' ≠ x) : False := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact hmiss i hi (colAt_eq hi)

end

end ProverAsm.Bus.X64.LayoutTables.Cols
