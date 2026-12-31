/-
  LeanVM.Core.KeccakFacts

  A `KECCAK` in offset form and the core atom's relation: each gives the other on the words of
  its cells.
-/

module

public import LeanVM.Core.Logic
public import LeanVM.Core
import Mathlib.Data.List.GetD

/-!
# A `KECCAK`'s relation on its cells

`Holds L fp (.keccak o0 … o8 cap out f)` reads thirteen words (`keccakInOff`) and writes the words of its output in
the run from `out`. `keccakHolds_of_holds` gives the core atom's relation (`Core.KeccakHolds`) on the words of those
cells, the output run's `keccakOutCount f`; `holds_keccak_of` is the converse, for completeness.
-/

namespace LeanVM.Core

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

variable {κ : ℕ} (L : MemoryImage κ)

/-- **A `KECCAK` on cells holding its words holds**: its read cells hold `ws`, its output run `os`,
and `ws` and `os` are in its relation (`Core.KeccakHolds`). -/
theorem holds_keccak_of {o0 o1 o2 o3 o4 o5 o6 o7 o8 cap out : ℕ} {fp : K} {f : KeccakFlags} {ws os : List E}
    (hi : ∀ c < 13, L.read (fp * addressOfIndex (keccakInOff o0 o1 o2 o3 o4 o5 o6 o7 o8 cap c)) = some (ws.getD c 0))
    (ho : ∀ k < keccakOutCount f, L.read (fp * addressOfIndex (out + k)) = some (os.getD k 0))
    (h : KeccakHolds f ws os) : Holds L fp (.keccak o0 o1 o2 o3 o4 o5 o6 o7 o8 cap out f) := by
  obtain ⟨input, hin, hw⟩ := h
  refine ⟨cellsOf ws, fun c ↦ hi c.val c.isLt, input, hin, fun k hk ↦ ?_⟩
  rw [ho k.val (by rwa [length_keccakWritten] at hk), hw k hk]

/-- **A `KECCAK` that holds relates its cells' words**: the words `ws` of its thirteen read cells
and `os` of its output run's `keccakOutCount f` cells are in the core atom's relation. -/
theorem keccakHolds_of_holds {o0 o1 o2 o3 o4 o5 o6 o7 o8 cap out : ℕ} {fp : K} {f : KeccakFlags}
    (h : Holds L fp (.keccak o0 o1 o2 o3 o4 o5 o6 o7 o8 cap out f)) :
    ∃ ws os : List E, ws.length = 13 ∧ os.length = keccakOutCount f ∧
      (∀ c < 13, L.read (fp * addressOfIndex (keccakInOff o0 o1 o2 o3 o4 o5 o6 o7 o8 cap c)) =
        some (ws.getD c 0)) ∧
      (∀ k < keccakOutCount f, L.read (fp * addressOfIndex (out + k)) = some (os.getD k 0)) ∧
      KeccakHolds f ws os := by
  obtain ⟨cells, hr, input, hin, hw⟩ := h
  have hc : ∀ c (hc : c < 13), ((List.finRange 13).map cells).getD c 0 = cells ⟨c, hc⟩ := fun c hc ↦ by
    simp [List.getD_eq_getElem?_getD, hc]
  have hle : keccakOutCount f ≤ 13 := by
    unfold keccakOutCount KeccakWrite.words
    split <;> decide
  refine ⟨(List.finRange 13).map cells, keccakWritten f.write (keccakF1600 input), by simp, length_keccakWritten _ _,
    fun c h ↦ by rw [hc c h]; exact hr ⟨c, h⟩, fun k hk ↦ ?_, input, ?_, fun _ _ ↦ rfl⟩
  · exact hw ⟨k, Nat.lt_of_lt_of_le hk hle⟩ (by rwa [length_keccakWritten])
  · rw [show cellsOf ((List.finRange 13).map cells) = cells from funext fun c ↦ hc c.val c.isLt]
    exact hin

end
end LeanVM.Core
