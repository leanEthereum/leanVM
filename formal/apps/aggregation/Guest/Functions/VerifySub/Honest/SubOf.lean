/-
  Guest.Functions.VerifySub.Honest.SubOf

  Slices of a layout's entries: their words are read where the layout's are, and lie in its region.
-/

module

public import Guest.Functions.VerifySub.Honest.Kids

/-!
# Slices

`SubOf L q`: `q`'s words are a slice of an entry of `L`. On a memory holding `L` they are read at `q.1`
(`subOf_memL`) and lie in `L`'s region (`subOf_region`); a slice of a slice is one (`subOf_sub`).
`kidLins_memL`: the words callees read are in memory when each entry is a slice of a layout in memory.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory
open Common.Parameters

@[expose] public section

/-- `q`'s words are a slice of an entry of `L`. -/
def SubOf (L : Main.Layout) (q : ℕ × List E) : Prop :=
  ∃ q' ∈ L, ∃ off, q.1 = q'.1 + off ∧ off + q.2.length ≤ q'.2.length ∧
    q.2 = (q'.2.drop off).take q.2.length

theorem subOf_self {L : Main.Layout} {q : ℕ × List E} (hq : q ∈ L) : SubOf L q :=
  ⟨q, hq, 0, by simp, by simp, by simp⟩

theorem subOf_memL {rd : Reader} {L : Main.Layout} (hL : Main.MemL rd L) {q : ℕ × List E}
    (h : SubOf L q) : ReadsAt rd (ofK (addressOfIndex q.1)) q.2 := by
  obtain ⟨q', hq', off, h1, h2, h3⟩ := h
  have hr := hL q' hq'
  intro k hk
  have := hr (off + k) (by omega)
  rw [h1, ← ofK_addr_mul_gen_pow, loadHolds_mul_gen_pow]
  have e : q.2[k] = q'.2[off + k] := by
    have : q.2[k] = ((q'.2.drop off).take q.2.length)[k]'(by rw [← h3]; exact hk) := by
      congr 1
    rw [this, List.getElem_take, List.getElem_drop]
  rw [e]; exact this

theorem subOf_region {L : Main.Layout} {q : ℕ × List E} (h : SubOf L q) {i : ℕ} (h1 : q.1 ≤ i)
    (h2 : i < q.1 + q.2.length) : Main.RegionL L i := by
  obtain ⟨q', hq', off, e1, e2, -⟩ := h
  exact ⟨q', hq', by omega, by omega⟩

/-- A slice of an entry. -/
theorem subOf_slice {L : Main.Layout} {b : ℕ} {xs : List E} (hq : (b, xs) ∈ L) (off : ℕ)
    (ys : List E) (hl : off + ys.length ≤ xs.length) (hy : ys = (xs.drop off).take ys.length) :
    SubOf L (b + off, ys) :=
  ⟨(b, xs), hq, off, rfl, hl, hy⟩

/-- A middle piece of an entry's words. -/
theorem subOf_mid {L : Main.Layout} {b : ℕ} {P X R : List E} (hq : (b, P ++ X ++ R) ∈ L) :
    SubOf L (b + P.length, X) :=
  subOf_slice hq _ _ (by simp) (by rw [List.append_assoc, List.drop_left, List.take_left])

/-- A slice of a slice. -/
theorem subOf_sub {L : Main.Layout} {b : ℕ} {xs : List E} (h : SubOf L (b, xs)) (off : ℕ)
    (ys : List E) (hl : off + ys.length ≤ xs.length) (hy : ys = (xs.drop off).take ys.length) :
    SubOf L (b + off, ys) := by
  obtain ⟨q', hq', o, e1, e2, e3⟩ := h
  simp only at e1 e2 e3
  have e4 : ys = ((q'.2.drop o).drop off).take ys.length := by
    conv_lhs => rw [hy]
    rw [e3, List.drop_take, List.take_take, min_eq_left (by omega)]
  refine ⟨q', hq', o + off, ?_, ?_, ?_⟩
  · show b + off = q'.1 + (o + off); omega
  · show o + off + ys.length ≤ q'.2.length; omega
  · show ys = (q'.2.drop (o + off)).take ys.length
    conv_lhs => rw [e4]
    rw [List.drop_drop]

/-- A prefix of a slice. -/
theorem subOf_take {L : Main.Layout} {b : ℕ} {xs : List E} (h : SubOf L (b, xs)) (n : ℕ) :
    SubOf L (b, xs.take n) := by
  have := subOf_sub h 0 (xs.take n) (by simp) (by
    rw [List.drop_zero, List.length_take]; exact List.take_eq_take_min)
  rwa [Nat.add_zero] at this

/-- **The words the callees read are in memory**, each entry a slice of a layout in memory. -/
theorem kidLins_memL {rd : Reader} {ks : List Kid} {L : Main.Layout} (hL : Main.MemL rd L)
    (h : ∀ k ∈ ks, ∀ q ∈ k.Lin, SubOf L q) : Main.MemL rd (Kid.lins ks) :=
  memL_lins fun k hk q hq ↦ subOf_memL hL (h k hk q hq)

end
end LeanVM.Guest.Functions.VerifySub
