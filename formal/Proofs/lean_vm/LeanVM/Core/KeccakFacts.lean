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

`Holds L pc fp (.keccak m0 m1 m2 m3 tail b8 cap out x0 x1 f)` reads seventeen cells (`keccakInOff`) and,
by the flags, writes or places its output in the run from `out`. `keccakHolds_of_holds` gives the core
atom's relation (`Core.KeccakHolds`) on the words of those cells, the output run's `keccakOutCount f`
cells read one by one; `holds_keccak_of` is the converse, for completeness.
-/

namespace LeanVM.Core

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

theorem mapM_eq_some_map {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ l : List α, (∀ x ∈ l, f x = some (g x)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a (by simp), mapM_eq_some_map f g l fun x hx ↦ h x (by simp [hx])]
    rfl

/-- The cells `0` to `n - 1` read in order are `os`, each holding its word. -/
theorem mapM_range_getD {α : Type} (f : ℕ → Option α) (os : List α) (d : α)
    (h : ∀ k < os.length, f k = some (os.getD k d)) : (List.range os.length).mapM f = some os := by
  rw [mapM_eq_some_map f (fun k ↦ os.getD k d) _ fun k hk ↦ h k (List.mem_range.mp hk)]
  refine congrArg some (List.ext_getElem (by simp) fun i h1 h2 ↦ ?_)
  simp [List.getD_eq_getElem?_getD, h2]

/-- The words `mapM` reads, each at its index, are in order. -/
theorem mapM_range_spec {α : Type} {f : ℕ → Option α} (d : α) : ∀ {n : ℕ} {ws : List α},
    (List.range n).mapM f = some ws → ws.length = n ∧ ∀ k < n, f k = some (ws.getD k d)
  | 0, ws, h => by
    simp only [List.range_zero, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
  | n + 1, ws, h => by
    rw [List.range_succ, List.mapM_append] at h
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨as, has, b, ⟨b0, hb0, _, rfl, rfl⟩, rfl⟩ := h
    obtain ⟨hl, hk⟩ := mapM_range_spec d has
    refine ⟨by simp [hl], fun k hk' ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt | rfl
    · rw [hk k hlt, List.getD_append _ _ _ _ (by omega)]
    · rw [hb0, List.getD_append_right _ _ _ _ (by omega), hl, Nat.sub_self]
      rfl

variable {κ : ℕ} (L : MemoryImage κ)

/-- **A `KECCAK` on cells holding its words holds**: its read cells hold `ws`, its output run `os`,
and `ws` and `os` are in its relation (`Core.KeccakHolds`). -/
theorem holds_keccak_of {pc m0 m1 m2 m3 t b8 cap out x0 x1 : ℕ} {fp : K} {f : KeccakFlags}
    {ws os : List E}
    (hi : ∀ c < 17, L.read (fp * addressOfIndex (keccakInOff m0 m1 m2 m3 t b8 cap x0 x1 c)) =
      some (ws.getD c 0))
    (hl : os.length = keccakOutCount f)
    (ho : ∀ k < keccakOutCount f, L.read (fp * addressOfIndex (out + k)) = some (os.getD k 0))
    (h : KeccakHolds f ws os) : Holds L pc fp (.keccak m0 m1 m2 m3 t b8 cap out x0 x1 f) := by
  obtain ⟨input, hin, hw⟩ := h
  refine ⟨cellsOf ws, fun c ↦ hi c.val c.isLt, input, hin, ?_⟩
  unfold KeccakWritesAt
  unfold KeccakWrites at hw
  cases hp : f.place with
  | some c =>
    rw [hp] at hw
    refine ⟨os, ?_, hw⟩
    have hlp : os.length = placedCells c := by
      simpa [keccakOutCount, KeccakFlagBits.written, hp] using hl
    rw [← hlp]
    exact mapM_range_getD _ os 0 fun k hk ↦ ho k (by rw [← hl]; exact hk)
  | none =>
    rw [hp] at hw
    intro c hc
    rw [ho c.val hc, hw c hc]

/-- **A `KECCAK` that holds relates its cells' words**: the words `ws` of its seventeen read cells
and `os` of its output run's `keccakOutCount f` cells are in the core atom's relation. -/
theorem keccakHolds_of_holds {pc m0 m1 m2 m3 t b8 cap out x0 x1 : ℕ} {fp : K} {f : KeccakFlags}
    (h : Holds L pc fp (.keccak m0 m1 m2 m3 t b8 cap out x0 x1 f)) :
    ∃ ws os : List E, ws.length = 17 ∧ os.length = keccakOutCount f ∧
      (∀ c < 17, L.read (fp * addressOfIndex (keccakInOff m0 m1 m2 m3 t b8 cap x0 x1 c)) =
        some (ws.getD c 0)) ∧
      (∀ k < keccakOutCount f, L.read (fp * addressOfIndex (out + k)) = some (os.getD k 0)) ∧
      KeccakHolds f ws os := by
  obtain ⟨cells, hr, input, hin, hw⟩ := h
  let ws := (List.finRange 17).map cells
  have hc : cellsOf ws = cells := by
    funext c
    simp [cellsOf, ws, List.getD_eq_getElem?_getD]
  have hws : ∀ c (hc : c < 17), ws.getD c 0 = cells ⟨c, hc⟩ := fun c hc ↦ by
    simp [ws, List.getD_eq_getElem?_getD, hc]
  have hwl : ws.length = 17 := by simp [ws]
  have hrd : ∀ c < 17, L.read (fp * addressOfIndex (keccakInOff m0 m1 m2 m3 t b8 cap x0 x1 c)) =
      some (ws.getD c 0) := fun c hc ↦ by rw [hws c hc]; exact hr ⟨c, hc⟩
  have hin' : keccakInput f (cellsOf ws) = some input := by rw [hc]; exact hin
  unfold KeccakWritesAt at hw
  cases hp : f.place with
  | some c =>
    rw [hp] at hw
    obtain ⟨os, hos, hz, hb⟩ := hw
    have hn : keccakOutCount f = placedCells c := by
      simp only [keccakOutCount, KeccakFlagBits.written, hp]
    obtain ⟨hl, hk⟩ := mapM_range_spec 0 hos
    refine ⟨ws, os, hwl, by rw [hn, hl], hrd, fun k hk' ↦ ?_, input, hin', ?_⟩
    · exact hk k (by omega)
    · unfold KeccakWrites
      rw [hp]
      exact ⟨hz, hb⟩
  | none =>
    rw [hp] at hw
    let os := (List.range (keccakOutCount f)).map fun k ↦
      if hk : k < 13 then cellsOfState (keccakF1600 input) f.outOdd ⟨k, hk⟩ else 0
    have hle : keccakOutCount f ≤ 13 := by
      simp only [keccakOutCount, KeccakFlagBits.written, hp]
      split <;> omega
    have hos : ∀ k (hk : k < keccakOutCount f), os.getD k 0 =
        cellsOfState (keccakF1600 input) f.outOdd ⟨k, Nat.lt_of_lt_of_le hk hle⟩ := fun k hk ↦ by
      simp [os, List.getD_eq_getElem?_getD, hk, show k < 13 by omega]
    refine ⟨ws, os, hwl, by simp [os], hrd, fun k hk ↦ ?_, input, hin', ?_⟩
    · rw [hos k hk]
      exact hw ⟨k, by omega⟩ hk
    · unfold KeccakWrites
      rw [hp]
      intro c hc'
      exact hos c.val hc'

end
end LeanVM.Core
