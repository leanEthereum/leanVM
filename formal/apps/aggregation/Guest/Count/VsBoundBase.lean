/-
  Guest.Count.VsBoundBase

  `open_stacked`'s bound per arm (`osC`), and by the lookups by index (`osCF`); `osC m = osCF m`
  (`osC_eq_fast`), and `osBosAt` at the deployed frame sizes is `osC` (`osBosAt_eq`).
-/

module

public import Guest.Count.VsOsDefs
import Guest.Functions.Whir.RateFree
public import Guest.Functions.Place.OsSpec

namespace LeanVM.Guest.Count

open LeanVM.Guest.Core LeanVM.Guest.Functions.Whir

@[expose] public section

/-- `open_stacked`'s words at the arm `m`, the largest over the rates. -/
noncomputable def osC (m : ℕ) : ℕ :=
  ((List.range ligNRates).map fun ri ↦ Functions.osBos BytecodeLevel.fs wSBos (Functions.openStackedName m) (osCfgR m ri)).foldl
    max 0

theorem foldl_max_map_add {α : Type} (f : α → ℕ) (a b : ℕ) :
    ∀ (l : List α) (acc : ℕ), (l.map fun x ↦ a + f x + b).foldl max (a + acc + b) = a + (l.map f).foldl max acc + b
  | [], _ => rfl
  | x :: l, acc => by
    rw [List.map_cons, List.map_cons, List.foldl_cons, List.foldl_cons,
      show max (a + acc + b) (a + f x + b) = a + max acc (f x) + b by omega]
    exact foldl_max_map_add f a b l _

theorem foldl_max_map_add0 {α : Type} (f : α → ℕ) (a b : ℕ) :
    ∀ (l : List α), l ≠ [] → (l.map fun x ↦ a + f x + b).foldl max 0 = a + (l.map f).foldl max 0 + b
  | x :: l, _ => by
    rw [List.map_cons, List.map_cons, List.foldl_cons, List.foldl_cons, Nat.zero_max, Nat.zero_max]
    exact foldl_max_map_add f a b l (f x)

/-- `osCF` is `osC`: the calls are the same at every rate (`Whir.osBody_rate`). -/
theorem osC_eq_fast (m : ℕ) : osC m = osCF m := by
  have hK (ri : ℕ) : Functions.osKidsB BytecodeLevel.fs wSBos (osCfgR m ri) = Functions.osKidsB BytecodeLevel.fs wSBos (osCfg m) := by
    unfold Functions.osKidsB Functions.osCallees
    rw [← osBody_rate]
  unfold osC osCF osCFWith Functions.osBos
  rw [fsFast_eq]
  simp only [hK]
  exact foldl_max_map_add0 _ _ _ _ (by decide)

/-- `osBosAt` at an arm is `osC`. -/
theorem osBosAt_eq (μ : ℕ) :
    Functions.osBosAt BytecodeLevel.fs wSBos μ = osC (μ - minOpenLog) := by
  unfold Functions.osBosAt osC openName
  rfl

end
end LeanVM.Guest.Count
