module

public import X86.Pilot.PSumFoldKit
public meta import X86.Code.F.Sumcheck_product_sumcheck
public meta import X86.Sym

/-!
# `sumcheck::product_sumcheck`: an element (64 to 64, 62 or 142)

The sums' prefix over the first `c width + j` low indices (`psums`), one term per element turn (`psums_succ`); the
element turn's walk (`w64_ok`) adds `RZ`'s and `RI`'s lanes, the products of `a[i]`, `b[i]` and of the sums with
`a[i + width]`, `b[i + width]` (regions 1 to 4 of `EL`, `i = 2 width c + j`).
-/

namespace X86.Pilot.PSumElem

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.PSum X86.Pilot.PSumDefs X86.Pilot.PSumCuts X86.Pilot.PSumKit X86.Pilot.PSumKeep
  X86.Pilot.PSumStep X86.Pilot.PSumFoldKit X86.Pilot.PSumWalks X86.Code.F.Sumcheck_product_sumcheck
open X86.Pilot.ADCallees (blkR)
open X86.Pilot.LayerMulAdd (pxor mulP)

@[expose] public section

/-! ## The sums' prefixes -/

theorem flatMap_split {α : Type} (f : Nat → List α) {c : Nat} :
    ∀ {N : Nat}, c < N → ∃ R, (List.range N).flatMap f = (List.range c).flatMap f ++ f c ++ R
  | 0, h => absurd h (by omega)
  | N + 1, h => by
    rw [List.range_succ, List.flatMap_append]
    by_cases hc : c < N
    · obtain ⟨R, hR⟩ := flatMap_split f hc
      exact ⟨R ++ f N, by rw [hR]; simp⟩
    · obtain rfl : c = N := by omega
      exact ⟨[], by simp⟩

theorem flatMap_len {α : Type} {f : Nat → List α} {w : Nat} (hf : ∀ i, (f i).length = w) :
    ∀ c, ((List.range c).flatMap f).length = c * w
  | 0 => by simp
  | c + 1 => by rw [List.range_succ, List.flatMap_append, List.length_append, flatMap_len hf c]; simp [hf, Nat.succ_mul]

theorem take_flatMap {α : Type} {f : Nat → List α} {w : Nat} (hf : ∀ i, (f i).length = w) {N c j : Nat}
    (hc : c < N) (hj : j ≤ w) :
    ((List.range N).flatMap f).take (c * w + j) = (List.range c).flatMap f ++ (f c).take j := by
  obtain ⟨R, hR⟩ := flatMap_split f hc
  rw [hR, List.append_assoc, List.take_append, List.take_of_length_le (by rw [flatMap_len hf]; omega),
    flatMap_len hf, show c * w + j - c * w = j by omega, List.take_append_of_le_length (by rw [hf]; exact hj)]

theorem blk_len (w c : Nat) : ((List.range w).map fun j => 2 * w * c + j).length = w := by simp

theorem take_blk (w c j : Nat) (hj : j ≤ w) :
    ((List.range w).map fun j => 2 * w * c + j).take j = (List.range j).map fun j => 2 * w * c + j := by
  rw [← List.map_take, List.take_range, Nat.min_eq_left hj]

/-- **One term more.** -/
theorem psums_succ {m : MachineData} {g : G} {c j : Nat} (hc : c < nch m g) (hj : j < wOf m) :
    psums m g (c * wOf m + j + 1) = term g.a g.b (wOf m) (psums m g (c * wOf m + j)) (2 * wOf m * c + j) := by
  have hc' : c < min (g.a.length / (2 * wOf m)) (g.b.length / (2 * wOf m)) := hc
  unfold psums lows
  rw [Nat.add_assoc, take_flatMap (blk_len _) hc' hj, take_flatMap (blk_len _) hc' (by omega : j ≤ wOf m),
    take_blk _ _ _ hj, take_blk _ _ _ (by omega), List.range_succ, List.map_append, ← List.append_assoc,
    List.foldl_append]
  rfl

/-- **All the terms.** -/
theorem psums_all (m : MachineData) (g : G) : psums m g (nch m g * wOf m) = sm m g := by
  unfold psums sm sums
  rw [List.take_of_length_le (by unfold lows; rw [flatMap_len (blk_len _)]; exact Nat.le_refl _)]

end

end X86.Pilot.PSumElem
