module

public import X86.Pilot.LeafBalanceRootPushKit

/-!
# `prove_balance`: the push with `mu` odd (718 to 745), the memory

`pushOdd`: the store's cut from the product's end when `mu` is odd. The walk writes the levels' length back (one more)
and the top's header in the levels' block (its values' header as it was, its runs `{0, 8, 0}`); every other owned
block lies apart from the levels' block. `levSplit`: one tree's levels' blocks among the three's; `flat3_push`: the
three trees' lists with one grown.
-/

namespace X86.Pilot.LeafBalanceRoot

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

theorem flat3 {α : Type} (h : Nat → List α) : (List.range 3).flatMap h = h 0 ++ (h 1 ++ h 2) := by
  rw [show List.range 3 = [0, 1, 2] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- **Three trees' lists with tree `t`'s grown by `x`**: a permutation of the old ones then `x`. -/
theorem flat3_push {α : Type} [DecidableEq α] {f g : Nat → List α} {t : Nat} (ht : t < 3) {x : List α}
    (hg : ∀ t' < 3, g t' = if t' = t then f t' ++ x else f t') :
    ((List.range 3).flatMap g).Perm ((List.range 3).flatMap f ++ x) := by
  rw [flat3, flat3, hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), List.perm_iff_count]
  intro a
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;>
    simp only [List.count_append, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
      show (0 : Nat) ≠ 1 by decide, show (2 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 2 by decide,
      show (1 : Nat) ≠ 2 by decide] <;> omega

/-- **One tree's levels' blocks among the three's.** -/
theorem levSplit (d : DataMem) (m : MachineData) {t : Nat} (ht : t < 3) : ∃ X1 X2,
    levsBlks d m = X1 ++ levBlks d (fa m (1728 + 24 * t)) ++ X2 ∧
    ∀ t' < 3, t' ≠ t → ∀ r ∈ levBlks d (fa m (1728 + 24 * t')), r ∈ X1 ++ X2 := by
  have e : levsBlks d m = levBlks d (fa m (1728 + 24 * 0)) ++ (levBlks d (fa m (1728 + 24 * 1)) ++
      levBlks d (fa m (1728 + 24 * 2))) := flat3 _
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
  · refine ⟨[], levBlks d (fa m (1728 + 24 * 1)) ++ levBlks d (fa m (1728 + 24 * 2)), by rw [e, List.nil_append],
      fun t' ht' hne r hr => ?_⟩
    rcases (by omega : t' = 1 ∨ t' = 2) with rfl | rfl
    · exact List.mem_append_right _ (List.mem_append_left _ hr)
    · exact List.mem_append_right _ (List.mem_append_right _ hr)
  · refine ⟨levBlks d (fa m (1728 + 24 * 0)), levBlks d (fa m (1728 + 24 * 2)), by rw [e, List.append_assoc],
      fun t' ht' hne r hr => ?_⟩
    rcases (by omega : t' = 0 ∨ t' = 2) with rfl | rfl
    · exact List.mem_append_left _ hr
    · exact List.mem_append_right _ hr
  · refine ⟨levBlks d (fa m (1728 + 24 * 0)) ++ levBlks d (fa m (1728 + 24 * 1)), [],
      by rw [e, List.append_nil, List.append_assoc], fun t' ht' hne r hr => ?_⟩
    rcases (by omega : t' = 0 ∨ t' = 1) with rfl | rfl
    · exact List.mem_append_left _ (List.mem_append_left _ hr)
    · exact List.mem_append_left _ (List.mem_append_right _ hr)

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

end

end

end X86.Pilot.LeafBalanceRoot
