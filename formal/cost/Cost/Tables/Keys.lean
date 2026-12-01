module

public import LeanVM.Ram.Dict

/-!
# Tables in one dictionary

Several tables share one dictionary (`Ram.Dict`): the key of `k` in table `t < 256` is
`k <<< 8 ||| t` (`tagKey`, injective: `tagKey_inj`). A table read only through its tag starts
`Fresh`.
-/

namespace LeanVM.Ram

@[expose] public section

/-- The key of `k` in table `t < 256`. -/
def tagKey (t k : ℕ) : ℕ := k <<< 8 ||| t

theorem tagKey_eq {t : ℕ} (ht : t < 256) (k : ℕ) : tagKey t k = k * 256 + t := by
  rw [tagKey, ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using ht), Nat.shiftLeft_eq]

theorem tagKey_inj {t t' k k' : ℕ} (ht : t < 256) (ht' : t' < 256) :
    tagKey t k = tagKey t' k' ↔ t = t' ∧ k = k' := by
  rw [tagKey_eq ht, tagKey_eq ht']
  omega

theorem get_set_ne_tag (d : Dict) {t t' : ℕ} (ht : t < 256) (ht' : t' < 256) (h : t' ≠ t)
    (k k' v : ℕ) : (d.set (tagKey t k) v).get (tagKey t' k') = d.get (tagKey t' k') :=
  Dict.get_set_of_ne _ _ fun hk ↦ h ((tagKey_inj ht' ht).1 hk).1

/-- Table `t` of `d` is empty. -/
def Fresh (d : Dict) (t : ℕ) : Prop := ∀ k, d.get (tagKey t k) = 0

theorem fresh_empty (t : ℕ) : Fresh Dict.empty t := fun _ ↦ rfl

end

end LeanVM.Ram
