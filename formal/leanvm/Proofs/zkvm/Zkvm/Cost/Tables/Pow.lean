module

public import Cost.Tables.Keys
public import Zkvm.Cost.Lang
import Isa.Semantics.Lemmas
public import Spec.Common.Field
import Isa.Parameters.Generator

/-!
# The table of powers of `g`

Table `t` maps the lane of `g^i` to `i + 1` (`powTableD`, filled from `x = g^i` on), so the index
of an address is one read. **`powsOK_powTableD`**: filled from a table holding the first `i`
powers, it holds the first `i + n` (`PowsOK`), on at most `2^64 − 1` powers (the lanes of distinct
powers below the order of `g` differ); it keeps every other table (`get_powTableD_of_ne`).
-/

namespace LeanVM.Ram

open Cost.Ram

open LeanVM.Parameters LeanVM.Semantics Common Common.Parameters

@[expose] public section

/-- Table `t` maps the lane of `x·g^j` to `i + j + 1`, for `j < n`. -/
def powTableD (t : ℕ) : Dict → ℕ → ℕ → K → Dict
  | d, 0, _, _ => d
  | d, n + 1, i, x => powTableD t (d.set (tagKey t x.lane.toNat) (i + 1)) n (i + 1) (x * g)

/-- **Table `t` holds the first `N` powers of `g`**: `i + 1` at the lane of `g^i`, `i < N`, `0` at
every other lane. -/
def PowsOK (d : Dict) (t N : ℕ) : Prop :=
  ∀ x c, d.get (tagKey t x.lane.toNat) = c + 1 ↔ c < N ∧ addressOfIndex c = x

theorem powsOK_zero {d : Dict} {t : ℕ} (hd : Fresh d t) : PowsOK d t 0 := fun x c ↦ by
  rw [hd]
  omega

theorem lane_inj {x y : K} (h : x.lane.toNat = y.lane.toNat) : x = y :=
  K.lane_injective (UInt64.toNat_inj.1 h)

theorem PowsOK.set {d : Dict} {t i : ℕ} (ht : t < 256) (hd : PowsOK d t i)
    (hi : i < 2 ^ 64 - 1) :
    PowsOK (d.set (tagKey t (addressOfIndex i).lane.toNat) (i + 1)) t (i + 1) := by
  intro x c
  by_cases hx : addressOfIndex i = x
  · subst hx
    rw [Dict.get_set_self]
    refine ⟨fun h ↦ ⟨by omega, by rw [show c = i by omega]⟩, fun ⟨hc, h⟩ ↦ ?_⟩
    rw [gpow_injOn (show c < 2 ^ 64 - 1 by omega) hi h]
  · rw [Dict.get_set_of_ne _ _ fun h ↦ hx (lane_inj ((tagKey_inj ht ht).1 h).2).symm, hd]
    exact ⟨fun ⟨hc, h⟩ ↦ ⟨by omega, h⟩,
      fun ⟨hc, h⟩ ↦ ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc) fun hci ↦ hx (hci ▸ h), h⟩⟩

/-- **The fill holds the first `i + n` powers.** -/
theorem powsOK_powTableD {t : ℕ} (ht : t < 256) : ∀ (n : ℕ) {d : Dict} {i : ℕ}, PowsOK d t i →
    i + n ≤ 2 ^ 64 - 1 → PowsOK (powTableD t d n i (addressOfIndex i)) t (i + n)
  | 0, _, _, hd, _ => hd
  | n + 1, _, i, hd, hn => by
    rw [powTableD, show addressOfIndex i * g = addressOfIndex (i + 1) from (pow_succ g i).symm,
      show i + (n + 1) = i + 1 + n by omega]
    exact powsOK_powTableD ht n (hd.set ht (by omega)) (by omega)

/-- The fill leaves every other table. -/
theorem get_powTableD_of_ne {t t' : ℕ} (ht : t < 256) (ht' : t' < 256) (h : t' ≠ t) (k : ℕ) :
    ∀ (n : ℕ) (d : Dict) (i : ℕ) (x : K),
      (powTableD t d n i x).get (tagKey t' k) = d.get (tagKey t' k)
  | 0, _, _, _ => rfl
  | n + 1, d, i, x => by
    rw [powTableD, get_powTableD_of_ne ht ht' h k n, get_set_ne_tag d ht ht' h]

end

end LeanVM.Ram
