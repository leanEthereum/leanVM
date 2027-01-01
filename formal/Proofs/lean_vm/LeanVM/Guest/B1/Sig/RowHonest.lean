/-
  LeanVM.Guest.B1.Sig.RowHonest

  Commands at honest words, either scheme's: a load from memory, a range check, a dispatch.
-/

module

public import LeanVM.Guest.Ref.Lang
public import LeanVM.Guest.B1.Sig.ThRow
public import Spec.Guest.Prover
import LeanVM.Core.Value.Bits
public import LeanVM.Protocol.Verifier
import Mathlib.Data.List.GetD

/-!
# Commands, honestly

A load holds of the word memory holds there (`memWord`, `loadHolds_memWord`); a range check of `g^a`
below `n` holds with its witnesses read from memory (`range_honest`, `rcWord`); a dispatch holds when the arm its word
names does (`match_honest`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref

@[expose] public section

variable {X : Type} {rd : Reader} {ρ : X → E}

/-- The word memory holds at `g^i`, `0` where it holds none. -/
def memWord (rd : Reader) (i : ℕ) : E := (rd (addressOfIndex i)).getD 0

theorem loadHolds_memWord {i : ℕ} (h : (rd (addressOfIndex i)).isSome = true) :
    LoadHolds rd (ofK (addressOfIndex i)) 0 (memWord rd i) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  refine ⟨(isInK_iff _).mpr ⟨_, rfl⟩, ?_⟩
  simp only [limb_ofK, memWord, hw, Option.getD_some]
  simpa [addressOfIndex] using hw

/-- The words of a range check of `g^a` under `g^n`: the complement, then the two words read. -/
def rcWord (rd : Reader) (n a : ℕ) : ℕ → E
  | 0 => Prover.count (n - a)
  | 1 => memWord rd a
  | _ => memWord rd (n - a)

theorem count_eq (a : ℕ) : Prover.count a = ofK (addressOfIndex a) := LeanVM.Core.Value.gen_pow_eq_ofK a

/-- **A range check of `g^a` below `n`**, `a < n ≤ 256`, on a memory holding its first `256` words, its witnesses
`rcWord`. -/
theorem range_honest (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome) {a n : ℕ} (ha : a < n) (hn : n ≤ 256)
    {x y t1 t2 : X} (hx : ρ x = Prover.count a) (hy : ρ y = rcWord rd (n - 1) a 0) (h1 : ρ t1 = rcWord rd (n - 1) a 1)
    (h2 : ρ t2 = rcWord rd (n - 1) a 2) :
    Cmd.Sat rd ρ (.range (.v x) (.v y) (.v t1) (.v t2) (.const (rangeBound n))) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Tm.eval, hx, hy, h1, h2, rcWord, rangeBound, count_eq]
  · exact loadHolds_memWord (hm a (by omega))
  · rw [← ofK_mul, addressOfIndex, addressOfIndex, addressOfIndex, ← pow_add, Nat.add_sub_cancel' (by omega)]
  · exact loadHolds_memWord (hm _ (by omega))

/-- **A dispatch holds at the arm `a`** that its word `g^a` names. -/
theorem match_honest {c : Tm X} {arms : List (List (Cmd X))} {a : ℕ} (ha : a < arms.length)
    (hc : c.eval ρ = Prover.count a) (h : Cmd.SatList rd ρ arms[a]) : Cmd.Sat rd ρ (.match_ c arms) :=
  (Cmd.satArms_iff 0 _).mpr ⟨a, ha, by rw [hc, count_eq, Nat.zero_add], h⟩

/-- **A load of table entry `v`**: a table at `p` holding `d` at offset `v`, read at `p · g^v`. -/
theorem loadHolds_mul_gen {p d : E} {v : ℕ} (h : LoadHolds rd p v d) :
    LoadHolds rd (p * ofK (addressOfIndex v)) 0 d := by
  obtain ⟨hp, hr⟩ := h
  obtain ⟨a, rfl⟩ := (isInK_iff _).mp hp
  refine ⟨(isInK_iff _).mpr ⟨a * addressOfIndex v, (ofK_mul _ _).symm⟩, ?_⟩
  rw [← ofK_mul]
  simpa using hr

end
end LeanVM.Guest.B1.Sig
