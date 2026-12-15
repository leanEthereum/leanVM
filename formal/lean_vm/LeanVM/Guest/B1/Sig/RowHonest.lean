/-
  LeanVM.Guest.B1.Sig.RowHonest

  Commands at honest words, either scheme's: a load from memory, a range check, a `KECCAK` command
  from its words.
-/

module

public import LeanVM.Guest.Ref.Lang
public import LeanVM.Guest.B1.Sig.ThRow
public import Statement.LeanVmGuestProver
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.ProverGuest
public import LeanVM.Protocol.Verifier
import LeanVM.Protocol.Verifier.Load
import Mathlib.Data.List.GetD

/-!
# Commands, honestly

A load holds of the word memory holds there (`memWord`, `loadHolds_memWord`); a range check of
`g^a` under `g^n` holds with its witnesses read from memory (`range_honest`); a `KECCAK` command
holds when its words do (`keccak_sat`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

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

/-- **A range check of `g^a` under `g^n`**, `a ≤ n`, its witnesses read from a memory defined at
`g^a` and `g^(n - a)`. -/
theorem range_honest {x y t1 t2 k : Tm X} {a n : ℕ} (ha : a ≤ n)
    (h1 : (rd (addressOfIndex a)).isSome = true) (h2 : (rd (addressOfIndex (n - a))).isSome = true)
    (hx : x.eval ρ = ofK (addressOfIndex a)) (hy : y.eval ρ = ofK (addressOfIndex (n - a)))
    (ht1 : t1.eval ρ = memWord rd a) (ht2 : t2.eval ρ = memWord rd (n - a))
    (hk : k.eval ρ = ofK (addressOfIndex n)) : Cmd.Sat rd ρ (.range x y t1 t2 k) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hx, ht1]; exact loadHolds_memWord h1
  · rw [hk, hx, hy, ← LeanVM.Guest.Value.gen_pow_eq_ofK, ← LeanVM.Guest.Value.gen_pow_eq_ofK,
    ← LeanVM.Guest.Value.gen_pow_eq_ofK, ← pow_add, Nat.add_sub_cancel' ha]
  · rw [hy, ht2]; exact loadHolds_memWord h2

/-- **A load of table entry `v`**: a table at `p` holding `d` at offset `v`, read at `p · g^v`. -/
theorem loadHolds_mul_gen {p d : E} {v : ℕ} (h : LoadHolds rd p v d) :
    LoadHolds rd (p * ofK (addressOfIndex v)) 0 d := by
  obtain ⟨hp, hr⟩ := h
  obtain ⟨a, rfl⟩ := (isInK_iff _).mp hp
  refine ⟨(isInK_iff _).mpr ⟨a * addressOfIndex v, (ofK_mul _ _).symm⟩, ?_⟩
  rw [← ofK_mul]
  simpa using hr

/-- **A `KECCAK` command holds** when its seventeen words do, with its output run's length. -/
theorem keccak_sat {ins outs : List (Tm X)} {f : KeccakFlags} (hi : ins.length = 17)
    (ho : outs.length = keccakOutCount f) (h : KeccakHolds f (ins.map (Tm.eval ρ)) (outs.map (Tm.eval ρ))) :
    Cmd.Sat rd ρ (.keccak ins outs f) :=
  ⟨by simpa using hi, by simpa using ho, h⟩

end
end LeanVM.Guest.B1.Sig
