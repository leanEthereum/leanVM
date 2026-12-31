/-
  LeanVM.Guest.Exec

  The powers' search tree (`ExecCore.lean`) is sound, and what a read says of its address.
-/

module

public import LeanVM.Guest.ExecCore
import LeanVM.Guest.Bytecode
public import LeanVM.Core.Logic
public import Security.GuestSoundness
public import LeanVM.Guest.Data.Functions
import LeanVM.Semantics.Lemmas
import LeanVM.Parameters.Generator
import LeanVM.Parameters.Field
public import LeanVM.Parameters.Field

namespace LeanVM.Guest.Exec

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Guest

@[expose] public section

/-!
# Powers and addresses

`PowTree.find_ok`: a checked search tree gives a word's exponent. `read_addr`, `deref0_addr`: a word read, or
dereferenced, is at an address, a power of `g` below the memory's size.
-/

section Values

theorem PowTree.find_ok {t : PowTree} (ht : t.Ok) {k e : ℕ} (h : t.find k = some e) :
    K.ofBits k = addressOfIndex e := by
  induction t with
  | leaf => exact absurd h (by simp [PowTree.find])
  | node k' e' l r ihl ihr =>
    have hf : (PowTree.node k' e' l r).find k =
        (bif k == k' then some e' else bif Nat.blt k k' then l.find k else r.find k) :=
      PowTree.find_node ..
    rw [hf] at h
    simp only [Bool.cond_eq_ite, beq_iff_eq] at h
    split_ifs at h with h1 h2
    · subst h1
      obtain rfl := Option.some.inj h
      exact ht.1
    · exact ihl ht.2.1 h
    · exact ihr ht.2.2 h

theorem gpow_zero' : addressOfIndex 0 = 1 := pow_zero g

theorem inK_eq {p : E} (h : IsInK p) : p = ofK (p.limb 0) := by
  rw [ofK_eq_ofLimbs, ofLimbs_of_isInK h]

end Values

/-! ## One instruction: soundness and completeness -/

section Step

variable {κ : ℕ} {L : MemoryImage κ} {fp : K}

theorem read_addr (hκ : κ ≤ 32) {a : K} {v : E} (h : L.read a = some v) :
    ∃ i < 2 ^ κ, a = addressOfIndex i := by
  obtain ⟨i, hi, -⟩ := (MemoryImage.read_eq_some_iff (by omega) L).mp h
  exact ⟨i, i.isLt, hi⟩

/-- A word of `K` dereferenced at offset `0` is an address. -/
theorem deref0_addr (hκ : κ ≤ 32) {p v : E} (hpK : IsInK p)
    (h : L.read (p.limb 0 * addressOfIndex 0) = some v) : ∃ i < 2 ^ κ, p = ofK (addressOfIndex
        i) := by
  rw [gpow_zero', mul_one] at h
  obtain ⟨i, hi, he⟩ := read_addr hκ h
  exact ⟨i, hi, by rw [inK_eq hpK, he]⟩

theorem ofK_gpow_mul (a b : ℕ) : ofK (addressOfIndex a) * ofK (addressOfIndex b) = ofK
    (addressOfIndex (a + b)) := by
  rw [← ofK_mul, addressOfIndex, addressOfIndex, addressOfIndex, pow_add]

end Step

end
end LeanVM.Guest.Exec
