/-
  LeanVM.Guest.B1.Da.DvAtKeccak

  `da_verify`'s honest node is exact.
-/

module

public import LeanVM.Guest.B1.Da.DvAt
public import LeanVM.Guest.B1.Da.DaKeccak

/-!
# `da_verify`'s honest pair hash

`dvNHzC_keccakExact`: a valid tree of `da_verify`'s honest shape (`dvNHzC`, whose valuation's pair hash writes the
digest of its message words, `dvQz`) is exact at its node, on every table (`da_verify_keccakExact`).
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.EndExec

@[expose] public section

/-- **A valid `da_verify` node of honest shape is exact** on every table. -/
theorem dvNHzC_keccakExact {r L : ℕ} {z : E} {Tb : Memory.Tree → Prop} {t : Memory.Tree} {rdm rd : Reader}
    {args rets : List E} (ht : dvNHzC r L z Tb t) (hv : t.Valid coreProgram rdm args rets) :
    KeccakExactAt coreProgram rd t.name t.val := by
  obtain ⟨σ, ks, rfl, hQ, -⟩ := ht
  obtain ⟨fn, hf, -, es, vs, hw, -, hes, -⟩ := id hv
  rw [find_da_verify] at hf
  cases hf
  exact da_verify_keccakExact hw hes hQ.2

end
end LeanVM.Guest.B1.Da
