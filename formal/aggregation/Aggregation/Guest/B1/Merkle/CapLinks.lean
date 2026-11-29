/-
  Aggregation.Guest.B1.Merkle.CapLinks

  The deployed `verify_merkle_cap` specializations are their reference function, and so their
  meaning, in any program that finds them.
-/

module

public import Aggregation.Guest.B1.Merkle.CapMaps
public import Aggregation.Guest.Data.NameStrings

/-!
# `verify_merkle_cap__L2 .. L8`, linked

`capSpecs_linked` is one kernel evaluation of the link check (`Aggregation.Guest.Ref.Link`) per
deployed depth, against the map `capMap` (`CapMaps.lean`); with `capVerified` it gives
`verify_merkle_cap_SpecP` in every program that finds the functions.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-- The deployed specializations: name, core function, cap depth. -/
noncomputable def capSpecs : List (FnId × Fn × ℕ) :=
  [(fn_idx% «verify_merkle_cap__L2», Fn.«verify_merkle_cap__L2».core, 2),
    (fn_idx% «verify_merkle_cap__L3», Fn.«verify_merkle_cap__L3».core, 3),
    (fn_idx% «verify_merkle_cap__L4», Fn.«verify_merkle_cap__L4».core, 4),
    (fn_idx% «verify_merkle_cap__L5», Fn.«verify_merkle_cap__L5».core, 5),
    (fn_idx% «verify_merkle_cap__L6», Fn.«verify_merkle_cap__L6».core, 6),
    (fn_idx% «verify_merkle_cap__L7», Fn.«verify_merkle_cap__L7».core, 7),
    (fn_idx% «verify_merkle_cap__L8», Fn.«verify_merkle_cap__L8».core, 8)]

/-- Every deployed specialization is linked to the reference function at its depth. -/
theorem capSpecs_linked : (capSpecs.all fun s ↦ (capMap s.2.2).check s.2.1 (capRef s.2.2)) := by
  decide +kernel

/-- **`verify_merkle_cap`'s functions are their meaning**, at the deployed cap depths, in every
program that finds them. -/
theorem verify_merkle_cap_of_linked (P : Program)
    (hfind : ∀ s ∈ capSpecs, P.find? s.1 = some s.2.1) : verify_merkle_cap_SpecP P := by
  intro p hp rd args rets
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (show p ∈ capSpecs.map fun s ↦ (s.1, s.2.2) from hp)
  exact capVerified.rel_iff_of_check (hfind s hs) (List.all_eq_true.mp capSpecs_linked s hs)
    args rets

end
end LeanVM.Guest.B1
