/-
  LeanVM.Guest.B1.Merkle.CapLinks

  The deployed `verify_merkle_cap` specializations are their reference function, and so their
  meaning, in any program that finds them.
-/

module

public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Merkle.CapRef
public import LeanVM.Guest.Pack.P4.Core
public import LeanVM.Guest.Pack.P6.Core
public import LeanVM.Guest.Pack.P11.Core
public import LeanVM.Guest.Pack.P7.Core
public import LeanVM.Guest.Pack.P10.Core
public import LeanVM.Guest.Pack.P8.Core
public import LeanVM.Guest.Pack.P13.Core
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Merkle.CapRef

/-!
# `verify_merkle_cap__L2 .. L8`, linked

`capSpecs_linked` is one kernel evaluation of the link check (`LeanVM.Guest.Ref.Link`) per
deployed depth, against the map `capMap` (`CapMaps.lean`); with `capVerified` it gives
`verify_merkle_cap_SpecP` in every program that finds the functions.
-/

/-!
# `verify_merkle_cap__L2 .. L8`, their links' maps

`capMap d` is the map `cap_map%` computes at elaboration: the inference `infer`
(`LeanVM.Guest.Ref.Link`) run on `verify_merkle_cap__L{d}`'s core function read off its definition
(`LeanVM.Guest.Ref.Elab`) and on `capRef d`. Nothing here is trusted: `CapLinks.lean` checks it.
-/

namespace LeanVM.Guest.B1

open LeanVM.Core LeanVM.Guest.Ref

meta section

deriving instance Lean.ToExpr for CapName

/-- `cap_map% d`: `infer` of `verify_merkle_cap__L{d}`'s core function and `capRef d`, as a literal
map. -/
syntax (name := capMapStx) "cap_map%" num : term

open Lean Elab Term in
def elabCapMap : TermElab := fun stx _ => do
  let d := stx[1].isNatLit?.getD 0
  let f := Name.mkStr (.mkStr `LeanVM.Guest.Fn s!"verify_merkle_cap__L{d}") "core"
  return Ref.Elab.mapE (infer (← Ref.Elab.decFn f) (capRef d))

end

attribute [local term_elab capMapStx] elabCapMap

@[expose] public section

/-- The map of the specialization at each deployed depth, computed at elaboration. -/
noncomputable def capMap : ℕ → Map CapName
  | 2 => cap_map% 2
  | 3 => cap_map% 3
  | 4 => cap_map% 4
  | 5 => cap_map% 5
  | 6 => cap_map% 6
  | 7 => cap_map% 7
  | 8 => cap_map% 8
  | _ => ⟨[]⟩

end
end LeanVM.Guest.B1

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.Ref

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
