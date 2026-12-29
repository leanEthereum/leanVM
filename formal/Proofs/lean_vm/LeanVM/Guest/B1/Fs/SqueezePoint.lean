/-
  LeanVM.Guest.B1.Fs.SqueezePoint

  B1 for `squeeze_point_from`: a run of challenges after a given first, nothing waiting.
-/

module

public import LeanVM.Guest.B1.Fs.SqueezePointLo
public import LeanVM.Guest.B1.Fs.SqueezePointHi
meta import LeanVM.Guest.PerIndex

/-!
# `squeeze_point_from`

Each deployed `squeeze_point_from__L{n}`'s core IR is its meaning (`SqueezePointBase`): the theorems
`spf_holds_n`, in two modules built side by side (`SqueezePointLo`, `SqueezePointHi`), joined here.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value

@[expose] public section

/-- Every deployed `squeeze_point_from__L{n}`'s core IR is its meaning. -/
per_index_all spf_holds_all spf_holds (k : 6, 6 + spfDeployed.length) : ∀ (rd : Reader) (args rets : List E),
    coreProgram.Rel rd (spfName k) args rets ↔ MeaningSqueezePointFrom k rd args rets

/-- `squeeze_point_from__L{n}`'s core IR is its meaning, for every deployed `n`. -/
def squeeze_point_from_Spec : Prop := squeeze_point_from_SpecP coreProgram

/-- **`squeeze_point_from`'s core IR is its meaning**, at every deployed `n`. -/
theorem squeeze_point_from_holds : squeeze_point_from_Spec := by
  intro n hn
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
  rw [List.mem_range] at hi
  exact spf_holds_all (i + 6) (by omega) (by simp only [spfDeployed, List.length_map, List.length_range]; omega)

end
end LeanVM.Guest.B1
