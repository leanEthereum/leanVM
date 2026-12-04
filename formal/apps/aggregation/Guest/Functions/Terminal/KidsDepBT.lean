/-
  Guest.Functions.Terminal.KidsDepBT

  `KidsDepB`'s lift with the node's shape exposed: a flat function with dependent callees, each
  within its bound, is complete within its bound by a node whose `j`-th entered callee is a call of
  its `j`-th name within its `j`-th bound (`Budget.FlatShape`).
-/

module

public import Guest.Functions.Terminal.KidsDepB
public import Guest.CompletenessBounds.FlatShape
public import Guest.CompletenessBounds.Bounded
public import Guest.Functions.Tables.FlatAtT

/-!
# Dependent callees within their bounds, by index

`kidsAt_length`: the callees on the results have one entry per callee.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

theorem kidsAt_length : ∀ (ks : List KidD) (prev outs : List (List E × Layout)),
    outs.length = ks.length → (kidsAt ks prev outs).length = ks.length
  | [], _, _, _ => by simp [kidsAt]
  | _ :: _, _, [], h => by simp at h
  | _ :: ks, prev, _ :: outs, h => by
    simp only [kidsAt, List.length_cons, kidsAt_length ks _ outs (by simpa using h)]

end
end LeanVM.Guest.Functions
