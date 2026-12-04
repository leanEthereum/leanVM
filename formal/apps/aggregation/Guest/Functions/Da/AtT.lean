/-
  Guest.Functions.Da.AtT

  Helpers for `da_verify`'s honest shapes (`Budget.NodeHonest`): callees without predicates,
  the trivial predicates, data and layout monotonicity of the placed relations with trees.

  `da_verify` checks Benedikt Wagner's LeanDA witnesses (`Da.MatrixWitness.Opens`), as ported here.
-/

module

public import Guest.Functions.Main.NodeHonestAt
public import Guest.Functions.Da.AtBase

/-!
# Helpers for honest shapes

`relAtInT_dmono`: as `relAtIn_dmono`.
-/

namespace LeanVM.Guest.Functions.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Budget (NodeHonest)
open LeanVM.Guest.Functions (CompleteAtDT)
open LeanVM.Guest.Functions.Main (Layout MemL RegionL memL_append)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

theorem relAtInT_dmono {rd : Reader} {R D D' : ℕ → Prop} {fp n : ℕ} {f : FnId}
    {args rets : List E} {T : Tree → Prop}
    (h : RelAtInT coreProgram fs cert rd R D fp n f args rets T) (hD : ∀ i, D' i → D i) :
    RelAtInT coreProgram fs cert rd R D' fp n f args rets T :=
  let ⟨t, ⟨hn, hv, hb, hp, ht, hl, hd⟩, hT⟩ := h
  ⟨t, ⟨hn, hv, hb, hp, ht, hl, fun i hi => hd i (hD i hi)⟩, hT⟩

end
end LeanVM.Guest.Functions.Da
