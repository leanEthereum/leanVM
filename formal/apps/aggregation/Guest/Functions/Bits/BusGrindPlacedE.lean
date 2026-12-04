/-
  Guest.Functions.Bits.BusGrindPlacedE

  `bus_grind_check__L{d}`, placed and bounded, by a tree popping nothing, exact at every node.
-/

module

public import Guest.Functions.Bits.BusGrindPlaced
public import Guest.Functions.Tables.FlatAtT
public import Guest.CompletenessBounds.BoundedR
public import Guest.Exact.Kids

/-!
# `bus_grind_check`, placed and exact

`bus_grind_check_completeDTBR`: within its frame, by a tree popping nothing whose every node is
exact on the memory (`bus_grind_relAtInE`, a leaf: `grind_check` is inlined).
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **`bus_grind_check__L{d}`, placed, within its frame**: a tree popping nothing, every node exact
on the memory. -/
theorem bus_grind_check_completeDTBR {d : ℕ} (hd : d ∈ busGrindDeployed) {κ : ℕ} (hκ : 11 ≤ κ)
    {args rets : List E} {Lin : Layout} (hpre : ∀ rd, LowDef κ rd → MemL rd Lin → busGrindPre d rd args rets) :
    CompleteAtDTBR fs cert κ (busGrindName d) Lin args (Returns rets)
      (fun rd t => t.pops coreProgram rd = [] ∧ t.Every (ExactAt coreProgram rd)) (fs (busGrindName d)) :=
  fun fp => ⟨fs (busGrindName d), [], rets, [], le_rfl, ⟨rfl, rfl⟩, by simp [Within], disj_nil,
    fun _ hl hL => bus_grind_relAtInE hd hκ hpre fp hl (by simpa using hL)⟩

end
end LeanVM.Guest.Functions
