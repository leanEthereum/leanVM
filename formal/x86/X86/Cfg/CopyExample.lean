module

public import X86.Cfg.CopySwap
public import X86.Pilot.DropVec2
public import X86.Code.Placed

/-!
# The copy transfer, checked on a proved copy

`Ptr_drop_glue_22`'s contract from the contract of `Ptr_drop_glue_11` placed anywhere (`DropVec2.spec` at its own
code), by renaming the labels: one `decide +kernel` that the copy renamed is the original, no walk re-run.
-/

namespace X86.Cfg.CopyExample

open X86 X86.Alloc X86.Pilot

@[expose] public section

/-- `Ptr_drop_glue_22`'s labels onto `Ptr_drop_glue_11`'s. -/
abbrev π : LabelPerm := .swaps [
  (X86.Code.F.Ptr_drop_glue_22.sym, X86.Code.F.Ptr_drop_glue_11.sym),
  (".LPtr_drop_glue_22_2", ".LPtr_drop_glue_11_2"), (".LPtr_drop_glue_22_3", ".LPtr_drop_glue_11_3")]

theorem dropVec2_22 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hfree : Spec (Labels.label "free") FreePre FreePost) :
    Spec (Host.addrOf X86.Code.F.Ptr_drop_glue_22.offset) DropVec2.Pre DropVec2.Post := by
  have hp := Placed.relabel π (F := X86.Code.F.Ptr_drop_glue_11.code) (X86.Code.F.Ptr_drop_glue_22.placed h)
    (by decide +kernel)
  have hf := Spec.to_label π (by decide +kernel) hfree
  exact Spec.of_relabel π (letI := Host.relabel π; DropVec2.spec hp rfl rfl hf)

end

end X86.Cfg.CopyExample
