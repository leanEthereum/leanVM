module

public import X86.Cfg.CopySwap
public import X86.Pilot.DropVec2
public import X86.Code.Placed

/-!
# The copy transfer, checked on a proved copy

`Ptr_drop_glue_20`'s contract from the contract of `Ptr_drop_glue_10` placed anywhere (`DropVec2.spec` at its own
code), by renaming the labels: one `decide +kernel` that the copy renamed is the original, no walk re-run.
-/

namespace X86.Cfg.CopyExample

open X86 X86.Alloc X86.Pilot

@[expose] public section

/-- `Ptr_drop_glue_20`'s labels onto `Ptr_drop_glue_10`'s. -/
abbrev π : LabelPerm := .swaps [
  (X86.Code.F.Ptr_drop_glue_20.sym, X86.Code.F.Ptr_drop_glue_10.sym),
  (".LPtr_drop_glue_20_2", ".LPtr_drop_glue_10_2"), (".LPtr_drop_glue_20_3", ".LPtr_drop_glue_10_3")]

theorem dropVec2_22 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Ptr_drop_glue_20.offset) DropVec2.Pre DropVec2.Post := by
  have hp := Placed.relabel π (F := X86.Code.F.Ptr_drop_glue_10.code) (X86.Code.F.Ptr_drop_glue_20.placed h)
    (by decide +kernel)
  have hf := Spec.to_label π (by decide +kernel) hlibc.free
  exact Spec.of_relabel π (letI := XHost.relabel π; DropVec2.spec hp rfl rfl hf)

end

end X86.Cfg.CopyExample
