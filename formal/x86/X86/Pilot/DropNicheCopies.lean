module

public import X86.Pilot.DropNiche
public import X86.Code.F.Ptr_drop_glue_480a90c8
public meta import X86.Code.F.Ptr_drop_glue_480a90c8
public meta import X86.Sym

/-!
# The drop glue of `Option<SplitEq>`, checked

`DropNiche`'s shape and boundaries for `ptr::drop_glue::<Option<SplitEq>>`: `lo` and `hi`, `lo`'s capacity at `-1`
the `None` niche, `hi` freed by a tail jump.
-/

namespace X86.Pilot.DropNiche

open X86.Sym

@[expose] public section

/-- `Option<SplitEq>`: 56 bytes, `lo` and `hi`; `lo`'s capacity at `-1` is `None`. -/
def splitEq : Shape := ⟨⟨56, 8, [(.rbx, 8)], [(0, 8), (24, 32)]⟩, -1⟩

def splitEqB : List DropFields.Bnd := [(2, 0, [(.rdi, .ptr 0 0)]), (10, 1, [(.rbx, .ptr 0 0)])]

theorem splitEq_ok :
    allOk splitEq X86.Code.F.Ptr_drop_glue_480a90c8.code X86.Code.F.Ptr_drop_glue_480a90c8.jumps splitEqB = true := by
  decide +kernel

end

end X86.Pilot.DropNiche
