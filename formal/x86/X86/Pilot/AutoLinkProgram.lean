module

public import X86.Auto.LinkSpec2
public import X86.Auto.LinkV
public import X86.Pilot.ExecScalarsProgram

/-!
# `Mem::link` in the program (X86/Auto)

`Link_365d34c1` (`Mem::link(&mut self, a, b)`: `link1 a b`, then `link1 b a`), its contract `Auto.Link.Pre`/`Post` (the
`Mem` at `M` as `MemEff` from the entry with the window, the model's `MemW.link`): its callees `Mem::at`,
`get_or_insert` and `grow_one` by their program theorems in the model's terms (`ExecScalarsProgram`).
-/

namespace X86.Pilot

@[expose] public section

/-- **`Mem::link`** in the program. -/
theorem linkV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Link_365d34c1.offset) Auto.Link.Pre Auto.Link.Post :=
  Auto.Link.spec (X86.Code.F.Link_365d34c1.placed h) (ExecScalarsProgram.atSpecP h hlibc)
    (ExecScalarsProgram.goiSpecP h hlibc) (ExecScalarsProgram.growPSpecP h hlibc)

/-- **`Mem::link`** in the program, its contract as views (`Auto.Link.PreV`/`PostV`: the `Mem` as `MemV`). -/
theorem linkVV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Link_365d34c1.offset) Auto.Link.PreV Auto.Link.PostV :=
  Auto.Link.specV (linkV h hlibc)

end

end X86.Pilot
