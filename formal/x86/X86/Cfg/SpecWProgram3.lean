module

public import X86.Cfg.SpecWProgram2
public import X86.Cfg.SpecWCells3
public import X86.Cfg.SpecWLeaf
public import X86.Cfg.SpecWMemcpy
public import X86.Cfg.SpecWMemset
public import X86.Cfg.SpecWPermuteAvx2
public import X86.Code.Placed

/-!
# More pool tasks and their callees in the program, every step's writes confined, no hypothesis

`layout::build`'s memory columns' task with the concurrency layer's contract; the callees other tasks need
(`mul_unreduced`, `reduce`, `memcpy`, `memset`, `permute::<Avx2>`) at their addresses or labels.
-/

namespace X86.Pilot.ProgramW

open X86.Pilot

@[expose] public section

/-- **`layout::build`'s memory columns' pool task** (`New_call_16`), confined to the three buffers and its frame,
`block`'s confined contract discharged. -/
theorem cellsTaskW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_f0940e8a.offset) CellsTask.Pre CellsTask.Wt CellsTask.Post :=
  CellsTask.specW (X86.Code.F.New_call_f0940e8a.placed h)
    (SpecW.at_entry (X86.Code.F.Stable_parallel_block_433b8b13.placed h) X86.Code.F.Stable_parallel_block_433b8b13.entry_at (blockW h))

theorem cellsTaskG [XHostV] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_f0940e8a.offset) CellsTask.Pre CellsTask.Wt
      CellsTask.Post :=
  (cellsTaskW h).specG

/-- `F128x8::mul_unreduced`, confined to the accumulator. -/
theorem mulUnreducedW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Mul_unreduced_f67eb49f.offset) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post :=
  MulUnreduced.specW (X86.Code.F.Mul_unreduced_f67eb49f.placed h)

/-- `Acc8::reduce`, confined to the result. -/
theorem accReduceW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Reduce_52eedc55.offset) AccReduce.Pre AccReduce.Wt AccReduce.Post :=
  AccReduce.specW (X86.Code.F.Reduce_52eedc55.placed h)

/-- `memcpy`, confined to the destination and its red zone, at its label. -/
theorem memcpyW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post :=
  SpecW.at_entry (X86.Code.F.Memcpy.placed h) X86.Code.F.Memcpy.entry_at (Memcpy.specW (X86.Code.F.Memcpy.placed h))

/-- `memset`, confined to the destination and its red zone, at its label. -/
theorem memsetW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post :=
  SpecW.at_entry (X86.Code.F.Memset.placed h) X86.Code.F.Memset.entry_at (Memset.specW (X86.Code.F.Memset.placed h))

/-- `lanes::permute::<Avx2>`, confined to the four states and its frame. -/
theorem permuteAvx2W [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Lanes_permute_a37c7c33.offset) PermuteAvx2.Pre PermuteAvx2.Wt PermuteAvx2.Post :=
  PermuteAvx2.specW (X86.Code.F.Lanes_permute_a37c7c33.placed h)

end

end X86.Pilot.ProgramW
