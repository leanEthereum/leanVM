module

public import X86.Cfg.SpecWNC32
public import X86.Cfg.SpecWNC38
public import X86.Cfg.SpecWFilled
public import X86.Cfg.SpecWFilled2
public import X86.Cfg.SpecWFillCounts
public import X86.Cfg.SpecWBlock
public import X86.Code.Placed

/-!
# Pool tasks in the program, every step's writes confined, no hypothesis

Each task's confined contract at its address in the program, and the concurrency layer's contract (`Conc.SpecG`,
no external function) it gives.
-/

namespace X86.Pilot.ProgramW

open X86.Pilot

@[expose] public section

/-- **`Folded::transpose`'s pool task** (`New_call_32`), confined to the range's chunks and its stack below the
return address. -/
theorem newCall32W [XHost] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_32.offset) NC32.Pre NC32.Wt NC32.Post :=
  NC32.specW (X86.Code.F.New_call_32.placed h)

theorem newCall32G [XHost] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_32.offset) NC32.Pre NC32.Wt NC32.Post :=
  (newCall32W h).specG

/-- **`eq_table`'s pool task** (`New_call_38`), confined to the range's output elements and its pushes. -/
theorem newCall38W [XHost] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_38.offset) NC38.Pre NC38.Wt NC38.Post :=
  NC38.specW (X86.Code.F.New_call_38.placed h)

theorem newCall38G [XHost] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_38.offset) NC38.Pre NC38.Wt NC38.Post :=
  (newCall38W h).specG

/-- **`filled`'s pool task (8-byte slots)** (`New_call_21`), confined to its frame. -/
theorem filledTaskW [XHost] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_21.offset) Filled.Pre Filled.Wt Filled.Post :=
  Filled.specW (X86.Code.F.New_call_21.placed h)

theorem filledTaskG [XHost] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_21.offset) Filled.Pre Filled.Wt Filled.Post :=
  (filledTaskW h).specG

/-- **`filled`'s pool task (16-byte slots)** (`New_call_22`), confined to its frame. -/
theorem filled16TaskW [XHost] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_22.offset) Filled16.Pre Filled16.Wt Filled16.Post :=
  Filled16.specW (X86.Code.F.New_call_22.placed h)

theorem filled16TaskG [XHost] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_22.offset) Filled16.Pre Filled16.Wt Filled16.Post :=
  (filled16TaskW h).specG

/-- **`filled`'s pool task (16-byte slots, the other instance)** (`New_call_2`), confined to its frame. -/
theorem filled16bTaskW [XHost] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_2.offset) Filled16b.Pre Filled16b.Wt Filled16b.Post :=
  Filled16b.specW (X86.Code.F.New_call_2.placed h)

theorem filled16bTaskG [XHost] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_2.offset) Filled16b.Pre Filled16b.Wt Filled16b.Post :=
  (filled16bTaskW h).specG

/-- **`filled`'s pool task (32-byte slots)** (`New_call_34`), confined to its frame. -/
theorem filled32TaskW [XHost] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_34.offset) Filled32.Pre Filled32.Wt Filled32.Post :=
  Filled32.specW (X86.Code.F.New_call_34.placed h)

theorem filled32TaskG [XHost] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_34.offset) Filled32.Pre Filled32.Wt Filled32.Post :=
  (filled32TaskW h).specG

/-- **`fill_counts`' pool task** (`New_call_11`), confined to its frame. -/
theorem fillCountsW [XHost] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_11.offset) FillCounts.Pre FillCounts.Wt FillCounts.Post :=
  FillCounts.specW (X86.Code.F.New_call_11.placed h)

theorem fillCountsG [XHost] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_11.offset) FillCounts.Pre FillCounts.Wt
      FillCounts.Post :=
  (fillCountsW h).specG

/-- `stable_parallel::block`, writing nothing: for the confined contracts of the tasks that call it. -/
theorem blockW [XHost] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Stable_parallel_block.offset) Block.Pre Block.Wt Block.Post :=
  Block.specW (X86.Code.F.Stable_parallel_block.placed h)

end

end X86.Pilot.ProgramW
