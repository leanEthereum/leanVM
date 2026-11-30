module

public import X86.Pilot.Program
public import X86.Pilot.FromElemLvProgram
public import X86.Pilot.NC35All

/-!
# `Terms::project`'s pool task in the program
-/

namespace X86.Pilot

@[expose] public section

/-- The pool task of `Terms::project` (`New_call_35`): its contract with the registry at its address in the program,
the callees' contracts discharged (`end_run`, `from_elem`, `dot`, `memcpy`, `memset`, `Acc8::reduce`, `whir_lanes::row`
and `xmul::x_at` over `F64` and `F128`, `free`, `posix_memalign`), given a pattern's and a ring's turn. -/
theorem newCall35 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hpt : NC35TurnDefs.PatTurnOk X86.Code.F.New_call_35.offset)
    (hrt : NC35TurnDefs.RingTurnOk X86.Code.F.New_call_35.offset) :
    Spec (Host.addrOf X86.Code.F.New_call_35.offset) (fun m => NC35Model.Pre m ∧ NC35Body.BP m)
      (DispatchAllocProject.PostR NC35Body.V35) :=
  NC35All.spec (X86.Code.F.New_call_35.placed h)
    (Spec.at_entry (X86.Code.F.End_run.placed h) X86.Code.F.End_run.entry_at (endRun h))
    (fromElemF128Lv h hlibc)
    (Spec.at_entry (X86.Code.F.Field_dot.placed h) X86.Code.F.Field_dot.entry_at (fieldDot h))
    (memcpy h) (memset h)
    (Spec.at_entry (X86.Code.F.Reduce.placed h) X86.Code.F.Reduce.entry_at (accReduce h))
    (Spec.at_entry (X86.Code.F.Whir_lanes_row_2.placed h) X86.Code.F.Whir_lanes_row_2.entry_at (whirRow8 h))
    (Spec.at_entry (X86.Code.F.Whir_lanes_row.placed h) X86.Code.F.Whir_lanes_row.entry_at (whirRow h))
    (Spec.at_entry (X86.Code.F.Xmul_x_at_2.placed h) X86.Code.F.Xmul_x_at_2.entry_at (xmulXAt h))
    (Spec.at_entry (X86.Code.F.Xmul_x_at.placed h) X86.Code.F.Xmul_x_at.entry_at (xmulXAtF128 h))
    hlibc.free hlibc.posixMemalignOk hpt hrt

end

end X86.Pilot
