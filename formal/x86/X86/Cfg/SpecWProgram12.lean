module

public import X86.Cfg.SpecWProgram10
public import X86.Cfg.SpecWProgram4
public import X86.Cfg.SpecWNC35All
public import X86.Cfg.SpecWNC35TurnPatT9
public import X86.Cfg.SpecWNC35TurnRingT
public import X86.Cfg.SpecWProgram6
public import X86.Cfg.SpecWAlong
public import X86.Cfg.SpecWNC7Round1
public import X86.Cfg.SpecWNC7Round6
public import X86.Cfg.SpecWNC7RoundB4
public import X86.Code.F.Kernels_along

/-!
# Allocating pool tasks, every step's writes confined: `Terms::project`, the Keccak permutation

`Terms::project`'s pool task (`New_call_35`) with the same precondition and postcondition as `newCall35'`, every step's
writes, the allocator's included, confined to the post's `XT`: the range's outputs, the registry, the stack (the frame
and the callees' window below the return address) and the bytes not data memory at the entry (the task's blocks).
`kernels::along` writes no memory. The Keccak permutation's pool task (`New_call_7`) with the same precondition and
postcondition as `newCall7`, every step's writes confined to the post's `XT`: the frame and the callees' windows below
it, the range's slots, the registry and the bytes not data memory at the entry (the state, `u` and output blocks).
-/

namespace X86.Pilot.ProgramW

open X86.Pilot

@[expose] public section

/-- **`Terms::project`'s pool task** (`New_call_35`), every step's writes, the allocator's included, confined to the
range's outputs, the registry, the stack and the bytes not data memory at the entry; each output slot of the range the
vector its body leaves; every callee (`end_run`, `from_elem`, `dot`, `memcpy`, `memset`, `Acc8::reduce`,
`whir_lanes::row` and `xmul::x_at` over `F64` and `F128`, `mul_base_unreduced`, `free`, `posix_memalign`) taken by
its confined contract. -/
theorem newCall35WX [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    SpecWX Alloc.Reg (Host.addrOf X86.Code.F.New_call_35.offset) (fun m => NC35Model.Pre m ∧ NC35Body.BP m)
      NC35Model.Wt (DispatchAllocProject.PostR NC35Body.V35) :=
  have hp := X86.Code.F.New_call_35.placed h
  have hmc := (memcpyW h).toX (R := Alloc.Reg)
  have hms := (memsetW h).toX (R := Alloc.Reg)
  NC35All.specW hp
    ((SpecW.at_entry (X86.Code.F.End_run.placed h) X86.Code.F.End_run.entry_at (endRunW h)).toX (R := Alloc.Reg))
    (SpecWX.at_entry (X86.Code.F.From_elem_2.placed h) X86.Code.F.From_elem_2.entry_at (fromElemF128LvWX h hlibc))
    ((SpecW.at_entry (X86.Code.F.Field_dot.placed h) X86.Code.F.Field_dot.entry_at (fieldDotW h)).toX
      (R := Alloc.Reg))
    hmc hms
    ((SpecW.at_entry (X86.Code.F.Reduce.placed h) X86.Code.F.Reduce.entry_at (accReduceW h)).toX (R := Alloc.Reg))
    ((SpecW.at_entry (X86.Code.F.Whir_lanes_row_2.placed h) X86.Code.F.Whir_lanes_row_2.entry_at
      (whirRow8W h)).toX (R := Alloc.Reg))
    ((SpecW.at_entry (X86.Code.F.Whir_lanes_row.placed h) X86.Code.F.Whir_lanes_row.entry_at (whirRowW h)).toX
      (R := Alloc.Reg))
    ((SpecW.at_entry (X86.Code.F.Xmul_x_at_2.placed h) X86.Code.F.Xmul_x_at_2.entry_at (xmulXAtW h)).toX
      (R := Alloc.Reg))
    ((SpecW.at_entry (X86.Code.F.Xmul_x_at.placed h) X86.Code.F.Xmul_x_at.entry_at (xmulXAtF128W h)).toX
      (R := Alloc.Reg))
    hlibc.freeWX hlibc.posixMemalignWX
    (NC35TurnPatT9.patTurnOkW hp
      ((SpecW.at_entry (X86.Code.F.Mul_base_unreduced.placed h) X86.Code.F.Mul_base_unreduced.entry_at
        (mulBaseUnreducedSW h)).toX (R := Alloc.Reg)))
    (NC35TurnRingT.ringTurnOkW hp hms hmc)

/-- `Terms::project`'s pool task's frame: at the return, memory as at the entry outside its window, the registry and
the bytes not data memory at the entry. -/
theorem newCall35Frame [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    SpecWX Alloc.Reg (Host.addrOf X86.Code.F.New_call_35.offset) (fun m => NC35Model.Pre m ∧ NC35Body.BP m)
      NC35Model.Wt fun m m' => DispatchAllocProject.PostR NC35Body.V35 m m' ∧
        SameOutside m.dmem m'.dmem (fun p => NC35Model.Wt m p ∨ Alloc.Reg p ∨ m.dmem.get? p = none) :=
  (newCall35WX h hlibc).frame

/-- `keccak_gkr::kernels::along`, writing no memory. -/
theorem alongW [XHost] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Kernels_along.offset) Along.Pre Along.Wt Along.Post :=
  Along.specW (X86.Code.F.Kernels_along.placed h)

/-- **The Keccak permutation's pool task** (`New_call_7`, `stable_keccak_gkr::witness::run_block`'s task), every step's
writes, the allocator's included, confined to the frame and the callees' windows below it, the range's slots, the
registry and the bytes not data memory at the entry; `calloc`, `free`, `memset`, `memcpy`, `kernels::along` and
`witness::transpose64` taken by their confined contracts. -/
theorem newCall7WX [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    SpecWX Alloc.Reg (Host.addrOf X86.Code.F.New_call_7.offset) NC7Round1.PreR NC7Inv1.Wt NC7Inv1.Post :=
  have hp := X86.Code.F.New_call_7.placed h
  have htr := (SpecW.at_entry (X86.Code.F.Witness_transpose64.placed h) X86.Code.F.Witness_transpose64.entry_at
    (transpose64W h)).toX (R := Alloc.Reg)
  NC7Round1.specRW hp hlibc.callocWX hlibc.freeWX htr
    (fun _ hm => NC7Round6.roundAW hp ((memsetW h).toX (R := Alloc.Reg)) hm)
    (NC7RoundB4.roundBW hp ((memcpyW h).toX (R := Alloc.Reg))
      ((SpecW.at_entry (X86.Code.F.Kernels_along.placed h) X86.Code.F.Kernels_along.entry_at (alongW h)).toX
        (R := Alloc.Reg)) htr)

/-- The Keccak permutation's pool task's frame: at the return, memory as at the entry outside its window, the
registry and the bytes not data memory at the entry. -/
theorem newCall7Frame [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    SpecWX Alloc.Reg (Host.addrOf X86.Code.F.New_call_7.offset) NC7Round1.PreR NC7Inv1.Wt
      fun m m' => NC7Inv1.Post m m' ∧
        SameOutside m.dmem m'.dmem (fun p => NC7Inv1.Wt m p ∨ Alloc.Reg p ∨ m.dmem.get? p = none) :=
  (newCall7WX h hlibc).frame

end

end X86.Pilot.ProgramW
