module

public import X86.Cfg.SpecWProgram10
public import X86.Cfg.SpecWProgram4
public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWKit
public import X86.Pilot.NC35Walks
public import X86.Pilot.NC35BodyWalks
public import X86.Pilot.NC35TurnWalks
public import X86.Spec.Kit
public import X86.Code.F.New_call_77bcc9ac
public import X86.Sym
public import X86.Pilot.NC35FinDiv
public import X86.Pilot.NC35TurnPatTW
public import X86.Pilot.NC35TurnRingTW
public import X86.Pilot.NC35TurnRingTWF
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35FinTask
public import X86.Pilot.NC35FinKit2
public import X86.Pilot.NC35FinEnd
public import X86.Pilot.NC35FinRingRow
public import X86.Pilot.NC35FinRingKit
public import X86.Pilot.NC35FinRingBits
public import X86.Pilot.NC35FinFree
public import X86.Pilot.NC35BodyPre9
public import X86.Pilot.NC35TurnLoop
public import X86.Pilot.NC35TurnKit
public import X86.Pilot.NC35BodyTask
public import X86.Pilot.NC35TurnPatTC
public import X86.Pilot.NC35TurnPfx3
public import X86.Code.F.End_run_6e55a72e
public import X86.Pilot.NC35TurnBlkDefs
public import X86.Pilot.WhirRow8
public import X86.Pilot.NC35TurnBlkCall
public import X86.Pilot.NC35TurnBlkXat
public import X86.Pilot.WhirRow
public import X86.Pilot.NC35Spec
public import X86.Pilot.NC35Steps1
public import X86.Pilot.NC35Steps4
public import X86.Pilot.DispatchAllocProject
public import X86.Pilot.NC35BodyPre2
public import X86.Cfg.SpecWFromElemF128
public import X86.Pilot.NC35BodyPre4
public import X86.Pilot.NC35BodyPre5
public import X86.Pilot.NC35BodyPre6
public import X86.Pilot.NC35BodyPre8
public import X86.Cfg.SpecWLeaf
public import X86.Cfg.SpecWEndRun
public import X86.Cfg.SpecWFieldDot
public import X86.Cfg.SpecWNC10Kit
public import X86.Cfg.SpecWRows
public import X86.Cfg.SpecWXmulXAt
public import X86.Cfg.SpecWXmulXAtF128
public import X86.Pilot.NC35TurnPatT5
public import X86.Pilot.MbuFrame
public import X86.Pilot.NC35TurnPatT3
public import X86.Cfg.SpecWNC35Kit3
public import X86.Pilot.NC35TurnRingTDefs
public import X86.Pilot.NC35TurnRingTFD
public import X86.Pilot.NC35TurnConst
public import Kraken.Mem
public import X86.Cfg.SpecWNC7Kit2
public import X86.Cfg.SpecWNC7Walks
public import X86.Pilot.NC7Round1
public import X86.Cfg.SpecWNC7Spec
public import X86.Cfg.SpecWNC7Steps1
public import X86.Cfg.SpecWNC7Steps10
public import X86.Cfg.SpecWNC7Steps11
public import X86.Cfg.SpecWNC7Steps12
public import X86.Cfg.SpecWNC7Steps13
public import X86.Cfg.SpecWNC7Steps14
public import X86.Cfg.SpecWNC7Steps15
public import X86.Cfg.SpecWNC7Steps16
public import X86.Cfg.SpecWNC7Steps17
public import X86.Cfg.SpecWNC7Steps18
public import X86.Cfg.SpecWNC7Steps2
public import X86.Cfg.SpecWNC7Steps20
public import X86.Cfg.SpecWNC7Steps21
public import X86.Cfg.SpecWNC7Steps22
public import X86.Cfg.SpecWNC7Steps3
public import X86.Cfg.SpecWNC7Steps5
public import X86.Cfg.SpecWNC7Steps6
public import X86.Cfg.SpecWNC7Steps7
public import X86.Cfg.SpecWNC7Steps9
public import X86.Pilot.NC7Round2
public import X86.Pilot.NC7RoundV
public import X86.Pilot.NC7Round7
public import X86.Pilot.NC7Walks
public import X86.Code.F.New_call_d2ffa4e2
public import X86.Pilot.Memcpy
public import X86.Cfg.SpecWNC7Kit3
public import X86.Cfg.SpecWProgram6
public import X86.Cfg.SpecWAlong
public import X86.Code.F.Kernels_along_0a7fbf93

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
theorem newCall35WX [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    SpecWX Alloc.Reg (Host.addrOf X86.Code.F.New_call_77bcc9ac.offset) (fun m => NC35Model.Pre m ∧ NC35Body.BP m)
      NC35Model.Wt (DispatchAllocProject.PostR NC35Body.V35) :=
  have hp := X86.Code.F.New_call_77bcc9ac.placed h
  have hmc := (memcpyW h).toX (R := Alloc.Reg)
  have hms := (memsetW h).toX (R := Alloc.Reg)
  NC35All.specW hp
    ((SpecW.at_entry (X86.Code.F.End_run_6e55a72e.placed h) X86.Code.F.End_run_6e55a72e.entry_at (endRunW h)).toX (R := Alloc.Reg))
    (SpecWX.at_entry (X86.Code.F.From_elem_7ea7f35c.placed h) X86.Code.F.From_elem_7ea7f35c.entry_at (fromElemF128LvWX h hlibc))
    ((SpecW.at_entry (X86.Code.F.Field_dot_132b9ce2.placed h) X86.Code.F.Field_dot_132b9ce2.entry_at (fieldDotW h)).toX
      (R := Alloc.Reg))
    hmc hms
    ((SpecW.at_entry (X86.Code.F.Reduce_52eedc55.placed h) X86.Code.F.Reduce_52eedc55.entry_at (accReduceW h)).toX (R := Alloc.Reg))
    ((SpecW.at_entry (X86.Code.F.Whir_lanes_row_47b037e3.placed h) X86.Code.F.Whir_lanes_row_47b037e3.entry_at
      (whirRow8W h)).toX (R := Alloc.Reg))
    ((SpecW.at_entry (X86.Code.F.Whir_lanes_row_5dede984.placed h) X86.Code.F.Whir_lanes_row_5dede984.entry_at (whirRowW h)).toX
      (R := Alloc.Reg))
    ((SpecW.at_entry (X86.Code.F.Xmul_x_at_940e32ff.placed h) X86.Code.F.Xmul_x_at_940e32ff.entry_at (xmulXAtW h)).toX
      (R := Alloc.Reg))
    ((SpecW.at_entry (X86.Code.F.Xmul_x_at_5fe99578.placed h) X86.Code.F.Xmul_x_at_5fe99578.entry_at (xmulXAtF128W h)).toX
      (R := Alloc.Reg))
    hlibc.freeWX hlibc.posixMemalignWX
    (NC35TurnPatT9.patTurnOkW hp
      ((SpecW.at_entry (X86.Code.F.Mul_base_unreduced_c2f8be89.placed h) X86.Code.F.Mul_base_unreduced_c2f8be89.entry_at
        (mulBaseUnreducedSW h)).toX (R := Alloc.Reg)))
    (NC35TurnRingT.ringTurnOkW hp hms hmc)

/-- `Terms::project`'s pool task's frame: at the return, memory as at the entry outside its window, the registry and
the bytes not data memory at the entry. -/
theorem newCall35Frame [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    SpecWX Alloc.Reg (Host.addrOf X86.Code.F.New_call_77bcc9ac.offset) (fun m => NC35Model.Pre m ∧ NC35Body.BP m)
      NC35Model.Wt fun m m' => DispatchAllocProject.PostR NC35Body.V35 m m' ∧
        SameOutside m.dmem m'.dmem (fun p => NC35Model.Wt m p ∨ Alloc.Reg p ∨ m.dmem.get? p = none) :=
  (newCall35WX h hlibc).frame

/-- `keccak_gkr::kernels::along`, writing no memory. -/
theorem alongW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Kernels_along_0a7fbf93.offset) Along.Pre Along.Wt Along.Post :=
  Along.specW (X86.Code.F.Kernels_along_0a7fbf93.placed h)

/-- **The Keccak permutation's pool task** (`New_call_7`, `stable_keccak_gkr::witness::run_block`'s task), every step's
writes, the allocator's included, confined to the frame and the callees' windows below it, the range's slots, the
registry and the bytes not data memory at the entry; `calloc`, `free`, `memset`, `memcpy`, `kernels::along` and
`witness::transpose64` taken by their confined contracts. -/
theorem newCall7WX [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    SpecWX Alloc.Reg (Host.addrOf X86.Code.F.New_call_d2ffa4e2.offset) NC7Round1.PreR NC7Inv1.Wt NC7Inv1.Post :=
  have hp := X86.Code.F.New_call_d2ffa4e2.placed h
  have htr := (SpecW.at_entry (X86.Code.F.Witness_transpose64_595313c2.placed h) X86.Code.F.Witness_transpose64_595313c2.entry_at
    (transpose64W h)).toX (R := Alloc.Reg)
  NC7Round1.specRW hp hlibc.callocWX hlibc.freeWX htr
    (fun _ hm => NC7Round6.roundAW hp ((memsetW h).toX (R := Alloc.Reg)) hm)
    (NC7RoundB4.roundBW hp ((memcpyW h).toX (R := Alloc.Reg))
      ((SpecW.at_entry (X86.Code.F.Kernels_along_0a7fbf93.placed h) X86.Code.F.Kernels_along_0a7fbf93.entry_at (alongW h)).toX
        (R := Alloc.Reg)) htr)

/-- The Keccak permutation's pool task's frame: at the return, memory as at the entry outside its window, the
registry and the bytes not data memory at the entry. -/
theorem newCall7Frame [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    SpecWX Alloc.Reg (Host.addrOf X86.Code.F.New_call_d2ffa4e2.offset) NC7Round1.PreR NC7Inv1.Wt
      fun m m' => NC7Inv1.Post m m' ∧
        SameOutside m.dmem m'.dmem (fun p => NC7Inv1.Wt m p ∨ Alloc.Reg p ∨ m.dmem.get? p = none) :=
  (newCall7WX h hlibc).frame

end

end X86.Pilot.ProgramW
