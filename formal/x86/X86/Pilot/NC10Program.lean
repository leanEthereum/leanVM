module

public import X86.Pilot.NC10TaskProgram
public import X86.Pilot.NC10Stage2
public import X86.Pilot.NC10RowFin
public import X86.Code.Image

/-!
# `FillCtx::fill`'s pool task in the program, row by row

`New_call_10` by `fillTask`, its stage by `NC10Stage2.stageOk`, its row by `NC10Row.rowOk` over the Rust model
`rcv`: `from_elem`, `memcpy`, `F64::inv` and libc's allocator discharged, the switch tables and the row's anonymous
tables from the loaded image (`nc10Tables`).
-/

namespace X86.Pilot

open X86.Pilot.NC10Model X86.Pilot.NC10StageModel X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowPre X86.Pilot.NC10RowTab X86.Pilot.NC10RowSteps X86.Pilot.NC10RowFin

@[expose] public section

/-- **The row's switch tables are the program's.** -/
theorem nc10Tables [XHost] {m : MachineData} (h : X86.Code.ImageLoaded m) : BPt m :=
  ⟨Loaded.bytesAt h (by decide +kernel), Loaded.bytesAt h (by decide +kernel), Loaded.bytesAt h (by decide +kernel),
    Loaded.bytesAt h (by decide +kernel), Loaded.bytesAt h (by decide +kernel), Loaded.bytesAt h (by decide +kernel),
    Loaded.bytesAt h (by decide +kernel), Loaded.bytesAt h (by decide +kernel), Loaded.bytesAt h (by decide +kernel),
    Loaded.bytesAt h (by decide +kernel), Loaded.bytesAt h (by decide +kernel), Loaded.bytesAt h (by decide +kernel)⟩

/-- The pool task of `stable_lean_vm_core::tables::FillCtx::fill`: its contract at its address in the program, every
row of its tasks' columns `FillCtx::row`'s values or the padding (`rcv`), given the stage's and the row's
preconditions, the loaded image and the stack's alignment. -/
theorem newCall10 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.New_call_10.offset)
      (fun m => NC10Model.Pre m ∧ BPc m ∧ BPr m ∧ X86.Code.ImageLoaded m ∧ (rspOf m).toNat % 16 = 8)
      (NC10Model.Post rcv) := fun m ⟨hpre, hc, hr, him, hal⟩ =>
  have hp := X86.Code.F.New_call_10.placed h
  have hinv := Spec.at_entry (X86.Code.F.Inv.placed h) X86.Code.F.Inv.entry_at
    (F64Inv.spec (X86.Code.F.Inv.placed h))
  fillTask h hlibc (fun _ hb => hb.2.2.2) (NC10Stage2.stageOk hp (fun _ hb => hb.1) (NC10Row.rowOk
    ⟨row116 hp, pad116 hp (memcpy h), op170 hp, cnt208 hp (fun _ hb => hb.1) (fun _ hb => hb.2.1), disp217 hp,
      kec217 hp (memcpy h), rd335 hp, jmp335 hp hinv, tail393 hp (fun _ hb => hb.1)⟩)) m
    ⟨hpre, hc, hr, nc10Tables him, hal⟩

end

end X86.Pilot
