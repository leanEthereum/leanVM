module

public import X86.Pilot.NC10TaskProgram
public import X86.Pilot.NC10Stage2
public import X86.Pilot.NC10RowSteps
public import X86.Code.Image

/-!
# `FillCtx::fill`'s pool task in the program, row by row

`New_call_10` by `fillTask`, its stage by `NC10Stage2.stageOk`, its row by `NC10Row.rowOk` over the Rust model
`rcv`: `from_elem`, `memcpy` and libc's allocator discharged, the switch tables from the loaded image
(`nc10Tables`); the row's steps not yet proved remain hypotheses.
-/

namespace X86.Pilot

open X86.Pilot.NC10Model X86.Pilot.NC10StageModel X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowPre X86.Pilot.NC10RowTab X86.Pilot.NC10RowSteps

@[expose] public section

/-- **The row's switch tables are the program's.** -/
theorem nc10Tables [XHost] {m : MachineData} (h : X86.Code.ImageLoaded m) : BPt m :=
  ⟨Loaded.bytesAt h (by decide +kernel), Loaded.bytesAt h (by decide +kernel), Loaded.bytesAt h (by decide +kernel),
    Loaded.bytesAt h (by decide +kernel), Loaded.bytesAt h (by decide +kernel)⟩

/-- The pool task of `stable_lean_vm_core::tables::FillCtx::fill`: its contract at its address in the program, every
row of its tasks' columns `FillCtx::row`'s values or the padding (`rcv`), given the stage's and the row's
preconditions, the loaded image and the stack's alignment; the row's steps not yet proved as hypotheses. -/
theorem newCall10 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hdisp : Disp217 X86.Code.F.New_call_10.offset rcv BP) (hkec : Kec217 X86.Code.F.New_call_10.offset rcv BP)
    (hrd : Rd335 X86.Code.F.New_call_10.offset rcv BP) (hjmp : Jmp335 X86.Code.F.New_call_10.offset rcv BP) :
    Spec (Host.addrOf X86.Code.F.New_call_10.offset)
      (fun m => NC10Model.Pre m ∧ BPc m ∧ BPr m ∧ X86.Code.ImageLoaded m ∧ (rspOf m).toNat % 16 = 8)
      (NC10Model.Post rcv) := fun m ⟨hpre, hc, hr, him, hal⟩ =>
  have hp := X86.Code.F.New_call_10.placed h
  fillTask h hlibc (fun _ hb => hb.2.2.2) (NC10Stage2.stageOk hp (fun _ hb => hb.1) (NC10Row.rowOk
    ⟨row116 hp, pad116 hp (memcpy h), op170 hp, cnt208 hp (fun _ hb => hb.1) (fun _ hb => hb.2.1), hdisp, hkec, hrd,
      hjmp, tail393 hp (fun _ hb => hb.1)⟩)) m ⟨hpre, hc, hr, nc10Tables him, hal⟩

end

end X86.Pilot
