module

public import X86.Pilot.LayoutBuildMallocDone
public import X86.Pilot.LayoutBuildQAllocOk
public import X86.Pilot.RustAllocNN
public import X86.Pilot.LayoutBuildQfMain
public import X86.Pilot.Program
public import X86.Code.Placed
public import X86.Pilot.LayoutBuildWinLoop
public import X86.Pilot.LayoutBuildSplitFe
public import X86.Pilot.LayoutBuildLanesSpare
public import X86.Pilot.FromElemF64LvProgram
public import X86.Pilot.LayoutBuildKiStep
public import X86.Pilot.LayoutBuildTailCtx
public import X86.Pilot.LayoutBuildKoStep
public import X86.Pilot.LayoutBuildPadRet
public import X86.Pilot.RegVPad
public import X86.Pilot.LayoutBuildVecTail
public import X86.Pilot.LayoutBuildColTask
public import X86.Pilot.LayoutBuildFreeEnd
public import X86.Pilot.LayoutBuildFlMain
public import X86.Pilot.LayoutBuildShFree
public import X86.Pilot.LayoutBuildFnIface
public import X86.Pilot.LayoutBuildCnStep
public import X86.Pilot.LayoutBuildFnPre
public import X86.Pilot.LayoutBuildCeStep
public import X86.Code.F.Padding
public import X86.Code.F.Keccak256_keccak_f
public import X86.Pilot.LayoutBuildN7Step
public import X86.Pilot.LayoutBuildN7Tasks

/-!
# Sweep LBuild in the program

`cpu::layout::build` (`Layout_build`) at its address in the program, from the interface's eight parts
(`LayoutBuild.MallocOk`, `GpOk`, `QAllocOk`, `QFillOk`, `MidOk`, `TurnOk`, `SharedOk`, `FinOk`). `MallocOk` is
proved (`LayoutBuild.mallocOk`, libc's nonnull `malloc`), and `QAllocOk` (`LayoutBuild.qAllocOk`, `__rust_alloc`'s
nonnull contract: `layoutBuildOfParts2`), and `GpOk` and `QFillOk` (`LayoutBuild.gpOk`, `LayoutBuild.qFillOk`:
`dispatch`'s contract, `gPowersTask`, `filledTask`, `g_pow`'s tables from `TP` (`LayoutBuild.GpTab`), the two task
labels below `2^32`: `layoutBuildOfParts3`); the others are hypotheses, each to be discharged with
its callees' program theorems
(libc's `malloc` and `free`, `__rust_alloc` (`rustAllocNN`), `memcpy`, `from_elem` (`fromElemF64Lv`),
`Table::padding` (`tablePadding`), `grow_one` (`GrowNN.growOne_12`), `dispatch`'s contract
`DispatchKit.DispatchSpec D`, and the tasks `New_call_40` (`gPowersTask`), `New_call_21` (`filledTask`),
`New_call_19` (`keccakInputsTask`), `New_call_9` (`keccakOutputsTask`), `New_call_10` (`fillTask`, conditional),
`New_call_16` (`cellsTask`), `New_call_11` (`fillCounts`), `New_call_7` (`newCall7Img`), `New_call_8`
(`commitStatesTask`)).
-/

namespace X86.Pilot

@[expose] public section

/-- `cpu::layout::build`: its contract at its address in the program, given its seven unproved parts there, libc's
allocator succeeding. -/
theorem layoutBuildOfParts [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    {TP : MachineData → Prop} {V : LayoutBuild.Vals}
    (h2 : LayoutBuild.GpOk D TP X86.Code.F.Layout_build.offset)
    (h3 : LayoutBuild.QAllocOk D TP X86.Code.F.Layout_build.offset)
    (h4 : LayoutBuild.QFillOk D TP X86.Code.F.Layout_build.offset)
    (h5 : LayoutBuild.MidOk D TP V X86.Code.F.Layout_build.offset)
    (h6 : LayoutBuild.TurnOk D TP V X86.Code.F.Layout_build.offset)
    (h7 : LayoutBuild.SharedOk D TP V X86.Code.F.Layout_build.offset)
    (h8 : LayoutBuild.FinOk D TP V X86.Code.F.Layout_build.offset) :
    Spec (Host.addrOf X86.Code.F.Layout_build.offset) (LayoutBuild.Pre D TP) (LayoutBuild.Post D V) :=
  LayoutBuild.spec_of (LayoutBuild.mallocOk (X86.Code.F.Layout_build.placed h) hlibc.mallocOk) h2 h3 h4 h5 h6 h7 h8

/-- `__rust_alloc` with a nonnull result, at its label. -/
theorem lbRustAlloc [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Labels.label LayoutBuild.raL) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post) :=
  Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
    (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc.placed h) hlibc.mallocOk hlibc.posixMemalignOk)

/-- `cpu::layout::build` at its address in the program, `MallocOk` and `QAllocOk` discharged: given its six other
parts there, libc's allocator succeeding. -/
theorem layoutBuildOfParts2 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    {TP : MachineData → Prop} {V : LayoutBuild.Vals}
    (h2 : LayoutBuild.GpOk D TP X86.Code.F.Layout_build.offset)
    (h4 : LayoutBuild.QFillOk D TP X86.Code.F.Layout_build.offset)
    (h5 : LayoutBuild.MidOk D TP V X86.Code.F.Layout_build.offset)
    (h6 : LayoutBuild.TurnOk D TP V X86.Code.F.Layout_build.offset)
    (h7 : LayoutBuild.SharedOk D TP V X86.Code.F.Layout_build.offset)
    (h8 : LayoutBuild.FinOk D TP V X86.Code.F.Layout_build.offset) :
    Spec (Host.addrOf X86.Code.F.Layout_build.offset) (LayoutBuild.Pre D TP) (LayoutBuild.Post D V) :=
  layoutBuildOfParts h hlibc h2 (LayoutBuild.qAllocOk (X86.Code.F.Layout_build.placed h) (lbRustAlloc h hlibc)) h4 h5
    h6 h7 h8

/-- `cpu::layout::build` at its address in the program, `MallocOk`, `GpOk`, `QAllocOk` and `QFillOk` discharged: given
`dispatch`'s contract, `g_pow`'s tables from `TP`, `filled`'s task label below `2^32`, and its four other parts there,
libc's allocator succeeding. -/
theorem layoutBuildOfParts3 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    {TP : MachineData → Prop} {V : LayoutBuild.Vals} (hd : DispatchKit.DispatchSpec D)
    (htp : ∀ m, TP m → LayoutBuild.GpTab D m)
    (hlab : (Labels.label X86.Code.F.New_call_21.sym).toBitVec.toNat < 2 ^ 32)
    (h5 : LayoutBuild.MidOk D TP V X86.Code.F.Layout_build.offset)
    (h6 : LayoutBuild.TurnOk D TP V X86.Code.F.Layout_build.offset)
    (h7 : LayoutBuild.SharedOk D TP V X86.Code.F.Layout_build.offset)
    (h8 : LayoutBuild.FinOk D TP V X86.Code.F.Layout_build.offset) :
    Spec (Host.addrOf X86.Code.F.Layout_build.offset) (LayoutBuild.Pre D TP) (LayoutBuild.Post D V) :=
  layoutBuildOfParts2 h hlibc
    (LayoutBuild.gpOk (X86.Code.F.Layout_build.placed h) hd
      (Spec.at_entry (X86.Code.F.New_call_40.placed h) X86.Code.F.New_call_40.entry_at (gPowersTask h)) htp)
    (LayoutBuild.qFillOk (X86.Code.F.Layout_build.placed h) hd
      (Spec.at_entry (X86.Code.F.New_call_21.placed h) X86.Code.F.New_call_21.entry_at (filledTask h)) hlab)
    h5 h6 h7 h8

/-- `cpu::layout::build` at its address in the program, `MallocOk`, `GpOk`, `QAllocOk`, `QFillOk` and, of `MidOk`, the
windows' vector and the split (`LayoutBuild.winOk`, `outerOk`, `innerOk`, `feOk`: `__rust_alloc`, `from_elem`)
discharged: given `dispatch`'s contract, `g_pow`'s tables from `TP`, `filled`'s task label below `2^32`, `MidOk`'s
two other parts (`LanesOk`, `TailOk`) and the four other parts there, libc's allocator succeeding. -/
theorem layoutBuildOfParts4 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    {TP : MachineData → Prop} {V : LayoutBuild.Vals} (hd : DispatchKit.DispatchSpec D)
    (htp : ∀ m, TP m → LayoutBuild.GpTab D m)
    (hlab : (Labels.label X86.Code.F.New_call_21.sym).toBitVec.toNat < 2 ^ 32)
    (h5a : LayoutBuild.LanesOk D TP X86.Code.F.Layout_build.offset)
    (h5b : LayoutBuild.TailOk D TP V X86.Code.F.Layout_build.offset)
    (h6 : LayoutBuild.TurnOk D TP V X86.Code.F.Layout_build.offset)
    (h7 : LayoutBuild.SharedOk D TP V X86.Code.F.Layout_build.offset)
    (h8 : LayoutBuild.FinOk D TP V X86.Code.F.Layout_build.offset) :
    Spec (Host.addrOf X86.Code.F.Layout_build.offset) (LayoutBuild.Pre D TP) (LayoutBuild.Post D V) :=
  have hp := X86.Code.F.Layout_build.placed h
  layoutBuildOfParts3 h hlibc hd htp hlab
    (LayoutBuild.midOk_of (LayoutBuild.winOk hp (lbRustAlloc h hlibc)) (LayoutBuild.outerOk hp)
      (LayoutBuild.innerOk hp (LayoutBuild.feOk (Spec.at_entry (X86.Code.F.From_elem_3.placed h)
        X86.Code.F.From_elem_3.entry_at (fromElemF64Lv h hlibc)))) h5a h5b)
    h6 h7 h8

/-- `cpu::layout::build` at its address in the program, as `layoutBuildOfParts4` with `LanesOk` discharged
(`LayoutBuild.lanesOk`): given `dispatch`'s contract, `g_pow`'s tables from `TP`, `filled`'s task label below `2^32`,
`MidOk`'s last part `TailOk` and the four other parts there, libc's allocator succeeding. -/
theorem layoutBuildOfParts5 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    {TP : MachineData → Prop} {V : LayoutBuild.Vals} (hd : DispatchKit.DispatchSpec D)
    (htp : ∀ m, TP m → LayoutBuild.GpTab D m)
    (hlab : (Labels.label X86.Code.F.New_call_21.sym).toBitVec.toNat < 2 ^ 32)
    (h5b : LayoutBuild.TailOk D TP V X86.Code.F.Layout_build.offset)
    (h6 : LayoutBuild.TurnOk D TP V X86.Code.F.Layout_build.offset)
    (h7 : LayoutBuild.SharedOk D TP V X86.Code.F.Layout_build.offset)
    (h8 : LayoutBuild.FinOk D TP V X86.Code.F.Layout_build.offset) :
    Spec (Host.addrOf X86.Code.F.Layout_build.offset) (LayoutBuild.Pre D TP) (LayoutBuild.Post D V) :=
  layoutBuildOfParts4 h hlibc hd htp hlab (LayoutBuild.lanesOk (X86.Code.F.Layout_build.placed h)) h5b h6 h7 h8

/-- `cpu::layout::build` at its address in the program, as `layoutBuildOfParts5` with `TailOk` reduced to its
outputs' dispatch (`LayoutBuild.tailOk_of`: the inputs' allocation, their dispatch over `New_call_19`
(`keccakInputsTask`, `LayoutBuild.KIn` from `TP`), the outputs' allocation, the copy (`memcpy`) and `FillCtx`
discharged): given `dispatch`'s contract, the tasks' facts from `TP`, `filled`'s task label below `2^32`,
`LayoutBuild.PermOk` and the three other parts there, libc's allocator succeeding. -/
theorem layoutBuildOfParts6 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    {TP : MachineData → Prop} {V : LayoutBuild.Vals} (hd : DispatchKit.DispatchSpec D)
    (htp : ∀ m, TP m → LayoutBuild.GpTab D m)
    (hlab : (Labels.label X86.Code.F.New_call_21.sym).toBitVec.toNat < 2 ^ 32)
    (hki : ∀ m, TP m → LayoutBuild.KIn D V m)
    (h5c : LayoutBuild.PermOk D TP V X86.Code.F.Layout_build.offset)
    (h6 : LayoutBuild.TurnOk D TP V X86.Code.F.Layout_build.offset)
    (h7 : LayoutBuild.SharedOk D TP V X86.Code.F.Layout_build.offset)
    (h8 : LayoutBuild.FinOk D TP V X86.Code.F.Layout_build.offset) :
    Spec (Host.addrOf X86.Code.F.Layout_build.offset) (LayoutBuild.Pre D TP) (LayoutBuild.Post D V) :=
  have hp := X86.Code.F.Layout_build.placed h
  layoutBuildOfParts5 h hlibc hd htp hlab
    (LayoutBuild.tailOk_of (LayoutBuild.inAllocOk hp (lbRustAlloc h hlibc))
      (LayoutBuild.inFillOk hp hd (Spec.at_entry (X86.Code.F.New_call_19.placed h) X86.Code.F.New_call_19.entry_at
        (keccakInputsTask h)) hki)
      (LayoutBuild.outAllocOk hp (lbRustAlloc h hlibc)) (LayoutBuild.copyOk hp (memcpy h)) h5c
      (LayoutBuild.ctxOk hp))
    h6 h7 h8

/-- `cpu::layout::build` at its address in the program, as `layoutBuildOfParts6` with the outputs' dispatch discharged
(`LayoutBuild.permOk`: `dispatch`'s contract over `New_call_9`'s tasks, `keccakOutputsTask`, `LayoutBuild.KOut` from
`TP`): given `dispatch`'s contract, the tasks' facts from `TP`, `filled`'s task label below `2^32`, and the three
other parts there, libc's allocator succeeding. -/
theorem layoutBuildOfParts7 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    {TP : MachineData → Prop} {V : LayoutBuild.Vals} (hd : DispatchKit.DispatchSpec D)
    (htp : ∀ m, TP m → LayoutBuild.GpTab D m)
    (hlab : (Labels.label X86.Code.F.New_call_21.sym).toBitVec.toNat < 2 ^ 32)
    (hki : ∀ m, TP m → LayoutBuild.KIn D V m) (hko : ∀ m, TP m → LayoutBuild.KOut D m)
    (h6 : LayoutBuild.TurnOk D TP V X86.Code.F.Layout_build.offset)
    (h7 : LayoutBuild.SharedOk D TP V X86.Code.F.Layout_build.offset)
    (h8 : LayoutBuild.FinOk D TP V X86.Code.F.Layout_build.offset) :
    Spec (Host.addrOf X86.Code.F.Layout_build.offset) (LayoutBuild.Pre D TP) (LayoutBuild.Post D V) :=
  layoutBuildOfParts6 h hlibc hd htp hlab hki
    (LayoutBuild.permOk (X86.Code.F.Layout_build.placed h) hd
      (Spec.at_entry (X86.Code.F.New_call_9.placed h) X86.Code.F.New_call_9.entry_at (keccakOutputsTask h)) hko)
    h6 h7 h8

/-- **`cpu::layout::build`, the turns' head discharged**: `TurnOk` from its parts (`LayoutBuild.turnOk_of`), the
padding row (`LayoutBuild.padOk`: the walk to `Table::padding` over the tables `TT` from `TP`, then `padding`'s
contract with its registry clause for every entry but its buffer's, `PadPost`), the other five parts hypotheses. -/
theorem layoutBuildOfParts8 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    {TP : MachineData → Prop} {V : LayoutBuild.Vals} (hd : DispatchKit.DispatchSpec D)
    (htp : ∀ m, TP m → LayoutBuild.GpTab D m)
    (hlab : (Labels.label X86.Code.F.New_call_21.sym).toBitVec.toNat < 2 ^ 32)
    (hki : ∀ m, TP m → LayoutBuild.KIn D V m) (hko : ∀ m, TP m → LayoutBuild.KOut D m)
    (htt : ∀ m, TP m → LayoutBuild.TT D m)
    (hpad : Spec (Labels.label X86.Code.F.Padding.sym) Padding.Pre LayoutBuild.PadPost)
    (hc : LayoutBuild.CountOk D TP V X86.Code.F.Layout_build.offset)
    (hv : LayoutBuild.VecOk D TP V X86.Code.F.Layout_build.offset)
    (hcol : LayoutBuild.ColOk D TP V X86.Code.F.Layout_build.offset)
    (hf : LayoutBuild.FillOk D TP V X86.Code.F.Layout_build.offset)
    (hfr : LayoutBuild.FreeOk D TP V X86.Code.F.Layout_build.offset)
    (h7 : LayoutBuild.SharedOk D TP V X86.Code.F.Layout_build.offset)
    (h8 : LayoutBuild.FinOk D TP V X86.Code.F.Layout_build.offset) :
    Spec (Host.addrOf X86.Code.F.Layout_build.offset) (LayoutBuild.Pre D TP) (LayoutBuild.Post D V) :=
  layoutBuildOfParts7 h hlibc hd htp hlab hki hko
    (LayoutBuild.turnOk_of (LayoutBuild.padOk (X86.Code.F.Layout_build.placed h) hpad htt) hc hv hcol hf hfr) h7 h8


/-- `Table::padding` at its label, every registry entry at a data byte kept but its buffer's (`Padding.specV` over
`from_elem`'s `PostLv`), libc's allocator succeeding. -/
theorem lbPadding [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Labels.label X86.Code.F.Padding.sym) Padding.Pre LayoutBuild.PadPost :=
  Spec.at_entry (X86.Code.F.Padding.placed h) X86.Code.F.Padding.entry_at
    (Padding.specV (X86.Code.F.Padding.placed h)
      (Spec.at_entry (X86.Code.F.From_elem_3.placed h) X86.Code.F.From_elem_3.entry_at (fromElemF64Lv h hlibc))
      (Spec.at_entry (X86.Code.F.Keccak256_keccak_f.placed h) X86.Code.F.Keccak256_keccak_f.entry_at
        (keccak256KeccakF h))
      (memcpy h))

/-- **`cpu::layout::build`, the padding's contract discharged**: `layoutBuildOfParts8` with `lbPadding`. -/
theorem layoutBuildOfParts9 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    {TP : MachineData → Prop} {V : LayoutBuild.Vals} (hd : DispatchKit.DispatchSpec D)
    (htp : ∀ m, TP m → LayoutBuild.GpTab D m)
    (hlab : (Labels.label X86.Code.F.New_call_21.sym).toBitVec.toNat < 2 ^ 32)
    (hki : ∀ m, TP m → LayoutBuild.KIn D V m) (hko : ∀ m, TP m → LayoutBuild.KOut D m)
    (htt : ∀ m, TP m → LayoutBuild.TT D m)
    (hc : LayoutBuild.CountOk D TP V X86.Code.F.Layout_build.offset)
    (hv : LayoutBuild.VecOk D TP V X86.Code.F.Layout_build.offset)
    (hcol : LayoutBuild.ColOk D TP V X86.Code.F.Layout_build.offset)
    (hf : LayoutBuild.FillOk D TP V X86.Code.F.Layout_build.offset)
    (hfr : LayoutBuild.FreeOk D TP V X86.Code.F.Layout_build.offset)
    (h7 : LayoutBuild.SharedOk D TP V X86.Code.F.Layout_build.offset)
    (h8 : LayoutBuild.FinOk D TP V X86.Code.F.Layout_build.offset) :
    Spec (Host.addrOf X86.Code.F.Layout_build.offset) (LayoutBuild.Pre D TP) (LayoutBuild.Post D V) :=
  layoutBuildOfParts8 h hlibc hd htp hlab hki hko htt (lbPadding h hlibc) hc hv hcol hf hfr h7 h8


/-- **`cpu::layout::build`, a turn's counts and tasks' vectors discharged**: `layoutBuildOfParts9` with
`LayoutBuild.countOk` (the row counts' `DIV`s, `__rust_alloc` of the tasks' vector) and `LayoutBuild.vecOk` (each
task's `Vec::with_capacity(width)`). -/
theorem layoutBuildOfParts10 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    {TP : MachineData → Prop} {V : LayoutBuild.Vals} (hd : DispatchKit.DispatchSpec D)
    (htp : ∀ m, TP m → LayoutBuild.GpTab D m)
    (hlab : (Labels.label X86.Code.F.New_call_21.sym).toBitVec.toNat < 2 ^ 32)
    (hki : ∀ m, TP m → LayoutBuild.KIn D V m) (hko : ∀ m, TP m → LayoutBuild.KOut D m)
    (htt : ∀ m, TP m → LayoutBuild.TT D m)
    (hcol : LayoutBuild.ColOk D TP V X86.Code.F.Layout_build.offset)
    (hf : LayoutBuild.FillOk D TP V X86.Code.F.Layout_build.offset)
    (hfr : LayoutBuild.FreeOk D TP V X86.Code.F.Layout_build.offset)
    (h7 : LayoutBuild.SharedOk D TP V X86.Code.F.Layout_build.offset)
    (h8 : LayoutBuild.FinOk D TP V X86.Code.F.Layout_build.offset) :
    Spec (Host.addrOf X86.Code.F.Layout_build.offset) (LayoutBuild.Pre D TP) (LayoutBuild.Post D V) :=
  have hp := X86.Code.F.Layout_build.placed h
  layoutBuildOfParts9 h hlibc hd htp hlab hki hko htt (LayoutBuild.countOk hp (lbRustAlloc h hlibc) htt)
    (LayoutBuild.vecOk hp (lbRustAlloc h hlibc)) hcol hf hfr h7 h8


/-- **`cpu::layout::build`, a turn's column loop discharged**: `layoutBuildOfParts10` with `LayoutBuild.colOk` (each
filled column's window checked to be the height, its chunks pushed to the tasks). -/
theorem layoutBuildOfParts11 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    {TP : MachineData → Prop} {V : LayoutBuild.Vals} (hd : DispatchKit.DispatchSpec D)
    (htp : ∀ m, TP m → LayoutBuild.GpTab D m)
    (hlab : (Labels.label X86.Code.F.New_call_21.sym).toBitVec.toNat < 2 ^ 32)
    (hki : ∀ m, TP m → LayoutBuild.KIn D V m) (hko : ∀ m, TP m → LayoutBuild.KOut D m)
    (htt : ∀ m, TP m → LayoutBuild.TT D m)
    (hf : LayoutBuild.FillOk D TP V X86.Code.F.Layout_build.offset)
    (hfr : LayoutBuild.FreeOk D TP V X86.Code.F.Layout_build.offset)
    (h7 : LayoutBuild.SharedOk D TP V X86.Code.F.Layout_build.offset)
    (h8 : LayoutBuild.FinOk D TP V X86.Code.F.Layout_build.offset) :
    Spec (Host.addrOf X86.Code.F.Layout_build.offset) (LayoutBuild.Pre D TP) (LayoutBuild.Post D V) :=
  layoutBuildOfParts10 h hlibc hd htp hlab hki hko htt (LayoutBuild.colOk (X86.Code.F.Layout_build.placed h)) hf hfr
    h7 h8

/-- **`cpu::layout::build`, a turn's frees discharged**: `layoutBuildOfParts11` with `LayoutBuild.freeOk` (the tasks'
vectors, their vector and the padding row freed, on to the next table or past the last). -/
theorem layoutBuildOfParts12 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    {TP : MachineData → Prop} {V : LayoutBuild.Vals} (hd : DispatchKit.DispatchSpec D)
    (htp : ∀ m, TP m → LayoutBuild.GpTab D m)
    (hlab : (Labels.label X86.Code.F.New_call_21.sym).toBitVec.toNat < 2 ^ 32)
    (hki : ∀ m, TP m → LayoutBuild.KIn D V m) (hko : ∀ m, TP m → LayoutBuild.KOut D m)
    (htt : ∀ m, TP m → LayoutBuild.TT D m)
    (hf : LayoutBuild.FillOk D TP V X86.Code.F.Layout_build.offset)
    (h7 : LayoutBuild.SharedOk D TP V X86.Code.F.Layout_build.offset)
    (h8 : LayoutBuild.FinOk D TP V X86.Code.F.Layout_build.offset) :
    Spec (Host.addrOf X86.Code.F.Layout_build.offset) (LayoutBuild.Pre D TP) (LayoutBuild.Post D V) :=
  layoutBuildOfParts11 h hlibc hd htp hlab hki hko htt hf
    (LayoutBuild.freeOk (X86.Code.F.Layout_build.placed h) hlibc) h7 h8

/-- **`cpu::layout::build`, a turn's fill discharged**: `layoutBuildOfParts12` with `LayoutBuild.fillOk` (the fill's
dispatch over `LayoutBuild.flF`), given `dispatch`'s contract for allocating families keeping `RegInv` and the fill's
tasks' contract `LayoutBuild.FillTasks` (`New_call_10`'s, on every range). -/
theorem layoutBuildOfParts13 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    {TP : MachineData → Prop} {V : LayoutBuild.Vals} (hd : DispatchKit.DispatchSpec D)
    (hdA : DispatchAllocRg.ADispatchSpecRg D)
    (htp : ∀ m, TP m → LayoutBuild.GpTab D m)
    (hlab : (Labels.label X86.Code.F.New_call_21.sym).toBitVec.toNat < 2 ^ 32)
    (hlab10 : (Labels.label X86.Code.F.New_call_10.sym).toBitVec.toNat < 2 ^ 32)
    (hki : ∀ m, TP m → LayoutBuild.KIn D V m) (hko : ∀ m, TP m → LayoutBuild.KOut D m)
    (htt : ∀ m, TP m → LayoutBuild.TT D m) (hft : LayoutBuild.FillTasks D TP V)
    (h7 : LayoutBuild.SharedOk D TP V X86.Code.F.Layout_build.offset)
    (h8 : LayoutBuild.FinOk D TP V X86.Code.F.Layout_build.offset) :
    Spec (Host.addrOf X86.Code.F.Layout_build.offset) (LayoutBuild.Pre D TP) (LayoutBuild.Post D V) :=
  layoutBuildOfParts12 h hlibc hd htp hlab hki hko htt
    (LayoutBuild.fillOk (X86.Code.F.Layout_build.placed h) hdA hft hlab10) h7 h8

/-- **`cpu::layout::build`, split at its blocked dispatches**: `layoutBuildOfParts13` with `SharedOk` from
`LayoutBuild.sharedOk_of` (`free` of the outputs proved: `LayoutBuild.shFreeOk`; the checks and chunk views
`ShChkOk`, the cells' dispatch `CellsOk`, the counters' dispatch `CountsOk` left) and `FinOk` from
`LayoutBuild.finOk_of` (`FinPreOk`, `run_blocks`' dispatch `Nc7Ok`, `FinPostOk` left). -/
theorem layoutBuildOfParts14 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    {TP : MachineData → Prop} {V : LayoutBuild.Vals} (hd : DispatchKit.DispatchSpec D)
    (hdA : DispatchAllocRg.ADispatchSpecRg D)
    (htp : ∀ m, TP m → LayoutBuild.GpTab D m)
    (hlab : (Labels.label X86.Code.F.New_call_21.sym).toBitVec.toNat < 2 ^ 32)
    (hlab10 : (Labels.label X86.Code.F.New_call_10.sym).toBitVec.toNat < 2 ^ 32)
    (hki : ∀ m, TP m → LayoutBuild.KIn D V m) (hko : ∀ m, TP m → LayoutBuild.KOut D m)
    (htt : ∀ m, TP m → LayoutBuild.TT D m) (hft : LayoutBuild.FillTasks D TP V)
    (hsc : LayoutBuild.ShChkOk D TP V X86.Code.F.Layout_build.offset)
    (hce : LayoutBuild.CellsOk D TP V X86.Code.F.Layout_build.offset)
    (hcn : LayoutBuild.CountsOk D TP V X86.Code.F.Layout_build.offset)
    (hfp : LayoutBuild.FinPreOk D TP V X86.Code.F.Layout_build.offset)
    (hn7 : LayoutBuild.Nc7Ok D TP V X86.Code.F.Layout_build.offset)
    (hfq : LayoutBuild.FinPostOk D TP V X86.Code.F.Layout_build.offset) :
    Spec (Host.addrOf X86.Code.F.Layout_build.offset) (LayoutBuild.Pre D TP) (LayoutBuild.Post D V) :=
  layoutBuildOfParts13 h hlibc hd hdA htp hlab hlab10 hki hko htt hft
    (LayoutBuild.sharedOk_of (LayoutBuild.shFreeOk (X86.Code.F.Layout_build.placed h) hlibc) hsc hce hcn)
    (LayoutBuild.finOk_of hfp hn7 hfq)


/-- **`cpu::layout::build`, the shared columns' checks and counters discharged**: `layoutBuildOfParts14` with
`LayoutBuild.shChkOk` (the memory columns' checks and chunk views) and `LayoutBuild.countsOk` (the bytecode counters'
dispatch over `LayoutBuild.cnF`, `fillCounts`, `LayoutBuild.CnTab` from `TP`). -/
theorem layoutBuildOfParts15 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    {TP : MachineData → Prop} {V : LayoutBuild.Vals} (hd : DispatchKit.DispatchSpec D)
    (hdA : DispatchAllocRg.ADispatchSpecRg D)
    (htp : ∀ m, TP m → LayoutBuild.GpTab D m)
    (hlab : (Labels.label X86.Code.F.New_call_21.sym).toBitVec.toNat < 2 ^ 32)
    (hlab10 : (Labels.label X86.Code.F.New_call_10.sym).toBitVec.toNat < 2 ^ 32)
    (hlab16 : (Labels.label X86.Code.F.New_call_16.sym).toBitVec.toNat < 2 ^ 32)
    (hki : ∀ m, TP m → LayoutBuild.KIn D V m) (hko : ∀ m, TP m → LayoutBuild.KOut D m)
    (htt : ∀ m, TP m → LayoutBuild.TT D m) (hcn : ∀ m, TP m → LayoutBuild.CnTab D m)
    (hft : LayoutBuild.FillTasks D TP V)
    (hce : LayoutBuild.CellsOk D TP V X86.Code.F.Layout_build.offset)
    (hfp : LayoutBuild.FinPreOk D TP V X86.Code.F.Layout_build.offset)
    (hn7 : LayoutBuild.Nc7Ok D TP V X86.Code.F.Layout_build.offset)
    (hfq : LayoutBuild.FinPostOk D TP V X86.Code.F.Layout_build.offset) :
    Spec (Host.addrOf X86.Code.F.Layout_build.offset) (LayoutBuild.Pre D TP) (LayoutBuild.Post D V) :=
  layoutBuildOfParts14 h hlibc hd hdA htp hlab hlab10 hki hko htt hft
    (LayoutBuild.shChkOk (X86.Code.F.Layout_build.placed h) hlab16) hce
    (LayoutBuild.countsOk (X86.Code.F.Layout_build.placed h) hd
      (Spec.at_entry (X86.Code.F.New_call_11.placed h) X86.Code.F.New_call_11.entry_at (fillCounts h)) hcn)
    hfp hn7 hfq


/-- **`cpu::layout::build`, `keccak::place`'s head discharged**: `layoutBuildOfParts15` with `LayoutBuild.finPreOk`
(`n_log`, the checks, `malloc` of the blocks' slots). -/
theorem layoutBuildOfParts16 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    {TP : MachineData → Prop} {V : LayoutBuild.Vals} (hd : DispatchKit.DispatchSpec D)
    (hdA : DispatchAllocRg.ADispatchSpecRg D)
    (htp : ∀ m, TP m → LayoutBuild.GpTab D m)
    (hlab : (Labels.label X86.Code.F.New_call_21.sym).toBitVec.toNat < 2 ^ 32)
    (hlab10 : (Labels.label X86.Code.F.New_call_10.sym).toBitVec.toNat < 2 ^ 32)
    (hlab16 : (Labels.label X86.Code.F.New_call_16.sym).toBitVec.toNat < 2 ^ 32)
    (hlab7 : (Labels.label X86.Code.F.New_call_7.sym).toBitVec.toNat < 2 ^ 32)
    (hki : ∀ m, TP m → LayoutBuild.KIn D V m) (hko : ∀ m, TP m → LayoutBuild.KOut D m)
    (htt : ∀ m, TP m → LayoutBuild.TT D m) (hcn : ∀ m, TP m → LayoutBuild.CnTab D m)
    (hft : LayoutBuild.FillTasks D TP V)
    (hce : LayoutBuild.CellsOk D TP V X86.Code.F.Layout_build.offset)
    (hn7 : LayoutBuild.Nc7Ok D TP V X86.Code.F.Layout_build.offset)
    (hfq : LayoutBuild.FinPostOk D TP V X86.Code.F.Layout_build.offset) :
    Spec (Host.addrOf X86.Code.F.Layout_build.offset) (LayoutBuild.Pre D TP) (LayoutBuild.Post D V) :=
  layoutBuildOfParts15 h hlibc hd hdA htp hlab hlab10 hlab16 hki hko htt hcn hft hce
    (LayoutBuild.finPreOk (X86.Code.F.Layout_build.placed h) hlibc hlab7) hn7 hfq


/-- **`cpu::layout::build`, the cells' dispatch over its tasks' contract**: `layoutBuildOfParts16` with
`LayoutBuild.cellsOk` (`dispatch`'s contract over `LayoutBuild.ceF`, given `New_call_16`'s tasks' contract
`LayoutBuild.CellsTasks`). -/
theorem layoutBuildOfParts17 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    {TP : MachineData → Prop} {V : LayoutBuild.Vals} (hd : DispatchKit.DispatchSpec D)
    (hdA : DispatchAllocRg.ADispatchSpecRg D)
    (htp : ∀ m, TP m → LayoutBuild.GpTab D m)
    (hlab : (Labels.label X86.Code.F.New_call_21.sym).toBitVec.toNat < 2 ^ 32)
    (hlab10 : (Labels.label X86.Code.F.New_call_10.sym).toBitVec.toNat < 2 ^ 32)
    (hlab16 : (Labels.label X86.Code.F.New_call_16.sym).toBitVec.toNat < 2 ^ 32)
    (hlab7 : (Labels.label X86.Code.F.New_call_7.sym).toBitVec.toNat < 2 ^ 32)
    (hki : ∀ m, TP m → LayoutBuild.KIn D V m) (hko : ∀ m, TP m → LayoutBuild.KOut D m)
    (htt : ∀ m, TP m → LayoutBuild.TT D m) (hcn : ∀ m, TP m → LayoutBuild.CnTab D m)
    (hft : LayoutBuild.FillTasks D TP V) (hct : LayoutBuild.CellsTasks D TP V)
    (hn7 : LayoutBuild.Nc7Ok D TP V X86.Code.F.Layout_build.offset)
    (hfq : LayoutBuild.FinPostOk D TP V X86.Code.F.Layout_build.offset) :
    Spec (Host.addrOf X86.Code.F.Layout_build.offset) (LayoutBuild.Pre D TP) (LayoutBuild.Post D V) :=
  layoutBuildOfParts16 h hlibc hd hdA htp hlab hlab10 hlab16 hlab7 hki hko htt hcn hft
    (LayoutBuild.cellsOk (X86.Code.F.Layout_build.placed h) hd hct) hn7 hfq


/-- **`layout::build` from its parts**, `run_blocks`' dispatch discharged by `nc7Ok` given its tasks' contract
(`Nc7Tasks`). -/
theorem layoutBuildOfParts18 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    {TP : MachineData → Prop} {V : LayoutBuild.Vals} (hd : DispatchKit.DispatchSpec D)
    (hdA : DispatchAllocRg.ADispatchSpecRg D)
    (htp : ∀ m, TP m → LayoutBuild.GpTab D m)
    (hlab : (Labels.label X86.Code.F.New_call_21.sym).toBitVec.toNat < 2 ^ 32)
    (hlab10 : (Labels.label X86.Code.F.New_call_10.sym).toBitVec.toNat < 2 ^ 32)
    (hlab16 : (Labels.label X86.Code.F.New_call_16.sym).toBitVec.toNat < 2 ^ 32)
    (hlab7 : (Labels.label X86.Code.F.New_call_7.sym).toBitVec.toNat < 2 ^ 32)
    (hki : ∀ m, TP m → LayoutBuild.KIn D V m) (hko : ∀ m, TP m → LayoutBuild.KOut D m)
    (htt : ∀ m, TP m → LayoutBuild.TT D m) (hcn : ∀ m, TP m → LayoutBuild.CnTab D m)
    (hft : LayoutBuild.FillTasks D TP V) (hct : LayoutBuild.CellsTasks D TP V) (hn7 : LayoutBuild.Nc7Tasks D TP V)
    (hfq : LayoutBuild.FinPostOk D TP V X86.Code.F.Layout_build.offset) :
    Spec (Host.addrOf X86.Code.F.Layout_build.offset) (LayoutBuild.Pre D TP) (LayoutBuild.Post D V) :=
  layoutBuildOfParts17 h hlibc hd hdA htp hlab hlab10 hlab16 hlab7 hki hko htt hcn hft hct
    (LayoutBuild.nc7Ok (X86.Code.F.Layout_build.placed h) hdA hn7) hfq


/-- **`layout::build` from its parts**, `run_blocks`' tasks' contract discharged by `newCall7D` (`nc7Tasks`), given
the `TP` item `N7Tab`. -/
theorem layoutBuildOfParts19 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    {TP : MachineData → Prop} {V : LayoutBuild.Vals} (hd : DispatchKit.DispatchSpec D)
    (hdA : DispatchAllocRg.ADispatchSpecRg D)
    (htp : ∀ m, TP m → LayoutBuild.GpTab D m)
    (hlab : (Labels.label X86.Code.F.New_call_21.sym).toBitVec.toNat < 2 ^ 32)
    (hlab10 : (Labels.label X86.Code.F.New_call_10.sym).toBitVec.toNat < 2 ^ 32)
    (hlab16 : (Labels.label X86.Code.F.New_call_16.sym).toBitVec.toNat < 2 ^ 32)
    (hlab7 : (Labels.label X86.Code.F.New_call_7.sym).toBitVec.toNat < 2 ^ 32)
    (hki : ∀ m, TP m → LayoutBuild.KIn D V m) (hko : ∀ m, TP m → LayoutBuild.KOut D m)
    (htt : ∀ m, TP m → LayoutBuild.TT D m) (hcn : ∀ m, TP m → LayoutBuild.CnTab D m)
    (hn7 : ∀ m, TP m → LayoutBuild.N7Tab D m)
    (hft : LayoutBuild.FillTasks D TP V) (hct : LayoutBuild.CellsTasks D TP V)
    (hfq : LayoutBuild.FinPostOk D TP V X86.Code.F.Layout_build.offset) :
    Spec (Host.addrOf X86.Code.F.Layout_build.offset) (LayoutBuild.Pre D TP) (LayoutBuild.Post D V) :=
  layoutBuildOfParts18 h hlibc hd hdA htp hlab hlab10 hlab16 hlab7 hki hko htt hcn hft hct
    (LayoutBuild.nc7Tasks
      (Spec.at_entry (X86.Code.F.New_call_7.placed h) X86.Code.F.New_call_7.entry_at (newCall7D h hlibc)) hn7) hfq

end

end X86.Pilot
