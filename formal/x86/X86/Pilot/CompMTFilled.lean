module

public import X86.Pilot.CompMT
public import X86.Auto.MCFilled
public import X86.Pilot.Program
public import X86.Pilot.RustAllocNN
public import X86.Cfg.SpecWProgram2
public import X86.Pilot.T0TaskEntries
public import X86.Code.Placed

/-!
# `Stable_parallel_map_collect_844c19b4` in the view host (`CompMT.MCW.specTW`)

The `map_collect` wrapper of `filled` (8-byte slots, task `New_call_02b4ebba`) with `dispatch` the view host's contract
`dispC D (XAll D)`: its call site's `CallOkR` and its family's `TasksWS` discharged by `CompMT`, from the task's
program theorems `filledTask` (`Spec`) and `filledTaskW` (`SpecW`); the task's entry by `taskEntry_02b4ebba`, the
code facts by `decide`. Left to the caller, in the precondition: `MCPre`, `TaskOk`, `TaskOkW`, the count's bound.
-/

namespace X86.Pilot

@[expose] public section

open X86.Auto X86.Auto.MCFilled X86.Pilot.CompMT in
/-- **`map_collect` (`844c19b4`) in the view host**, its task's contract `Filled.Pre`/`Filled.Wt`/`Filled.Post`. -/
theorem mapCollectFilledTW [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {D S : Nat} (hc : XHost0.ext (Labels.label End.dispatchLabel) = some (T0Disp.dispC D (XAll D)))
    (hS : S + 88 ≤ End.poolStackBytes) {ro : MachineData → List (BitVec 64 × Nat)}
    {R : MachineData → Nat → DataMem → BitVec 64 → Prop}
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < 8, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      R m i d a → R m i d' a) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_map_collect_844c19b4.offset)
      (MCPreTW W S 8 8 task ro Filled.Pre Filled.Wt Filled.Post R D) (MCPostL 8 8 48 (D + S) R) :=
  MCW.specTW h (X86.Code.F.Stable_parallel_map_collect_844c19b4.placed h) hlibc.fsKept ok hc
    (Spec.at_entry (X86.Code.F.New_call_02b4ebba.placed h) X86.Code.F.New_call_02b4ebba.entry_at (filledTask h))
    (SpecW.at_entry (X86.Code.F.New_call_02b4ebba.placed h) X86.Code.F.New_call_02b4ebba.entry_at
      (ProgramW.filledTaskW h))
    (by
      have e := (X86.Code.F.New_call_02b4ebba.placed h).label X86.Code.F.New_call_02b4ebba.entry_at
      rw [Nat.add_zero] at e
      exact (congrArg PoolEnd.TaskEntry e).mpr (T0TaskEntries.taskEntry_02b4ebba h))
    hS (ins := _) rfl (by decide) hR (fun h ↦ nomatch h)
    (fun _ ↦ Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h)
      X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocOk hlibc.posixMemalignOk))

end

end X86.Pilot
