module

public import X86.Cfg.SpecWProgram2
public import X86.Code.Placed
public import X86.Pilot.AutoMCFilled16bTProgram
public import X86.Pilot.AutoMCFilled32TProgram
public import X86.Pilot.AutoMCFilledTProgram
public import X86.Pilot.AutoMCTransposeTProgram
public import X86.Pilot.CompMT
public import X86.Pilot.Program
public import X86.Pilot.RustAllocNN
public import X86.Pilot.SweepQProgram
public import X86.Pilot.T0TaskEntries

/-!
# `map_collect` task wrappers in the view host, by `scripts/gen_program.py mtwrap` (generated)

Each is `CompMT.MCW.specTW` over the task's program theorems `Spec` and `SpecW`. Regenerate, do not edit.
-/

namespace X86.Pilot

@[expose] public section

open X86.Auto X86.Auto.MCFilled16b X86.Pilot.CompMT in
/-- `Stable_parallel_map_collect_41a76fa9` in the view host (generated from `mapCollectFilled16bT`). -/
theorem Gen.mt_Stable_parallel_map_collect_41a76fa9 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hlibc : Alloc.Libc)
    {D S : Nat} (hc : XHost0.ext (Labels.label End.dispatchLabel) = some (T0Disp.dispC D (XAll D)))
    (hS : S + 88 ≤ End.poolStackBytes) {ro : MachineData → List (BitVec 64 × Nat)}
    {R : MachineData → Nat → DataMem → BitVec 64 → Prop}
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < 16, d'.get? (a + BitVec.ofNat 64 j) = d.get?
        (a + BitVec.ofNat 64 j)) → R m i d a → R m i d' a) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_map_collect_41a76fa9.offset)
      (MCPreTW W S 16 8 task ro Filled16b.Pre Filled16b.Wt Filled16b.Post R D) (MCPostL 16 8 48 (D + S) R) :=
  MCW.specTW h (X86.Code.F.Stable_parallel_map_collect_41a76fa9.placed h) hlibc.fsKept ok hc
    (Spec.at_entry (X86.Code.F.New_call_bc1a32db.placed h) X86.Code.F.New_call_bc1a32db.entry_at
        (X86.Pilot.filled16bTask h))
    (SpecW.at_entry (X86.Code.F.New_call_bc1a32db.placed h) X86.Code.F.New_call_bc1a32db.entry_at
        (X86.Pilot.ProgramW.filled16bTaskW h))
    (by
      have e := (X86.Code.F.New_call_bc1a32db.placed h).label X86.Code.F.New_call_bc1a32db.entry_at
      rw [Nat.add_zero] at e
      exact (congrArg PoolEnd.TaskEntry e).mpr (T0TaskEntries.taskEntry_bc1a32db h))
    hS (ins := _) rfl (by decide) hR (fun _ ↦ hlibc.mallocOk)
    (fun hw ↦ by
      first
        | exact absurd hw (by decide)
        | exact (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h)
            X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
          (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocOk hlibc.posixMemalignOk)))
    (fun _ ↦ hlibc.posixMemalignOk)

open X86.Auto X86.Auto.MCFilled32 X86.Pilot.CompMT in
/-- `Stable_parallel_map_collect_e311b386` in the view host (generated from `mapCollectFilled32T`). -/
theorem Gen.mt_Stable_parallel_map_collect_e311b386 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hlibc : Alloc.Libc)
    {D S : Nat} (hc : XHost0.ext (Labels.label End.dispatchLabel) = some (T0Disp.dispC D (XAll D)))
    (hS : S + 88 ≤ End.poolStackBytes) {ro : MachineData → List (BitVec 64 × Nat)}
    {R : MachineData → Nat → DataMem → BitVec 64 → Prop}
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < 32, d'.get? (a + BitVec.ofNat 64 j) = d.get?
        (a + BitVec.ofNat 64 j)) → R m i d a → R m i d' a) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_map_collect_e311b386.offset)
      (MCPreTW W S 32 8 task ro Filled32.Pre Filled32.Wt Filled32.Post R D) (MCPostL 32 8 48 (D + S) R) :=
  MCW.specTW h (X86.Code.F.Stable_parallel_map_collect_e311b386.placed h) hlibc.fsKept ok hc
    (Spec.at_entry (X86.Code.F.New_call_2d27f094.placed h) X86.Code.F.New_call_2d27f094.entry_at
        (X86.Pilot.filled32Task h))
    (SpecW.at_entry (X86.Code.F.New_call_2d27f094.placed h) X86.Code.F.New_call_2d27f094.entry_at
        (X86.Pilot.ProgramW.filled32TaskW h))
    (by
      have e := (X86.Code.F.New_call_2d27f094.placed h).label X86.Code.F.New_call_2d27f094.entry_at
      rw [Nat.add_zero] at e
      exact (congrArg PoolEnd.TaskEntry e).mpr (T0TaskEntries.taskEntry_2d27f094 h))
    hS (ins := _) rfl (by decide) hR (fun _ ↦ hlibc.mallocOk)
    (fun hw ↦ by
      first
        | exact absurd hw (by decide)
        | exact (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h)
            X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
          (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocOk hlibc.posixMemalignOk)))
    (fun _ ↦ hlibc.posixMemalignOk)

open X86.Auto X86.Auto.MCFilled X86.Pilot.CompMT in
/-- `Stable_parallel_map_collect_844c19b4` in the view host (generated from `mapCollectFilledT`). -/
theorem Gen.mt_Stable_parallel_map_collect_844c19b4 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hlibc : Alloc.Libc)
    {D S : Nat} (hc : XHost0.ext (Labels.label End.dispatchLabel) = some (T0Disp.dispC D (XAll D)))
    (hS : S + 88 ≤ End.poolStackBytes) {ro : MachineData → List (BitVec 64 × Nat)}
    {R : MachineData → Nat → DataMem → BitVec 64 → Prop}
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < 8, d'.get? (a + BitVec.ofNat 64 j) = d.get?
        (a + BitVec.ofNat 64 j)) → R m i d a → R m i d' a) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_map_collect_844c19b4.offset)
      (MCPreTW W S 8 8 task ro Filled.Pre Filled.Wt Filled.Post R D) (MCPostL 8 8 48 (D + S) R) :=
  MCW.specTW h (X86.Code.F.Stable_parallel_map_collect_844c19b4.placed h) hlibc.fsKept ok hc
    (Spec.at_entry (X86.Code.F.New_call_02b4ebba.placed h) X86.Code.F.New_call_02b4ebba.entry_at
        (X86.Pilot.filledTask h))
    (SpecW.at_entry (X86.Code.F.New_call_02b4ebba.placed h) X86.Code.F.New_call_02b4ebba.entry_at
        (X86.Pilot.ProgramW.filledTaskW h))
    (by
      have e := (X86.Code.F.New_call_02b4ebba.placed h).label X86.Code.F.New_call_02b4ebba.entry_at
      rw [Nat.add_zero] at e
      exact (congrArg PoolEnd.TaskEntry e).mpr (T0TaskEntries.taskEntry_02b4ebba h))
    hS (ins := _) rfl (by decide) hR (fun _ ↦ hlibc.mallocOk)
    (fun hw ↦ by
      first
        | exact absurd hw (by decide)
        | exact (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h)
            X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
          (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocOk hlibc.posixMemalignOk)))
    (fun _ ↦ hlibc.posixMemalignOk)

open X86.Auto X86.Auto.MCTranspose X86.Pilot.CompMT in
/-- `Stable_parallel_map_collect_1265f026` in the view host (generated from `mapCollectTransposeT`). -/
theorem Gen.mt_Stable_parallel_map_collect_1265f026 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hlibc : Alloc.Libc)
    {D S : Nat} (hc : XHost0.ext (Labels.label End.dispatchLabel) = some (T0Disp.dispC D (XAll D)))
    (hS : S + 88 ≤ End.poolStackBytes) {ro : MachineData → List (BitVec 64 × Nat)}
    {R : MachineData → Nat → DataMem → BitVec 64 → Prop}
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < 128, d'.get? (a + BitVec.ofNat 64 j) = d.get?
        (a + BitVec.ofNat 64 j)) → R m i d a → R m i d' a) :
    Spec (Host.addrOf X86.Code.F.Stable_parallel_map_collect_1265f026.offset)
      (MCPreTW W S 128 40 task ro NC32.Pre NC32.Wt NC32.Post R D) (MCPostL 128 8 80 (D + S) R) :=
  MCW.specTW h (X86.Code.F.Stable_parallel_map_collect_1265f026.placed h) hlibc.fsKept ok hc
    (Spec.at_entry (X86.Code.F.New_call_fc11af1c.placed h) X86.Code.F.New_call_fc11af1c.entry_at
        (X86.Pilot.newCall32 h))
    (SpecW.at_entry (X86.Code.F.New_call_fc11af1c.placed h) X86.Code.F.New_call_fc11af1c.entry_at
        (X86.Pilot.ProgramW.newCall32W h))
    (by
      have e := (X86.Code.F.New_call_fc11af1c.placed h).label X86.Code.F.New_call_fc11af1c.entry_at
      rw [Nat.add_zero] at e
      exact (congrArg PoolEnd.TaskEntry e).mpr (T0TaskEntries.taskEntry_fc11af1c h))
    hS (ins := _) rfl (by decide) hR (fun _ ↦ hlibc.mallocOk)
    (fun hw ↦ by
      first
        | exact absurd hw (by decide)
        | exact (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h)
            X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
          (RustAllocNN.spec (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) hlibc.mallocOk hlibc.posixMemalignOk)))
    (fun _ ↦ hlibc.posixMemalignOk)

end

end X86.Pilot
