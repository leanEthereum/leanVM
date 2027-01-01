module

public import Bridge.NativeRustcVmArm.Code.Vm.Memset.Names
public import Bridge.NativeRustcVmArm.Code.Vm.PlacementsOf.Names
public import Bridge.NativeRustcVmArm.Code.Vm.StackOffsets.Names
public import NativeRustcVmArm.Layout.PlacementsOf.Loop4

/-!
# `placements_of` on AArch64

**`placementsOf_spec`**: rustc's `placements_of(out, kappas, placements)`, placed anywhere in the
program, meets `PlacementsOfPre`/`PlacementsOfPost` given `memset`'s and `stack_offsets`'
contracts. The prologue zeroes `block_cols` and `block_sizes` (`entry`); the first loop gathers the
stacked columns and their sizes (`loop1`); `stack_offsets` places them (`mid`); the second loop
writes their offsets into `offsets` (`loop2`); the third writes every column's placement
(`loop3`, `turn3`); the fourth sums the stacked sizes (`to4`, `loop4`); `b25` to `b27` store
`Some((max(16, total_log), lanes))` at `out`, the lanes the sum rounded up to a lane of
`2^(stack_log - 6)` words (`finish`). Column by column the placements are the model's
(`NativeVm.Math.Layout.placementsOf_spec`, `plF`), the lanes the model's (`placementsOf_lanes`).
-/

namespace NativeRustcVmArm.Layout.PlacementsOf

open LeanVM (log2Ceil)
open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.PlacementsOf
open NativeVm.Model NativeRustcVm.Layout LeanVM.Protocol.Verifier NativeVm.Math.Layout
open NativeRustcVm (WordAt WordsAt wordOf addr_add_add addr_add_zero toNat_add_ofNat)

public section

variable [Host] {k : Nat}

/-- **The third loop**, from `.L13` at column `c` to `.L15` with every placement written. -/
theorem loop3 (hp : Placed code k) {m0 : MachineData} (hF : Facts m0) {c : Nat} (hc : c < lit% columnCountW)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.PlacementsOf.b18Offset)) (hI : I3 m0 c st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.PlacementsOf.b20Offset) ∧
      I3 m0 lit% columnCountW s.data) st := by
  refine Sym.loop (fun n s ↦ ∃ c, c < lit% columnCountW ∧ lit% columnCountW - c = n ∧ s.pc =
    Host.addrOf (k + NativeRustcVmArm.Vm.PlacementsOf.b18Offset) ∧
      I3 m0 c s.data) (fun n s ⟨c, hc, hn, hpc, hI⟩ ↦ ?_) ⟨c, hc, rfl, hpc, hI⟩
  refine Eventually.mono (turn3 hp hF hc hpc hI) fun s h ↦ ?_
  rcases h with ⟨hlt, hpc', hI'⟩ | ⟨_, hpc', hI'⟩
  · exact Or.inr ⟨lit% columnCountW - (c + 1), by omega, c + 1, hlt, rfl, hpc', hI'⟩
  · exact Or.inl ⟨hpc', hI'⟩

/-- **`placements_of` meets its contract.** -/
theorem placementsOf_spec (hp : Placed code k)
    (hms : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hso : Spec (Labels.label NativeRustcVmArm.Vm.StackOffsets.entryLabel) StackOffsetsPre StackOffsetsPost) :
    Spec (Labels.label NativeRustcVmArm.Vm.PlacementsOf.entryLabel) PlacementsOfPre PlacementsOfPost := by
  intro m0 hpre
  have hF := Facts.of_pre hpre
  rw [show Labels.label NativeRustcVmArm.Vm.PlacementsOf.entryLabel = Host.addrOf k from hp.label (j := NativeRustcVmArm.Vm.PlacementsOf.entryOffset) NativeRustcVmArm.Vm.PlacementsOf.entry_at]
  refine Eventually.bind (entry hp hms hF) fun s1 ⟨hpc1, hI1⟩ ↦ ?_
  refine Eventually.bind (loop1 hp hF (by decide) hpc1 hI1) fun s2 ⟨hpc2, hI2⟩ ↦ ?_
  refine Eventually.bind (mid hp hms hso hF hpc2 hI2) fun s3 ⟨hpc3, hI3⟩ ↦ ?_
  refine Eventually.bind (loop2 hp hF (by decide) hpc3 hI3) fun s4 ⟨hpc4, hI4⟩ ↦ ?_
  refine Eventually.bind (to3 hp hpc4 hI4) fun s5 ⟨hpc5, hI5⟩ ↦ ?_
  refine Eventually.bind (loop3 hp hF (by decide) hpc5 hI5) fun s6 ⟨hpc6, hI6⟩ ↦ ?_
  refine Eventually.bind (to4 hp hpc6 hI6) fun s7 ⟨hpc7, hI7⟩ ↦ ?_
  refine Eventually.bind (loop4 hp hF hpc7 hI7) fun s8 ⟨hpc8, hI8⟩ ↦ ?_
  exact finish hp hF hpc8 hI8

end

end NativeRustcVmArm.Layout.PlacementsOf
