module

public import NativeRustcVmArm.Layout.PlacementsOf.Store

/-!
# `placements_of`: a turn of the third loop (`b17` to `b19`)

At `.L13` (`I3 c`): `b18` loads column `c`'s virtual byte. A stacked column goes to `.L12`
(`store17`); a virtual one is stored as `none` (`store19`).
-/

namespace NativeRustcVmArm.Layout.PlacementsOf

open LeanVM (log2Ceil)
open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.PlacementsOf
open NativeVm.Model NativeRustcVm.Layout LeanVM.Protocol.Verifier NativeVm.Math.Layout
open NativeRustcVm (WordAt WordsAt wordOf addr_add_add addr_add_zero toNat_add_ofNat)
open NativeRustcVmArm.Arrays (Body calleeRegs inSlots keepsAll restores)
open NativeRustcVm.Layout.PlacementsOf

public section

variable [Host] {k : Nat}

/-- Where a turn of the third loop ends. -/
abbrev Next3 (k : Nat) (m0 : MachineData) (c : Nat) (s : MachineState) : Prop :=
  (c + 1 < lit% columnCountW ∧ s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.PlacementsOf.b18Offset) ∧
    I3 m0 (c + 1) s.data) ∨
    (c + 1 = lit% columnCountW ∧ s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.PlacementsOf.b20Offset) ∧
      I3 m0 lit% columnCountW s.data)

/-- **A turn** of the third loop from `.L13`. -/
theorem turn3 (hp : Placed code k) {m0 : MachineData} (hF : Facts m0) {c : Nat} (hc : c < lit% columnCountW)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.PlacementsOf.b18Offset)) (hI : I3 m0 c st.data) :
    Eventually (step1 Host.exe) (Next3 k m0 c) st := by
  refine byte_step (infix_of b18_in_code (by simp [b18]) hp) run_b18 b18_keep hF hI.body hpc
    .keccakVirtual (by rw [length_virtual]; exact hc) hI.keep.x24 hI.x8 (idxB_eval · .X24 .X8)
    fun st1 hpc1 hb1 hd1 hr1 hl1 _ ↦ ?_
  have hI1 := hI.mono hb1 hd1 (regs_of hr1 _ rfl)
  simp only [PcOk] at hpc1
  sym_simp at hpc1
  rw [hl1, virtual_get hc] at hpc1
  obtain ⟨f1, t1⟩ := Arrays.pc_cond hpc1
  cases ho : virtualF c with
  | true =>
    simp only [ho, ite_true] at f1 t1
    have hpc2 := pc_of (t1 (by decide)) (show k + NativeRustcVmArm.Vm.PlacementsOf.b18Offset + b18.length = k + NativeRustcVmArm.Vm.PlacementsOf.b19Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.PlacementsOf.b18_next])
    exact store19 hp hF hc hpc2 hI1 (plF_virtual ho)
  | false =>
    simp only [ho] at f1 t1
    exact store17 hp hF hc ((f1 (by decide)).trans (hp.label (j := NativeRustcVmArm.Vm.PlacementsOf.b17Offset) NativeRustcVmArm.Vm.PlacementsOf.label_12_at)) hI1 (mem_blockList hc ho) (plF_block ho)

end

end NativeRustcVmArm.Layout.PlacementsOf
