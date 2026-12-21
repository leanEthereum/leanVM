module

public import Bridge.NativeRustcVmArm.Code.Vm.Kinv.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Kmul.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Memcpy.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Memset.Names
public import Bridge.NativeRustcVmArm.Code.Vm.SubspaceTable.Names
public import NativeRustcVmArm.Whir.SubspaceTable.Entry
public import NativeRustcVmArm.Whir.SubspaceTable.Start
public import NativeRustcVmArm.Whir.SubspaceTable.Finish

/-!
# `subspace_table`

The specialized builder initializes the layer to `2^(i+1)` for `i < μ`, then
squares and shifts each remaining layer entry by the last root and appends the next
root with its inverse. The call-site bound `μ ≤ 30` ensures the table fits.
-/

namespace NativeRustcVmArm.Whir.SubspaceTable

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.SubspaceTable NativeVm.Model
open NativeRustcVm.Whir NativeRustcArm

public section

variable [Host] {k : Nat}

/-- **The turns**, from `OInv 0`. -/
theorem turns (hp : Placed code k) (hkmul : Spec (Kraken.label! NativeRustcVmArm.Vm.Kmul.entryLabel) KmulPre KmulPost)
    (hksq : Spec (Kraken.label! NativeRustcVmArm.Vm.FieldKsquare.entryLabel) KsquarePre KsquarePost)
    (hkinv : Spec (Kraken.label! NativeRustcVmArm.Vm.Kinv.entryLabel) KinvPre KinvPost)
    (hmemcpy : Spec (Kraken.label! NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {m0 : MachineData} (hpre : SubspaceTablePre m0) {st : MachineData} (hO : OInv m0 0 st) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = retOf m0 ∧ SubspaceTablePost m0 s.data)
      ⟨st, Host.addrOf (k + NativeRustcVmArm.Vm.SubspaceTable.b12Offset)⟩ := by
  have hloop := Sym.loop (tr := step1 Host.exe)
    (Q := fun s ↦ Done m0 s.data ∧ s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.SubspaceTable.b18Offset))
    (fun n s ↦ ∃ t, n = muOf m0 - t ∧ s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.SubspaceTable.b12Offset) ∧ OInv m0 t s.data)
    (fun n s ⟨t, hn, hpc, hO⟩ ↦ by
      obtain ⟨d, pc⟩ := s
      simp only at hpc
      subst hpc
      refine (outer_step hp hkmul hksq hkinv hpre.1 hO).mono fun s' h ↦ ?_
      rcases h with ⟨hO', hpc', hlt⟩ | h
      · exact .inr ⟨muOf m0 - (t + 1), by omega, t + 1, rfl, hpc', hO'⟩
      · exact .inl h)
    (n := muOf m0 - 0) (s := ⟨st, Host.addrOf (k + NativeRustcVmArm.Vm.SubspaceTable.b12Offset)⟩) ⟨0, rfl, rfl, hO⟩
  refine hloop.bind fun s h ↦ ?_
  obtain ⟨d, pc⟩ := s
  obtain ⟨hD, hpc⟩ := h
  simp only at hpc
  subst hpc
  exact finish_done hp hmemcpy hpre hD

/-- **`subspace_table`'s contract.** -/
theorem subspaceTable_spec (hp : Placed code k)
    (hkmul : Spec (Kraken.label! NativeRustcVmArm.Vm.Kmul.entryLabel) KmulPre KmulPost)
    (hksq : Spec (Kraken.label! NativeRustcVmArm.Vm.FieldKsquare.entryLabel) KsquarePre KsquarePost)
    (hkinv : Spec (Kraken.label! NativeRustcVmArm.Vm.Kinv.entryLabel) KinvPre KinvPost)
    (hmemset : Spec (Kraken.label! NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hmemcpy : Spec (Kraken.label! NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost) :
    Spec (Kraken.label! NativeRustcVmArm.Vm.SubspaceTable.entryLabel) SubspaceTablePre SubspaceTablePost := by
  intro m0 hpre
  rw [show Kraken.Labels.label! NativeRustcVmArm.Vm.SubspaceTable.entryLabel = Host.addrOf (k + NativeRustcVmArm.Vm.SubspaceTable.b0Offset) from hp.label NativeRustcVmArm.Vm.SubspaceTable.entry_at]
  refine (entry hp hmemset hpre).bind fun ⟨d, pc⟩ ⟨hI, hpc⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine (start hp hkinv hpre.1 hI).bind fun ⟨d', pc'⟩ h ↦ ?_
  rcases h with ⟨hO, hpc'⟩ | ⟨hD, hpc'⟩
  · simp only at hpc'
    subst hpc'
    exact turns hp hkmul hksq hkinv hmemcpy hpre hO
  · simp only at hpc'
    subst hpc'
    exact finish_done hp hmemcpy hpre hD

end

end NativeRustcVmArm.Whir.SubspaceTable

