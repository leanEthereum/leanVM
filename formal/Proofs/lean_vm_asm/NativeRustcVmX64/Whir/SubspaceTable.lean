module

public import NativeRustcVmX64.Whir.SubspaceTable.Start
public import NativeRustcVmX64.Whir.SubspaceTable.Finish
public import Bridge.NativeRustcVmX64.Code.Vm.Kinv.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Kmul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Memcpy.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Memset.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SubspaceTable.Names

/-!
# `subspace_table` on x86-64

`subspaceTable_spec` proves the specialized machine routine at its call-site dimension
bound. The entry initializes the layer; the turns square and shift it by the last root,
then push the next root and inverse. Finally the routine copies out the table.
-/

namespace NativeRustcVmX64.Whir.SubspaceTable

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.SubspaceTable NativeVm.Model
open NativeRustcVm.Whir

public section

variable [Host] {k : Nat}

/-- **Turn `t`**: from the turns' head, the next head or the copy. -/
theorem turn (hp : Placed code k) (hkmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Kmul.entryLabel) KmulPre KmulPost)
    (hksq : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.FieldKsquare.entryLabel) KsquarePre KsquarePost)
    (hkinv : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Kinv.entryLabel) KinvPre KinvPost)
    {m0 : MachineData} (hpre : SubspaceTablePre m0) {t : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.SubspaceTable.b12Offset)) (hO : OInv m0 t st.data) :
    Eventually (step1 Host.exe) (fun s ↦ (s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.SubspaceTable.b12Offset) ∧ OInv m0 (t + 1) s.data) ∨
      (s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.SubspaceTable.b18Offset) ∧ Done m0 s.data)) st := by
  refine (head hp hpre hpc hO).bind fun s ⟨hpc1, hI1⟩ ↦ ?_
  have hloop := Sym.loop (tr := step1 Host.exe)
    (Q := fun s ↦ s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.SubspaceTable.b16Offset) ∧ PInv m0 t s.data)
    (fun n s ↦ ∃ j, n = muOf m0 - t - j ∧ s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.SubspaceTable.b13Offset) ∧ IInv m0 t j s.data)
    (fun n s ⟨j, hn, hpc, hI⟩ ↦ by
      have := hI.ht
      refine (inner hp hkmul hksq hpre hpc hI).mono fun s' h ↦ ?_
      rcases h with ⟨hpc', hI'⟩ | h
      · exact .inr ⟨_, by omega, j + 1, rfl, hpc', hI'⟩
      · exact .inl h) (n := muOf m0 - t - 0) ⟨0, rfl, hpc1, hI1⟩
  exact hloop.bind fun s ⟨hpc2, hP⟩ ↦ push hp hkinv hpre hpc2 hP

/-- **The turns**, from `OInv 0`. -/
theorem turns (hp : Placed code k) (hkmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Kmul.entryLabel) KmulPre KmulPost)
    (hksq : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.FieldKsquare.entryLabel) KsquarePre KsquarePost)
    (hkinv : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Kinv.entryLabel) KinvPre KinvPost)
    (hmemcpy : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {m0 : MachineData} (hpre : SubspaceTablePre m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.SubspaceTable.b12Offset)) (hO : OInv m0 0 st.data) :
    Eventually (step1 Host.exe) (Post m0) st := by
  have hloop := Sym.loop (tr := step1 Host.exe)
    (Q := fun s ↦ (s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.SubspaceTable.b18Offset) ∧ Done m0 s.data))
    (fun n s ↦ ∃ t, n = muOf m0 - t ∧ s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.SubspaceTable.b12Offset) ∧ OInv m0 t s.data)
    (fun n s ⟨t, hn, hpc, hO⟩ ↦ by
      have := hO.ht
      refine (turn hp hkmul hksq hkinv hpre hpc hO).mono fun s' h ↦ ?_
      rcases h with ⟨hpc', hO'⟩ | h
      · exact .inr ⟨_, by omega, t + 1, rfl, hpc', hO'⟩
      · exact .inl h) (n := muOf m0 - 0) ⟨0, rfl, hpc, hO⟩
  exact hloop.bind fun s ⟨hpc', hD⟩ ↦ finish_done hp hmemcpy hpre hpc' hD

/-- **`subspace_table` meets its contract.** -/
theorem subspaceTable_spec (hp : Placed code k)
    (hkmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Kmul.entryLabel) KmulPre KmulPost)
    (hksq : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.FieldKsquare.entryLabel) KsquarePre KsquarePost)
    (hkinv : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Kinv.entryLabel) KinvPre KinvPost)
    (hmemset : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hmemcpy : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost) :
    Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.SubspaceTable.entryLabel) (fun m ↦ SubspaceTablePre m ∧ (reg m .rsi).toNat ≤ stackCap) SubspaceTablePost := by
  intro m0 ⟨hpre, hmu⟩
  rw [show Kraken.Labels.label! NativeRustcVmX64.Vm.SubspaceTable.entryLabel = Host.addrOf (k + NativeRustcVmX64.Vm.SubspaceTable.b0Offset) from hp.label NativeRustcVmX64.Vm.SubspaceTable.entry_at]
  refine (entry hp hmemset hpre hmu).bind fun s ⟨hpc, hI⟩ ↦ ?_
  refine (first hp hkinv hpre hpc hI).bind fun s h ↦ ?_
  rcases h with ⟨hpc', hO⟩ | ⟨hpc', hD⟩
  · exact turns hp hkmul hksq hkinv hmemcpy hpre hpc' hO
  · exact finish_done hp hmemcpy hpre hpc' hD

end

end NativeRustcVmX64.Whir.SubspaceTable
