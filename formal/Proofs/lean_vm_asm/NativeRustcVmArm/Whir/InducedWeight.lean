module

public import NativeRustcVmArm.Whir.InducedWeight.Start

/-! The placed cubic induced-weight evaluator: for each query it starts the product at the
next power of λ, multiplies by `1 + (1 ⊕ What_i)·r_i` over the common prefix, and adds the result. -/

namespace NativeRustcVmArm.Whir.InducedWeight

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.InducedWeight

public section

variable [Host] {k : Nat}

/-- `induced_weight` on the deployed subspace-table depth, with its exact output and frame. -/
theorem inducedWeight_spec (hp : Placed code k)
    (htab : Spec (Kraken.label! NativeRustcVmArm.Vm.SubspaceTable.entryLabel) SubspaceTablePre SubspaceTablePost)
    (hmemcpy : Spec (Kraken.label! NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hsat : Spec (Kraken.label! NativeRustcVmArm.Vm.SubspaceAtTable.entryLabel) SubspaceAtTablePre SubspaceAtTablePost)
    (hkmul : Spec (Kraken.label! NativeRustcVmArm.Vm.Kmul.entryLabel) KmulPre KmulPost)
    (hmul : Spec (Kraken.label! NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Kraken.label! NativeRustcVmArm.Vm.InducedWeight.entryLabel) InducedWeightPre InducedWeightPost := by
  intro m hpre
  rw [show Kraken.Labels.label! NativeRustcVmArm.Vm.InducedWeight.entryLabel = Host.addrOf (k + b0Offset) from hp.label entry_at]
  refine entry_a hp htab hmemcpy hpre fun s hpc he ↦ (start hp hpre hpc he).bind fun s₁ h₁ ↦ ?_
  rcases h₁ with ⟨pc, hd⟩ | ⟨pc, ho⟩
  · exact finish hp hpre pc hd
  · have hloop := Sym.loop (tr := step1 Host.exe)
      (Q := fun s ↦ s.pc = Host.addrOf (k + b17Offset) ∧ Done m s.data)
      (fun n s ↦ ∃ j, n = count m - j ∧ s.pc = Host.addrOf (k + b7Offset) ∧ Outer m s.data j)
      (fun n s ⟨j, hn, hpc, hI⟩ ↦ by
        refine (outer_product hp hsat hkmul hmul hpre hpc hI).bind fun s' ⟨pc', hA⟩ ↦ ?_
        refine (sum_step hp hmul hpre pc' hA).mono fun s'' h ↦ ?_
        rcases h with h | ⟨pc'', hI'⟩
        · exact .inl h
        · exact .inr ⟨count m - (j + 1), by have := hI'.hj; omega, j + 1, rfl, pc'', hI'⟩)
      (n := count m) (s := s₁) ⟨0, by omega, pc, ho⟩
    exact hloop.bind fun s₂ ⟨pc₂, hd⟩ ↦ finish hp hpre pc₂ hd

end
end NativeRustcVmArm.Whir.InducedWeight
