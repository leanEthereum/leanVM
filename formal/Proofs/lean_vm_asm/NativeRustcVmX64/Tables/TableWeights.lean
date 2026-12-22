module

public import NativeRustcVmX64.Tables.TableWeights.Ends
public import NativeRustcVmX64.Tables.TableWeights.Turn

namespace NativeRustcVmX64.Tables.TableWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TableWeights

public section

variable [Host] {k : Nat}

/-- The placed cubic `table_weights` initializes six weights, updates them one coordinate at a
 time through the pointer ABI of `EW::mul`, then copies the 144 result bytes to the caller. -/
theorem table_weights_spec (hp : Placed code k)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hmemcpy : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost) :
    Spec (Kraken.Labels.label! entryLabel) TableWeightsPre TableWeightsPost := by
  intro m hpre
  rw [hp.label entry_at]
  refine Eventually.bind (entry_step hp hpre) fun s h ↦ ?_
  rcases h with ⟨hpc, hI⟩ | ⟨hpc, hF⟩
  · refine Sym.loop (fun fuel t ↦ t.pc = Host.addrOf (k + b10Offset) ∧
      ∃ c, n m - c = fuel ∧ It m c t.data) (fun fuel t ⟨ht, c, hc, h⟩ ↦ ?_)
      ⟨hpc, 0, rfl, hI⟩
    refine Eventually.bind (turn hp hmul hpre ht h) fun u h' ↦ ?_
    rcases h' with ⟨hu, hI'⟩ | ⟨hu, hF'⟩
    · exact .done _ (Or.inr ⟨n m - (c + 1), by have := hI'.lt; omega, hu, c + 1, rfl, hI'⟩)
    · exact Eventually.mono (exit_step hp hpre hmemcpy hu hF') fun _ h ↦ Or.inl h
  · exact exit_step hp hpre hmemcpy hpc hF

end
end NativeRustcVmX64.Tables.TableWeights
