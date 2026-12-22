module

public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.Entry
public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.IterA
public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.IterD

/-! The exact x86-64 final-row iterator implements the authenticated residual check. -/

namespace NativeRustcVmX64.Whir.EachRowOfFinalLevel

open NativeRustcX64 NativeVm.Model NativeRustcVmX64.Vm.EachRowOfFinalLevel
open NativeRustcVm (Region)

set_option linter.concreteInstances false

public section

variable [Host] {k : Nat}

/-- The placed iterator returns the model verdict, with no writes outside its stack. -/
theorem eachRowFinal_spec (hp : Placed code k)
    (hmemset : Spec (Kraken.label! NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hlanes : Spec (Kraken.label! NativeRustcVmX64.Vm.LanesOf.entryLabel) LanesOfPre LanesOfPost)
    (hfold : Spec (Kraken.label! NativeRustcVmX64.Vm.FoldRow.entryLabel) FoldRowPre FoldRowPost)
    (hsat : Spec (Kraken.label! NativeRustcVmX64.Vm.SubspaceAtTable.entryLabel) SubspaceAtTablePre SubspaceAtTablePost)
    (hnov : Spec (Kraken.label! NativeRustcVmX64.Vm.NovelEval.entryLabel) NovelEvalPre NovelEvalPost)
    (a : Region) (q : BitVec 64) (rows : RowsW) (mu : Nat)
    (hleaf : Spec (Kraken.label! NativeRustcVmX64.Vm.RowsLeaf.entryLabel) (RowsLeafPre a q rows) (RowsLeafPost rows)) :
    Spec (Kraken.label! entryLabel) (EachRowFinalPre a q rows mu) (EachRowFinalPost rows mu) := by
  intro m0 hpre
  rw [show Kraken.label! entryLabel = Host.addrOf (k + b0Offset) from hp.label entry_at]
  have loop : ∀ n j m, (qsOf m0).size - j = n → Iter rows mu m0 j m →
      Eventually (step1 Host.exe) (Done rows mu m0) ⟨m, Host.addrOf (k + b2Offset)⟩ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro j m hsz hi
      refine start hpre hp hi fun m1 hf1 low1 h14 h15 hj ↦ ?_
      refine authenticate hpre hp hleaf hf1 low1 h14 h15 hj fun m2 ws hf2 low2 hlf hw hdx h15 hbx h14 ↦ ?_
      have hn : ws.size ≤ 64 := (EachRow.leaf_size hlf).trans_le (pre_rows hpre).width_le
      refine fold_authenticated hpre hp hlanes hfold hf2 low2 hw hn hdx h15 h14 fun m3 hf3 low3 hev h13 ebx h14 ↦ ?_
      refine eval_whats hpre hp hsat hf3 low3 hev h13 (ebx.trans hbx) h14 fun m4 hf4 low4 hv hw ↦ ?_
      refine eval_residual hpre hp hnov hf4 low4 hv hw fun m5 hf5 low5 hv hx ↦ ?_
      exact compare_residual hpre hp hi hj hlf hf5 low5 hv hx fun m6 hi' ↦
        ih ((qsOf m0).size - (j + 1)) (by omega) (j + 1) m6 rfl hi'
  exact entry hp hpre hmemset fun m hi ↦ loop _ 0 m rfl hi

end
end NativeRustcVmX64.Whir.EachRowOfFinalLevel
