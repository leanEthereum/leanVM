module

public import NativeRustcVmX64.Whir.EachRowOfNextLevel.Mid
public import NativeRustcVmX64.Whir.EachRowOfNextLevel.IterF

/-! The exact v8 continuing WHIR row worker, from entry through the last query. -/

namespace NativeRustcVmX64.Whir.EachRowOfNextLevel

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.EachRowOfNextLevel
open NativeVm.Model NativeRustcVm.Transcript

set_option linter.concreteInstances false

public section

variable [Host] {k : Nat}

/-- The non-final row worker reads authenticated leaves and accumulates their plain folds. -/
theorem eachRowNext_spec (hp : Placed code k)
    (hset : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hlanes : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.LanesOf.entryLabel) LanesOfPre LanesOfPost)
    (hfold : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.FoldRow.entryLabel) FoldRowPre FoldRowPost)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (a : NativeRustcVm.Region) (q : BitVec 64) (rows : RowsW)
    (hleaf : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.RowsLeaf.entryLabel) (RowsLeafPre a q rows) (RowsLeafPost rows)) :
    Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EachRowOfNextLevel.entryLabel) (EachRowNextPre a q rows)
      (EachRowNextPost rows) := by
  intro m0 hpre
  have c := ctx hpre
  rw [hp.label NativeRustcVmX64.Vm.EachRowOfNextLevel.entry_at]
  have loop : ∀ n j d acc, (qsOf m0).size - j = n → Inv rows m0 j d acc →
      Eventually (step1 Host.exe) (Done rows m0) ⟨d, Host.addrOf (k + b3Offset)⟩ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro j d acc hn inv
      refine read_leaf hp c hleaf inv fun d1 ws fr fx regs vals r12 len ls sz run ↦ ?_
      refine fold_leaf hp c hlanes hfold fr fx regs vals r12 len ls sz inv.pos run fun d2 atFold ↦ ?_
      exact accumulate hp c hmul atFold fun d3 inv' ↦
        ih ((qsOf m0).size - (j + 1)) (by have := inv.pos; omega) (j + 1) d3 _ rfl inv'
  exact enter hp c hset fun d fr ls r15 hn vals ↦ closure hp c fr ls r15 hn vals fun d' inv ↦
    loop _ 0 d' (0, 1) rfl inv

end
end NativeRustcVmX64.Whir.EachRowOfNextLevel
