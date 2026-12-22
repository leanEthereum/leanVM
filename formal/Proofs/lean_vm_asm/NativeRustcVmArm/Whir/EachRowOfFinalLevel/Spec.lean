module

public import NativeRustcVmArm.Whir.EachRowOfFinalLevel.Entry
public import NativeRustcVmArm.Whir.EachRowOfFinalLevel.IterB
public import NativeRustcVmArm.Whir.EachRowOfFinalLevel.Iter

namespace NativeRustcVmArm.Whir.EachRowOfFinalLevel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.EachRowOfFinalLevel NativeVm.Model
open NativeRustcVm (Region)
open EachRow (frameMatch frameWf)

public section

variable [Host] {k : Nat} {m d : MachineData} {a : Region} {q : BitVec 64}
variable {rows : RowsW} {mu j : Nat}

private abbrev passes (m : MachineData) (rows : RowsW) (mu : Nat) :=
  (qs m).all (EachRow.leafOk (idx m) mu (al m) (coeffs m) rows)

private theorem exit (hp : Placed code k) (pre : EachRowFinalPre a q rows mu m) (hf : Fr m d)
    (hr : (d.regs.X20.toBitVec == 0#64) = passes m rows mu) :
    Eventually (step1 Host.exe) (Done m rows mu) ⟨d, Host.addrOf (k + b13Offset)⟩ := by
  have hwf := frameWf hf pre.1.1 stackFrame
  have hm := frameMatch hf pre.1.1 stackFrame rfl
  refine exec_then (b13_in_code.trans hp.1 (by decide)) run_b13 hwf hm fun s hm' pc ↦ .done _ ?_
  have he : restores slots frameBytes (after b13 frameS) = true := by decide +kernel
  obtain ⟨hsave, hret⟩ := hf.ret hm' hwf (by simp [slots]) ((after_eq run_b13) ▸ he)
  have hd : s.data.dmem = d.dmem := hm'.dmem_eq hwf rfl
  have h0 := hm'.regs .X0 _ rfl
  sym_simp at h0
  change s.data.regs.X0.toBitVec = (if !(d.regs.X20.toBitVec == 0#64) then 0#64 else 1#64) at h0
  rw [hr] at h0
  refine ⟨pc.trans (by simp only [retOf, hret]), ?_, ?_, hsave⟩
  · have hout : s.data.regs.X0 = okWord (passes m rows mu) := by
      apply UInt64.toBitVec_inj.mp
      rw [h0]
      cases passes m rows mu <;> rfl
    exact hout.trans (congrArg okWord
      (EachRow.eachRowFinal_eq (idx m) mu (al m) (coeffs m) (qs m) rows)).symm
  · intro p hp
    rw [hd]
    exact hf.same p hp

private theorem iter (hp : Placed code k) (pre : EachRowFinalPre a q rows mu m)
    (hlanes : Spec (Kraken.label! NativeRustcVmArm.Vm.LanesOf.entryLabel) LanesOfPre LanesOfPost)
    (hfold : Spec (Kraken.label! NativeRustcVmArm.Vm.FoldRow.entryLabel) FoldRowPre FoldRowPost)
    (hsat : Spec (Kraken.label! NativeRustcVmArm.Vm.SubspaceAtTable.entryLabel) SubspaceAtTablePre SubspaceAtTablePost)
    (hnov : Spec (Kraken.label! NativeRustcVmArm.Vm.NovelEval.entryLabel) NovelEvalPre NovelEvalPost)
    (hleaf : Spec (Kraken.label! NativeRustcVmArm.Vm.RowsLeaf.entryLabel) (RowsLeafPre a q rows) (RowsLeafPost rows))
    (h : Inv m rows mu j d)
    (more : ∀ d', j < n m → Inv m rows mu (j + 1) d' →
      Eventually (step1 Host.exe) (Done m rows mu) ⟨d', Host.addrOf (k + b2Offset)⟩) :
    Eventually (step1 Host.exe) (Done m rows mu) ⟨d, Host.addrOf (k + b2Offset)⟩ := by
  refine exec_then (b2_in_code.trans hp.1 (by decide)) run_b2 (Env.wf_nil d) (match_nil d)
    fun s hm pc ↦ ?_
  have hf := h.fr.of_regs (match_nil d) hm (Env.wf_nil d) rfl (by decide +kernel) rfl
  have hd : s.data.dmem = d.dmem := hm.dmem_eq (Env.wf_nil d) rfl
  have hR : s.data.regs.X20.toBitVec = remain m j := (hm.regs .X20 (.reg .X8) rfl).trans h.rem
  simp only [PcOk] at pc
  sym_simp at pc
  change s.pc = (if d.regs.X8.toBitVec == 0#64 then Kraken.Labels.label! label_7 else
    Host.addrOf (k + b2Offset + b2.length)) at pc
  rw [h.rem, remZero pre h.bound] at pc
  by_cases hj : j = n m
  · have hb : s.pc = Kraken.Labels.label! label_7 := by simpa [hj] using pc
    have hpass : passes m rows mu = true := EachRow.all_of (by rw [query_size, ← hj]) h.passed
    exact atPC (hb.trans (hp.label label_7_at)) (exit hp pre hf (by rw [hR, remZero pre h.bound, hpass]; simp [hj]))
  · have hj' : j < n m := by have := h.bound; omega
    have jq : j < (qs m).size := by simpa using hj'
    have hb' : k + b2Offset + b2.length = k + b3Offset := by rw [Nat.add_assoc]; rfl
    have hb : s.pc = Host.addrOf (k + b3Offset) := by simpa [hj, hb'] using pc
    have hs : Stable m s.data := ⟨hf, fun i hi ↦ by rw [hd]; exact h.spill i hi,
      (hm.regs .X27 (.reg .X27) rfl).trans h.tab, (hm.regs .X26 (.reg .X26) rfl).trans h.coeff,
      (UInt64.toBitVec_inj.mp (hm.regs .X25 (.reg .X25) rfl)).trans h.len,
      (UInt64.toBitVec_inj.mp (hm.regs .X19 (.reg .X19) rfl)).trans h.eight,
      (hm.regs .X29 (.reg .X29) rfl).trans h.what⟩
    have bad : ∀ d', Live m j (qs m)[j] d' →
        EachRow.leafOk (idx m) mu (al m) (coeffs m) rows (qs m)[j] = false →
        Eventually (step1 Host.exe) (Done m rows mu) ⟨d', Host.addrOf (k + b13Offset)⟩ := by
      intro d' hf he
      have hfail : passes m rows mu = false := EachRow.all_false jq he
      exact exit hp pre hf.fr (by rw [hf.rem, remZero pre h.bound, hfail]; simp [hj])
    refine atPC hb (leafStep hp pre hleaf hs jq ((hm.regs .X22 (.reg .X22) rfl).trans h.src) hR ?_ ?_)
    · intro d' hf hno
      exact bad _ hf (by simp [EachRow.leafOk, hno])
    · intro d' ws hf hleaf' hwidth hsize hw
      refine lanesStep hp pre hlanes hfold hf hwidth hsize hw fun d' hf hfold' ↦ ?_
      refine residualStep hp pre hsat hnov hf hfold' fun d' hf hv hc ↦ ?_
      have check : EachRow.leafOk (idx m) mu (al m) (coeffs m) rows (qs m)[j] =
          (foldRow (lanesOf (idx m) ws) (al m) == eval m mu (qs m)[j]) := by
        simp [EachRow.leafOk, hleaf', EachRow.rowOk]
      refine compareRow hp pre hf hv hc hj' (fun d' hf he ↦ bad _ hf (check.trans he)) ?_
      intro d' hf hr he
      refine more _ hj' ⟨hf.toStable, hf.nextQ, hr, by omega, ?_⟩
      intro i hi hij
      by_cases hl : i < j
      · exact h.passed i hi hl
      · have : i = j := by omega
        subst i
        exact check.trans he

/-- The final iterator checks each authenticated row against the residual at that query,
returns failure on a missing or mismatched row, and writes only its stack. -/
theorem eachRowFinal_spec (hp : Placed code k)
    (hmemset : Spec (Kraken.label! NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hlanes : Spec (Kraken.label! NativeRustcVmArm.Vm.LanesOf.entryLabel) LanesOfPre LanesOfPost)
    (hfold : Spec (Kraken.label! NativeRustcVmArm.Vm.FoldRow.entryLabel) FoldRowPre FoldRowPost)
    (hsat : Spec (Kraken.label! NativeRustcVmArm.Vm.SubspaceAtTable.entryLabel) SubspaceAtTablePre SubspaceAtTablePost)
    (hnov : Spec (Kraken.label! NativeRustcVmArm.Vm.NovelEval.entryLabel) NovelEvalPre NovelEvalPost)
    (a : Region) (q : BitVec 64) (rows : RowsW) (mu : Nat)
    (hleaf : Spec (Kraken.label! NativeRustcVmArm.Vm.RowsLeaf.entryLabel) (RowsLeafPre a q rows) (RowsLeafPost rows)) :
    Spec (Kraken.label! NativeRustcVmArm.Vm.EachRowOfFinalLevel.entryLabel) (EachRowFinalPre a q rows mu)
      (EachRowFinalPost rows mu) := by
  intro m pre
  rw [show Kraken.Labels.label! NativeRustcVmArm.Vm.EachRowOfFinalLevel.entryLabel = Host.addrOf (k + b0Offset) from
    hp.label NativeRustcVmArm.Vm.EachRowOfFinalLevel.entry_at]
  refine entry hp pre hmemset ?_
  have loop : ∀ l j d, n m - j = l → Inv m rows mu j d →
      Eventually (step1 Host.exe) (Done m rows mu) ⟨d, Host.addrOf (k + b2Offset)⟩ := by
    intro l
    induction l using Nat.strongRecOn with
    | ind l ih =>
      intro j d hl h
      exact iter hp pre hlanes hfold hsat hnov hleaf h fun d' hj h' ↦
        ih (n m - (j + 1)) (by omega) (j + 1) d' rfl h'
  exact fun d h ↦ loop _ 0 d rfl h

end

end NativeRustcVmArm.Whir.EachRowOfFinalLevel
