module

import ProverAsm.Heavy
public import ProverAsm.Runtime.Mono
public import ProverX64V3Clmul.Runtime.HoleRt
public import ProverX64V3Clmul.Mle.MleEval.Task.Head
public import ProverX64V3Clmul.Mle.MleEval.Task.PathA
public import ProverX64V3Clmul.Mle.MleEval.Task.PathB
public import ProverX64V3Clmul.Mle.MleEval.Task.PathC

/-!
# `mle_eval`'s contract on any thread (x86-64)

- `task_run`: from `MleEvalTaskPre`, `mle_eval` ends as `TGoal`, for every runtime, from the allocator's
  contracts and the placed code of the functions it runs.
- `mleEvalTask_spec`: `MleEvalTaskSpec`. The hole is left alone (`HoleKept`) because the run is one of
  `holeRt`, the runtime that owns the hole's unmapped bytes and keeps them unmapped: the allocator's
  contracts give theirs for it (`malloc_hole`, `posix_memalign_hole`, `free_hole`).
- `mleEvalTask_spec_placed`: the same from the end statements' runtime contracts (`RuntimeContracts`), at
  `taskStack S0 = 464 + S0` bytes of stack. What stays a hypothesis is the placement of the five functions.
-/

namespace ProverX64V3Clmul.Mle.MleEval.Task

open NativeRustcX64 LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime
  ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime (holeRt withHole not_own_withHole rtPre_withHole live_got_unhole own_withHole
  malloc_hole posix_memalign_hole free_hole)
open ProverX64V3Clmul.Mle.SerialRun
open ProverAsm.Contract.Commit.MleEvalPar (MleEvalTaskPre MleEvalTaskPost MleEvalTaskSpec mleEvalLabel mleEvalRo
  mleEvalTables mem_mleEvalRo)
open ProverX64V3Clmul.Mle.PackedEq (packed_serial_spec)
open ProverX64V3Clmul.Mle.FoldLadder (fold_ladder_spec)


public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {table : List K} {point : List E}
  {m0 m : MachineData}

/-- The regions that are only read are data memory. -/
theorem ro_mapped (h : MleEvalTaskPre rt S σ table point m0) {r : BitVec 64 × Nat}
    (hr : r ∈ mleEvalRo m0 table.length point.length) : Mapped m0.dmem r.1 r.2 := by
  rcases mem_mleEvalRo hr with rfl | rfl | hr
  · exact (areaTable h).1.1
  · intro i hi
    have hi' : i < 24 * point.length := hi
    exact (areaPoint h (by omega)).1.1 i hi
  · obtain ⟨⟨l, bs⟩, ht, rfl⟩ := List.mem_map.mp hr
    exact (tableWord h.2.2.2.2.2.2.2.2.2.2.1 ht).1.1

/-- **The precondition with the hole owned.** -/
theorem pre_withHole (h : MleEvalTaskPre rt S σ table point m0) :
    MleEvalTaskPre (holeRt rt m0.dmem) S (withHole σ m0.dmem) table point m0 := by
  have hro := fun r hr ↦ ro_mapped h (r := r) hr
  obtain ⟨hdf, hal, hrt, htab, hdx, hlen, hpt, hpl, hle, hmo, htabs, ⟨hrs, hpw⟩, hts, hap⟩ := h
  refine ⟨hdf, hal, rtPre_withHole hrt, htab, hdx, hlen, hpt, hpl, hle, hmo, htabs,
    ⟨fun r hr ↦ ⟨(hrs r hr).1, fun i hi ↦ ?_, (hrs r hr).2.2⟩, hpw⟩,
    fun t ht ↦ ⟨(hts t ht).1, fun i hi ↦ ?_, (hts t ht).2.2⟩, hap⟩
  · have hm : Mapped m0.dmem r.1 r.2 := by
      obtain rfl := List.mem_singleton.mp hr
      exact hmo
    exact not_own_withHole (fun _ h ↦ h.2) (hm i hi) ((hrs r hr).2.1 i hi)
  · exact not_own_withHole (fun _ h ↦ h.2) (hro t ht i hi) ((hts t ht).2.1 i hi)

/-- **The return with the hole owned is `mle_eval`'s**, the hole left alone. -/
theorem post_of_hole (h : TRet (holeRt rt m0.dmem) S (withHole σ m0.dmem) table point m0 m) :
    MleEvalTaskPost rt S σ table point m0 m := by
  obtain ⟨_, ⟨-, ⟨σ1, rfl, hi, hn⟩, hl, hso, ho, hg, ht⟩, hlive, hsv, hdf, hval⟩ := h
  have hlg := live_got_unhole hl hg
  have hown : ∀ q, σ1.own q → σ.own q ∨ (m0.dmem.get? q).isNone := fun q hq ↦ by
    rcases ho q (own_withHole.mpr (.inl hq)) with h | h | h
    · exact (own_withHole.mp h).imp_right fun h ↦ h.2
    · exact .inr h
    · exact h.elim
  refine ⟨σ1, ⟨SavedOff.mono (SavedOff.of hsv.regs (hsv.keep.shrink fun q h ↦ (own_withHole.mp h).imp_right fun h hm ↦
      absurd h.2 (KeccakGkr.not_isNone_of_isSome hm))) fun _ h ↦ .inl h, hi, hlg.1, fun q hq ↦ hso q fun h ↦ hq ?_,
      fun q hq ↦ (hown q hq).imp_right .inl, hlg.2, ht⟩,
    hown, hlive, hdf, fun q h1 h2 ↦ hn q ⟨h1, h2⟩, hval⟩
  rcases h with h | (h | h) | h | h
  · exact (own_withHole.mp h).imp_right fun h ↦ .inr (.inr h.2)
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact h.elim
  · exact .inr (.inr (.inr h))

end

section
variable [Host] {rt : Runtime} {S Sc : Nat} {ke kp kl kf kd : Nat}

/-- **A run of `mle_eval` on any thread**, for every runtime with the allocator's contracts. -/
theorem task_run (hpe : Placed Field.MultilinearMleEval.code ke) (hpp : Placed Field.MultilinearPackedEq.code kp)
    (hpl : Placed Field.MultilinearFoldLadder.code kl) (hpf : Placed Field.MultilinearFillEqTable.code kf)
    (hpd : Placed Field.MultilinearFillEqDoubling.code kd) (hmal : MallocSpec rt Sc)
    (hpm : PosixMemalignSpec rt Sc) (hfree : FreeSpec rt Sc) (hS : taskStack Sc ≤ S) {σ : RtState}
    {table : List K} {point : List E} {m0 : MachineData} (hpre : MleEvalTaskPre rt S σ table point m0) :
    Eventually (step1 Host.exe) (TGoal rt S σ table point m0) ⟨m0, Kraken.label! mleEvalLabel⟩ := by
  have hS' := hS
  unfold taskStack at hS'
  have hpre0 := hpre
  obtain ⟨-, hal, hrt, -, hdx, hlen, -, hr8, hle, -⟩ := hpre0
  have hfold := fold_ladder_spec hpl hfree
  exact head_task hpe (geo hrt.1 (by omega)).st hal (by rw [hr8]; exact hle) (by rw [hdx, hlen, hr8])
    (fun _ H h0 ↦ pathA_task hpe (by omega) hpre H h0)
    (fun _ H h1 h2 ↦ pathB_task hpe hmal hfold (by omega) hpre H h1 h2)
    fun _ H h3 ↦ pathC_task hpe (packed_serial_spec hpp hpf hpd hmal hpm hfree) hmal hfold hfree hS hpre H h3

/-- **`mle_eval`'s contract on any thread** (`MleEvalTaskSpec`), from the placed code of the functions it runs and
the allocator's contracts with `Sc` bytes of stack. -/
theorem mleEvalTask_spec (hpe : Placed Field.MultilinearMleEval.code ke)
    (hpp : Placed Field.MultilinearPackedEq.code kp) (hpl : Placed Field.MultilinearFoldLadder.code kl)
    (hpf : Placed Field.MultilinearFillEqTable.code kf) (hpd : Placed Field.MultilinearFillEqDoubling.code kd)
    (hmal : MallocSpec rt Sc) (hpm : PosixMemalignSpec rt Sc) (hfree : FreeSpec rt Sc)
    (hS : taskStack Sc ≤ S) : MleEvalTaskSpec rt S := by
  intro σ table point m0 hpre
  refine (task_run hpe hpp hpl hpf hpd (malloc_hole hmal) (posix_memalign_hole hpm) (free_hole hfree) hS
    (pre_withHole hpre)).mono fun st hst ↦ ?_
  exact hst.imp_left fun h ↦ ⟨h.1, h.2.1, post_of_hole h.2.2⟩

/-- **`mle_eval`'s contract on any thread**, from the placed code and the end statements' runtime contracts. -/
theorem mleEvalTask_spec_placed {S0 Sw : Nat} {tb cell : BitVec 64} {off : Nat}
    (hpe : Placed Field.MultilinearMleEval.code ke) (hpp : Placed Field.MultilinearPackedEq.code kp)
    (hpl : Placed Field.MultilinearFoldLadder.code kl) (hpf : Placed Field.MultilinearFillEqTable.code kf)
    (hpd : Placed Field.MultilinearFillEqDoubling.code kd) (hrt : RuntimeContracts rt S0 Sw tb cell off)
    (hS : taskStack S0 ≤ S) : MleEvalTaskSpec rt S := by
  obtain ⟨-, -, -, -, hmal, -, -, hpm, hfree, -⟩ := contracts_up hrt.1 (Nat.le_refl S0)
  exact mleEvalTask_spec hpe hpp hpl hpf hpd hmal hpm hfree hS

end

end

#guard_axioms ProverX64V3Clmul.Mle.MleEval.Task.mleEvalTask_spec
#guard_axioms ProverX64V3Clmul.Mle.MleEval.Task.mleEvalTask_spec_placed

end ProverX64V3Clmul.Mle.MleEval.Task
