module

public import NativeRustcVmX64.Program.Evaluate.Loop

/-!
# `Program::evaluate` on x86-64

**`programEvaluate_spec`**: rustc's `Program::evaluate(&self, point, low, scaled)`, placed anywhere
in the program, given the contracts of `eq_kernel_scaled`, `eq_eval_fn`, `block_value` and
`EW::mul`, stores at `out` the model's `evaluate` of the program at the point
(`NativeVm.Model.Program.evaluate`). The checks of the point's length and the words' count, the
low weights into `low` (`start5`); the blocks' loop, a block at a time (`iterA`, `iterB`), by
induction on the blocks left (`loop`); the check of the cursor at the words' end and the result
(`tail10`).
-/

namespace NativeRustcVmX64.Program.Evaluate

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Ring NativeVm.Model
open NativeRustcVm.Program.Evaluate
open NativeRustcVmX64.Vm.ProgramEvaluate
open NativeRustcVm (wordOf WordAt)

public section

variable {m0 : MachineData} [Host] {k : Nat}

/-- **After the last block** (`b10`): the cursor at the words' end, the result; else `none`. -/
theorem tail10 (hp : Placed code k) (h : P m0) {acc : EW × Nat} (hacc : acc.2 ≤ wN m0)
    (hres : resE m0 = rest (prg m0) (lowW m0) (hpt m0) (2 ^ hN m0) acc) {st : MachineState}
    (hat : At m0 224 NE k b10Offset (rsE m0) wr t5 (vv m0 (s5 m0 (2 ^ hN m0) acc)) (IM m0 acc) st) :
    Eventually (step1 Host.exe) (Goal m0) st := by
  have hL := lay h
  have hacc' := acc_lt h hacc
  have hfin : resE m0 = fin (prg m0) acc := by
    have := rest_end (prg m0) (lowW m0) (hpt m0) acc
    rw [hpt_size] at this
    rw [hres, this]
  have h10 := hat.relay sw_t5_t10 rfl (fun _ _ ↦ al_ok) (fun _ h ↦ h)
  refine (jcond hp hL b10_in_code (by simp [b10]) b10_next
    (by exact hp.label NativeRustcVmX64.Vm.ProgramEvaluate.label_5_at) f_b10
    (vals' := vv m0 (s5 m0 (2 ^ hN m0) acc)) (I' := fun _ ↦ True)
    (b := decide ¬(acc.2 = wN m0)) (fun m _ hI ↦ ?_) (fun _ _ _ _ ↦ by wl) rfl rfl rfl
    (fun _ _ ↦ al_ok) rfl (fun _ _ _ _ _ ↦ trivial) h10).bind fun st1 h1 ↦ ?_
  · simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, envS_vars, vv]
    rw [load_frame hI.2]
    have key : (acc.2.toUInt64.toBitVec == reg m0 .rdx) = decide (acc.2 = wN m0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj,
        UInt64.toNat_toBitVec, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hacc']
    rw [key]
    simp
  by_cases hend : acc.2 = wN m0
  · simp only [show (decide ¬acc.2 = wN m0) = false by simpa using hend, Bool.false_eq_true,
      ↓reduceIte] at h1
    refine done11 hp h ⟨h1.1, h1.2.1, ?_⟩
    rw [hfin]
    unfold fin
    rw [prg_size]
    simp only [hend, ↓reduceIte, s5]
    rfl
  · simp only [show (decide ¬acc.2 = wN m0) = true by simpa using hend, ↓reduceIte] at h1
    have h1' := h1.relay sw_t10_t13 rfl (fun _ _ ↦ al_ok) (fun _ h ↦ h)
    refine fail13 hp h ⟨h1'.1, h1'.2.1, ?_⟩
    rw [hfin]
    unfold fin
    rw [prg_size]
    simp [hend]

/-- **The blocks' loop**, from block `b`. -/
theorem loop (hp : Placed code k) (h : P m0)
    (hef : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EqEvalFnOfProgramEvaluate.entryLabel)
      EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost)
    (hbv : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.ProgramBlockValue.entryLabel)
      ProgramBlockValuePre ProgramBlockValuePost)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (h64 : pN m0 < 64) :
    ∀ n b (acc : EW × Nat) (st : MachineState), 2 ^ hN m0 - b = n → b < 2 ^ hN m0 →
      acc.2 ≤ wN m0 → resE m0 = rest (prg m0) (lowW m0) (hpt m0) b acc →
      At m0 224 NE k b5Offset (rsE m0) wr t5 (vv m0 (s5 m0 b acc)) (IM m0 acc) st →
      Eventually (step1 Host.exe) (Goal m0) st := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b acc st hn hb hacc hres hat
    refine (iterA hp h hef hbv h64 hb hacc hat).bind fun st1 h1 ↦ ?_
    refine (iterB hp h hmul h64 hb hres h1).bind fun st2 h2 ↦ ?_
    rcases h2 with g | ⟨acc', hacc', hres', h2⟩
    · exact .done _ g
    by_cases hc : b + 1 < 2 ^ hN m0
    · simp only [hc, ↓reduceIte] at h2
      exact ih _ (by omega) (b + 1) acc' st2 rfl hc hacc' hres' h2
    · simp only [hc, ↓reduceIte] at h2
      have hb1 : b + 1 = 2 ^ hN m0 := by omega
      rw [hb1] at hres' h2
      exact tail10 hp h hacc' hres' h2

/-- **`Program::evaluate` meets its contract.** -/
theorem programEvaluate_spec (hp : Placed code k)
    (hks : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.FieldEqKernelScaled.entryLabel)
      EqKernelScaledPre EqKernelScaledPost)
    (hef : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EqEvalFnOfProgramEvaluate.entryLabel)
      EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost)
    (hbv : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.ProgramBlockValue.entryLabel)
      ProgramBlockValuePre ProgramBlockValuePost)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.ProgramEvaluate.entryLabel) ProgramEvaluatePre
      ProgramEvaluatePost := by
  intro m0 hpre
  have h := P.intro hpre
  rw [show Kraken.Labels.label! NativeRustcVmX64.Vm.ProgramEvaluate.entryLabel =
    Host.addrOf (k + b0Offset) from hp.label NativeRustcVmX64.Vm.ProgramEvaluate.entry_at]
  refine (start5 hp h hks).bind fun st h5 ↦ ?_
  rcases h5 with g | ⟨h64, hat⟩
  · exact .done _ g
  obtain ⟨hpc, hB, hlow, hcur, hacc, hb, hres⟩ := hat
  exact loop hp h hef hbv hmul h64 _ 0 _ st rfl hb hacc hres ⟨hpc, hB, hlow, hcur⟩

end

end NativeRustcVmX64.Program.Evaluate

/--
info: 'NativeRustcVmX64.Program.Evaluate.programEvaluate_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NativeRustcVmX64.Program.Evaluate.programEvaluate_spec
