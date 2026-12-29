module

public import NativeRustcVmArm.Whir.WhirLevels.Facts

/-! Compose the non-initial rungs. X24 selects the final rung; X27 is the count until rung 6. -/

namespace NativeRustcVmArm.Whir.WhirLevels

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Layout.Ladder
open NativeRustcVmArm.Vm.WhirLevels

@[expose] public section

/-- The three calls made by the dispatcher. -/
structure Callees [Host] : Prop where
  fr : ∀ a s w, Spec (Labels.label NativeRustcVmArm.Vm.FoldRounds.entryLabel)
    (FoldRoundsPre a s w) (FoldRoundsPost a s w)
  nl : ∀ a s level w, Spec (Labels.label NativeRustcVmArm.Vm.NextLevel.entryLabel)
    (NextLevelPre a s level w) (NextLevelPost a s level w)
  fl : ∀ a s level ba b w, Spec (Labels.label NativeRustcVmArm.Vm.FinalLevel.entryLabel)
    (FinalLevelPre a s level ba b w) (FinalLevelPost a s level b w)

end

public section

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {levels : List Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {claim : EW} {m0 : MachineData} {rate : Nat} {k0 : Nat}

/-- A non-initial rung folds, computes its residual size, and tests whether it is last. -/
theorem rung (hp : Placed code k0) (cs : Callees) (c : Ctx a s0 levels ba b claim m0 rate)
    {k jf jw n : Nat} {fs ws : List Directive} {F W : SState} {l : Label}
    (hf : fs.IsInfixAt code jf) (hne : fs ≠ []) (hcz : b2.IsInfixAt code (jf + fs.length))
    (hfr : exec fs (foldS n .X23 .X19) = some (F, .call NativeRustcVmArm.Vm.FoldRounds.entryLabel))
    (hfo : FoldOk k n F = true) (hn : n ≤ 24 * (k + 1))
    (hfw : jf + fs.length + 1 = jw) (hw : ws.IsInfixAt code jw) (hwne : ws ≠ [])
    (hwr : exec ws wS = some (W, .cond (.not (.cmp .eq .W64 (.reg .X24) (.lit k))) l))
    (hwo : WOk W = true) {s : TState} {w : WhirStateW} {st : MachineState}
    (hh : Head a s0 levels b claim m0 k s w st.data)
    (hcount : (st.data.regs.getXReg .X27).toNat = levels.length)
    (hpc : st.pc = Host.addrOf (k0 + jf))
    (fin : ∀ st' s' w', Mid a s0 levels b claim m0 rate k s' w' st'.data →
      st'.data.regs.X7.toNat = logN m0 - w'.alphas.size → k + 1 = levels.length →
      st'.pc = Host.addrOf (k0 + jw + ws.length) →
      Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st')
    (nxt : ∀ st' s' w', Mid a s0 levels b claim m0 rate k s' w' st'.data →
      st'.data.regs.X7.toNat = logN m0 - w'.alphas.size → k + 1 < levels.length →
      st'.pc = Labels.label l → Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st') :
    Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st := by
  refine fold_stage hp cs.fr c hf hne hcz hfr hfo hn hh hcount hpc fun st1 hpc1 s1 w1 hm1 ↦ ?_
  rw [hfw] at hpc1
  refine w_stage hp c hw hwne hwr hwo hm1 hpc1 fun st2 hm2 hmu hpc2 ↦ ?_
  have hn := c.len_le.2
  have hk := hh.lt
  have hidx : (st1.data.regs.getXReg .X24).toBitVec.toNat = levels.length - 1 := hm1.regs.x24
  have e : (SBool.not (.cmp .eq .W64 (.reg .X24) (.lit k))).eval
      (Env.ofMachine st1.data [(pA m0, 32)]) = !decide (levels.length - 1 = k) := by
    change (!(SBool.cmp .eq .W64 (.reg .X24) (.lit k)).eval _) = _
    rw [eval_cmp_eq _ _ (by omega)]
    simp only [Env.ofMachine_regs, hidx]
  simp only [PcOk, e] at hpc2
  by_cases h : k + 1 = levels.length
  · simp only [show levels.length - 1 = k by omega, decide_true, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] at hpc2
    exact fin st2 s1 w1 hm2 hmu h hpc2
  · simp only [show levels.length - 1 ≠ k by omega, decide_false, Bool.not_false, ↓reduceIte] at hpc2
    exact nxt st2 s1 w1 hm2 hmu (by omega) hpc2

/-- For non-initial, non-final rungs, the next call is followed by the redundant count test. -/
theorem advance (hp : Placed code k0) (cs : Callees) (c : Ctx a s0 levels ba b claim m0 rate)
    {k j jc n : Nat} {ds cmp : List Directive} {S C : SState}
    (hd : ds.IsInfixAt code j) (hne : ds ≠ [])
    (hr : exec ds (argS n) = some (S, .call NativeRustcVmArm.Vm.NextLevel.entryLabel))
    (ho : NextOk k n S = true) (hn : n ≤ 24 * (k + 2)) (hjc : j + ds.length = jc)
    (hc : cmp.IsInfixAt code jc) (hcne : cmp ≠ []) (hcz : b2.IsInfixAt code (jc + cmp.length))
    (hcr : exec cmp regsS = some (C, .cond (.cmp .eq .W64 (.reg .X27) (.lit (k + 1))) label_34))
    (hco : RegsOk C = true) {s : TState} {w : WhirStateW} {st : MachineState}
    (hm : Mid a s0 levels b claim m0 rate k s w st.data) (hmu : st.data.regs.X7.toNat = logN m0 - w.alphas.size)
    (hk : k + 1 < levels.length) (hpc : st.pc = Host.addrOf (k0 + j))
    (cont : ∀ st', st'.pc = Host.addrOf (k0 + (jc + cmp.length + 1)) → ∀ s' w',
      Head a s0 levels b claim m0 (k + 1) s' w' st'.data →
      (st'.data.regs.getXReg .X27).toNat = levels.length →
      Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st') :
    Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st := by
  refine next_stage hp cs.nl c hd hne hr ho hn hm hk hmu hpc fun st' hpc' hf' hcount hres ↦ ?_
  rw [Nat.add_assoc, hjc] at hpc'
  exact cmp_stage hp c hc hcne hcz hcr hco hk hf' hcount hpc' hres cont

/-- X23 plus the last rung's displacement. -/
theorem last_addr {st : MachineData} {k : Nat} (hr : Regs m0 levels.length st) :
    (Sym.bin .add .W64 (.reg .X23) (.lit (24 * k))).eval (Env.ofMachine st []) =
      off (lvA m0) (24 * k) := by
  sym_simp
  simp only [Env.ofMachine_regs, hr.x23, off]

/-- Rung 6 must be final: the ladder has at most seven rungs. -/
theorem level6 (hp : Placed code k0) (cs : Callees) (c : Ctx a s0 levels ba b claim m0 rate)
    {s : TState} {w : WhirStateW} {st : MachineState}
    (hh : Head a s0 levels b claim m0 6 s w st.data) (hc : (st.data.regs.getXReg .X27).toNat = levels.length)
    (hpc : st.pc = Host.addrOf (k0 + b43Offset)) :
    Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st := by
  refine rung hp cs c b43_in_code (by simp [b43]) (b43_next ▸ cbz_b44 ▸ b44_in_code)
    run_b43 (after_eq run_b43 ▸ ok_b43) (by decide) (by decide +kernel)
    b45_in_code (by simp [b45]) run_b45 (after_eq run_b45 ▸ ok_b45) hh hc hpc ?_ ?_
  · intro st' s' w' hm hmu hk hpc'
    have e := hm.x27
    change (st'.data.regs.getXReg .X27).toBitVec = off (lvA m0) (24 * 6) at e
    exact final_stage hp cs.fl c b46_in_code (by simp [b46]) run_b46 (after_eq run_b46 ▸ ok_b46)
      (by simpa only [Sym.eval, Env.ofMachine_regs] using e) hm hk hmu
      (by rw [hpc', Nat.add_assoc, b45_next])
  · intro _ _ _ _ _ hk _
    have := c.len_le.2
    omega

/-- Rung 5 calls the final check or advances to rung 6. -/
theorem level5 (hp : Placed code k0) (cs : Callees) (c : Ctx a s0 levels ba b claim m0 rate)
    {s : TState} {w : WhirStateW} {st : MachineState}
    (hh : Head a s0 levels b claim m0 5 s w st.data) (hc : (st.data.regs.getXReg .X27).toNat = levels.length)
    (hpc : st.pc = Host.addrOf (k0 + b36Offset)) :
    Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st := by
  refine rung hp cs c b36_in_code (by simp [b36]) (b36_next ▸ cbz_b37 ▸ b37_in_code)
    run_b36 (after_eq run_b36 ▸ ok_b36) (by decide) (by decide +kernel)
    b38_in_code (by simp [b38]) run_b38 (after_eq run_b38 ▸ ok_b38) hh hc hpc ?_ ?_
  · intro st' s' w' hm hmu hk hpc'
    exact final_stage hp cs.fl c b39_in_code (by simp [b39]) run_b39 (after_eq run_b39 ▸ ok_b39)
      (last_addr hm.regs (k := 5)) hm hk hmu (by rw [hpc', Nat.add_assoc, b38_next])
  · intro st' s' w' hm hmu hk hpc'
    rw [hp.label (j := b40Offset) label_28_at] at hpc'
    exact advance hp cs c b40_in_code (by simp [b40]) run_b40 (after_eq run_b40 ▸ ok_b40)
      (by decide) b40_next b41_in_code (by simp [b41]) (b41_next ▸ cbz_b42 ▸ b42_in_code)
      run_b41 (after_eq run_b41 ▸ ok_b41) hm hmu hk hpc'
      fun st'' hpc'' _ _ hh' hc' ↦ level6 hp cs c hh' hc' (by
        rw [b41_next] at hpc''; exact hpc'')

/-- Rung 4 calls the final check or advances to rung 5. -/
theorem level4 (hp : Placed code k0) (cs : Callees) (c : Ctx a s0 levels ba b claim m0 rate)
    {s : TState} {w : WhirStateW} {st : MachineState}
    (hh : Head a s0 levels b claim m0 4 s w st.data) (hc : (st.data.regs.getXReg .X27).toNat = levels.length)
    (hpc : st.pc = Host.addrOf (k0 + b29Offset)) :
    Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st := by
  refine rung hp cs c b29_in_code (by simp [b29]) (b29_next ▸ cbz_b30 ▸ b30_in_code)
    run_b29 (after_eq run_b29 ▸ ok_b29) (by decide) (by decide +kernel)
    b31_in_code (by simp [b31]) run_b31 (after_eq run_b31 ▸ ok_b31) hh hc hpc ?_ ?_
  · intro st' s' w' hm hmu hk hpc'
    exact final_stage hp cs.fl c b32_in_code (by simp [b32]) run_b32 (after_eq run_b32 ▸ ok_b32)
      (last_addr hm.regs (k := 4)) hm hk hmu (by rw [hpc', Nat.add_assoc, b31_next])
  · intro st' s' w' hm hmu hk hpc'
    rw [hp.label (j := b33Offset) label_23_at] at hpc'
    exact advance hp cs c b33_in_code (by simp [b33]) run_b33 (after_eq run_b33 ▸ ok_b33)
      (by decide) b33_next b34_in_code (by simp [b34]) (b34_next ▸ cbz_b35 ▸ b35_in_code)
      run_b34 (after_eq run_b34 ▸ ok_b34) hm hmu hk hpc'
      fun st'' hpc'' _ _ hh' hc' ↦ level5 hp cs c hh' hc' (by
        rw [b34_next] at hpc''; exact hpc'')

/-- Rung 3 calls the final check or advances to rung 4. -/
theorem level3 (hp : Placed code k0) (cs : Callees) (c : Ctx a s0 levels ba b claim m0 rate)
    {s : TState} {w : WhirStateW} {st : MachineState}
    (hh : Head a s0 levels b claim m0 3 s w st.data) (hc : (st.data.regs.getXReg .X27).toNat = levels.length)
    (hpc : st.pc = Host.addrOf (k0 + b22Offset)) :
    Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st := by
  refine rung hp cs c b22_in_code (by simp [b22]) (b22_next ▸ cbz_b23 ▸ b23_in_code)
    run_b22 (after_eq run_b22 ▸ ok_b22) (by decide) (by decide +kernel)
    b24_in_code (by simp [b24]) run_b24 (after_eq run_b24 ▸ ok_b24) hh hc hpc ?_ ?_
  · intro st' s' w' hm hmu hk hpc'
    exact final_stage hp cs.fl c b25_in_code (by simp [b25]) run_b25 (after_eq run_b25 ▸ ok_b25)
      (last_addr hm.regs (k := 3)) hm hk hmu (by rw [hpc', Nat.add_assoc, b24_next])
  · intro st' s' w' hm hmu hk hpc'
    rw [hp.label (j := b26Offset) label_18_at] at hpc'
    exact advance hp cs c b26_in_code (by simp [b26]) run_b26 (after_eq run_b26 ▸ ok_b26)
      (by decide) b26_next b27_in_code (by simp [b27]) (b27_next ▸ cbz_b28 ▸ b28_in_code)
      run_b27 (after_eq run_b27 ▸ ok_b27) hm hmu hk hpc'
      fun st'' hpc'' _ _ hh' hc' ↦ level4 hp cs c hh' hc' (by
        rw [b27_next] at hpc''; exact hpc'')

end

end NativeRustcVmArm.Whir.WhirLevels
