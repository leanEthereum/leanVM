module

public import NativeRustcVmArm.Bus.Fingerprints.State

namespace NativeRustcVmArm.Bus.Fingerprints

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.Fingerprints
open NativeVm.Model NativeRustcVmArm.Ring
open NativeRustcVmArm.Layout (infix_of)
open NativeRustcVmArm.Bus.Gkr (at_pc)
open NativeRustcVm (EWAt EWsAt WordAt ewOf wordOf ewsOf)

public section

variable [Host] {m0 m : MachineData} {k : Nat}

/-- The public input reads' tuple is gathered from three independently readable operands. -/
theorem inputs (hp : Placed code k) (h : Pre m0) (hd : DotSpec)
    (f0 : Frame m0 m) (r0 : Regs m0 m)
    (hs : EWAt m.dmem (out m0 0) (stateFp m0))
    (cont : ∀ m, Frame m0 m → Regs m0 m → EWAt m.dmem (out m0 0) (stateFp m0) →
      EWAt m.dmem (out m0 24) (inFp m0) →
      Eventually (step1 Host.exe) (Goal m0) ⟨m, Host.addrOf (k + b2Offset)⟩) :
    Eventually (step1 Host.exe) (Goal m0) ⟨m, Host.addrOf (k + b1Offset)⟩ := by
  have hbA := splitBlock (n := 12) (infix_of b1_in_code (by decide) hp) (by decide)
  have hbB := splitBlock (n := 6) hbA.2 (by decide)
  have hbC := splitBlock (n := 2) hbB.2 (by decide)
  have hbD := splitBlock (n := 1) hbC.2 (by decide)
  have rv := r0 (.X25, m0.regs.X2) (by simp [regList])
  have ri := r0 (.X26, m0.regs.X3) (by simp [regList])
  have rc0 := r0 (.X29, stackArg m0 8) (by simp [regList])
  refine argBlock h f0 h.input.1 rv hbA.1 run_inTail rfl (by decide) (by decide)
    fun sa fa hma hsa pca ↦ ?_
  have ra : Regs m0 sa.data := r0.block hma (by
    simp only [regList, List.forall_mem_cons]
    exact ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inr (argReg hma rfl), .inl rfl, .inl rfl, .inl rfl, .inl rfl, nofun⟩)
  have w176a := writeLoc hma 176 (by decide) (v := .load 1 24 8) (by decide)
    (inputWord h f0 h.input (by decide : 24 + 8 ≤ 72))
  have w184a := writeLoc hma 184 (by decide) (v := .load 1 32 8) (by decide)
    (inputWord h f0 h.input (by decide : 32 + 8 ≤ 72))
  have w192a := writeLoc hma 192 (by decide) (v := .load 1 40 8) (by decide)
    (inputWord h f0 h.input (by decide : 40 + 8 ≤ 72))
  have w200a := writeLoc hma 200 (by decide) (v := .load 1 48 8) (by decide)
    (inputWord h f0 h.input (by decide : 48 + 8 ≤ 72))
  have w208a := writeLoc hma 208 (by decide) (v := .load 1 56 8) (by decide)
    (inputWord h f0 h.input (by decide : 56 + 8 ≤ 72))
  have w216a := writeLoc hma 216 (by decide) (v := .load 1 64 8) (by decide)
    (inputWord h f0 h.input (by decide : 64 + 8 ≤ 72))
  have h11 : sa.data.regs.getXReg .X11 = wordOf m0.dmem (m0.regs.X2.toBitVec + BitVec.ofNat 64 16) :=
    UInt64.toBitVec_inj.mp ((hma.regs .X11 (.load 1 16 8) rfl).trans (inputWord h f0 h.input (by decide)))
  refine at_pc pca ?_
  refine argBlock h fa h.inIndex.1 (ra (.X26, m0.regs.X3) (by simp [regList])) hbB.1 run_inIndex rfl
    (by decide) (by decide) fun sb fb hmb hsb pcb ↦ ?_
  have rb : Regs m0 sb.data := ra.block hmb (by
    simp only [regList, List.forall_mem_cons]
    exact ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inr (argReg hmb rfl), .inl rfl, .inl rfl, .inl rfl, nofun⟩)
  have w80b := writeLoc hmb 80 (by decide) (v := .lit 2) (y := 2) (by decide) rfl
  have w88b := writeLoc hmb 88 (by decide) (v := .lit 0) (y := 0) (by decide) rfl
  have w96b := writeLoc hmb 96 (by decide) (v := .lit 0) (y := 0) (by decide) rfl
  have w104b := writeLoc hmb 104 (by decide) (v := .load 1 0 8) (by decide)
    (inputWord h fa h.inIndex (by decide : 0 + 8 ≤ 24))
  have w112b := writeLoc hmb 112 (by decide) (v := .load 1 8 8) (by decide)
    (inputWord h fa h.inIndex (by decide : 8 + 8 ≤ 24))
  have w120b := writeLoc hmb 120 (by decide) (v := .load 1 16 8) (by decide)
    (inputWord h fa h.inIndex (by decide : 16 + 8 ≤ 24))
  have w176b := keepLoc hmb w176a (by decide) (by decide)
  have w184b := keepLoc hmb w184a (by decide) (by decide)
  have w192b := keepLoc hmb w192a (by decide) (by decide)
  have w200b := keepLoc hmb w200a (by decide) (by decide)
  have w208b := keepLoc hmb w208a (by decide) (by decide)
  have w216b := keepLoc hmb w216a (by decide) (by decide)
  refine at_pc pcb ?_
  refine argBlock h fb h.inCount.1 (rb (.X29, stackArg m0 8) (by simp [regList])) hbC.1 run_inCountPair rfl
    (by decide) (by decide) fun sc fc hmc hsc pcc ↦ ?_
  have rc : Regs m0 sc.data := rb.block hmc (by
    simp only [regList, List.forall_mem_cons]
    exact ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inr (argReg hmc rfl), nofun⟩)
  have w128c := writeLoc hmc 128 (by decide) (v := .load 1 0 8) (by decide)
    (inputWord h fb h.inCount (by decide : 0 + 8 ≤ 24))
  have w136c := writeLoc hmc 136 (by decide) (v := .load 1 8 8) (by decide)
    (inputWord h fb h.inCount (by decide : 8 + 8 ≤ 24))
  have w80c := keepLoc hmc w80b (by decide) (by decide)
  have w88c := keepLoc hmc w88b (by decide) (by decide)
  have w96c := keepLoc hmc w96b (by decide) (by decide)
  have w104c := keepLoc hmc w104b (by decide) (by decide)
  have w112c := keepLoc hmc w112b (by decide) (by decide)
  have w120c := keepLoc hmc w120b (by decide) (by decide)
  have w176c := keepLoc hmc w176b (by decide) (by decide)
  have w184c := keepLoc hmc w184b (by decide) (by decide)
  have w192c := keepLoc hmc w192b (by decide) (by decide)
  have w200c := keepLoc hmc w200b (by decide) (by decide)
  have w208c := keepLoc hmc w208b (by decide) (by decide)
  have w216c := keepLoc hmc w216b (by decide) (by decide)
  refine at_pc pcc ?_
  refine argBlock h fc h.input.1 (rc (.X25, m0.regs.X2) (by simp [regList])) hbD.1 run_inHead rfl
    (by decide) (by decide) fun sd fd hmd hsd pcd ↦ ?_
  have rd : Regs m0 sd.data := rc.block hmd (by
    simp only [regList, List.forall_mem_cons]
    exact ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inr (argReg hmd rfl), .inl rfl, .inl rfl, .inl rfl, .inl rfl, nofun⟩)
  have h10 : sd.data.regs.getXReg .X10 = wordOf m0.dmem (m0.regs.X2.toBitVec + BitVec.ofNat 64 0) :=
    UInt64.toBitVec_inj.mp ((hmd.regs .X10 (.load 1 0 8) rfl).trans (inputWord h fc h.input (by decide)))
  have h8 : sd.data.regs.getXReg .X8 = wordOf m0.dmem (m0.regs.X2.toBitVec + BitVec.ofNat 64 8) :=
    UInt64.toBitVec_inj.mp ((hmd.regs .X8 (.load 1 8 8) rfl).trans (inputWord h fc h.input (by decide)))
  have w80d := keepLoc hmd w80c (by decide) (by decide)
  have w88d := keepLoc hmd w88c (by decide) (by decide)
  have w96d := keepLoc hmd w96c (by decide) (by decide)
  have w104d := keepLoc hmd w104c (by decide) (by decide)
  have w112d := keepLoc hmd w112c (by decide) (by decide)
  have w120d := keepLoc hmd w120c (by decide) (by decide)
  have w128d := keepLoc hmd w128c (by decide) (by decide)
  have w136d := keepLoc hmd w136c (by decide) (by decide)
  have w176d := keepLoc hmd w176c (by decide) (by decide)
  have w184d := keepLoc hmd w184c (by decide) (by decide)
  have w192d := keepLoc hmd w192c (by decide) (by decide)
  have w200d := keepLoc hmd w200c (by decide) (by decide)
  have w208d := keepLoc hmd w208c (by decide) (by decide)
  have w216d := keepLoc hmd w216c (by decide) (by decide)
  refine at_pc pcd ?_
  refine argBlock h fd h.inCount.1 (rd (.X29, stackArg m0 8) (by simp [regList])) hbD.2 run_inCountRest rfl
    (by decide) (by decide) fun se fe hme hse pce ↦ ?_
  have re : Regs m0 se.data := rd.block hme (by
    simp only [regList, List.forall_mem_cons]
    exact ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inr (argReg hme rfl), nofun⟩)
  have w144e := writeLoc hme 144 (by decide) (v := .load 1 16 8) (by decide)
    (inputWord h fd h.inCount (by decide : 16 + 8 ≤ 24))
  have w152e := writeLoc hme 152 (by decide) (v := .reg .X10) (by decide)
    (show (Sym.reg .X10).eval _ = (wordOf m0.dmem (m0.regs.X2.toBitVec + BitVec.ofNat 64 0)).toBitVec by
      rw [Sym.eval, Env.ofMachine_regs, h10])
  have w160e := writeLoc hme 160 (by decide) (v := .reg .X8) (by decide)
    (show (Sym.reg .X8).eval _ = (wordOf m0.dmem (m0.regs.X2.toBitVec + BitVec.ofNat 64 8)).toBitVec by
      rw [Sym.eval, Env.ofMachine_regs, h8])
  have w168e := writeLoc hme 168 (by decide) (v := .reg .X11) (by decide)
    (show (Sym.reg .X11).eval _ = (wordOf m0.dmem (m0.regs.X2.toBitVec + BitVec.ofNat 64 16)).toBitVec by
      rw [Sym.eval, Env.ofMachine_regs, ((Bus.mov_reg hmd rfl).trans ((Bus.mov_reg hmc rfl).trans ((Bus.mov_reg hmb rfl).trans h11)))])
  have w80e := keepLoc hme w80d (by decide) (by decide)
  have w88e := keepLoc hme w88d (by decide) (by decide)
  have w96e := keepLoc hme w96d (by decide) (by decide)
  have w104e := keepLoc hme w104d (by decide) (by decide)
  have w112e := keepLoc hme w112d (by decide) (by decide)
  have w120e := keepLoc hme w120d (by decide) (by decide)
  have w128e := keepLoc hme w128d (by decide) (by decide)
  have w136e := keepLoc hme w136d (by decide) (by decide)
  have w176e := keepLoc hme w176d (by decide) (by decide)
  have w184e := keepLoc hme w184d (by decide) (by decide)
  have w192e := keepLoc hme w192d (by decide) (by decide)
  have w200e := keepLoc hme w200d (by decide) (by decide)
  have w208e := keepLoc hme w208d (by decide) (by decide)
  have w216e := keepLoc hme w216d (by decide) (by decide)
  rw [NativeRustcVm.addr_add_zero] at w104e w128e
  have hm0 : (input m0).toList =
      [ewOf m0.dmem (m0.regs.X2.toBitVec + 0#64), ewOf m0.dmem (m0.regs.X2.toBitVec + 24#64),
        ewOf m0.dmem (m0.regs.X2.toBitVec + 48#64)] := rfl
  have ht : inTerms m0 =
      [sepMemW, inp m0 m0.regs.X3, inp m0 (stackArg m0 8),
        ewOf m0.dmem (m0.regs.X2.toBitVec + 0#64), ewOf m0.dmem (m0.regs.X2.toBitVec + 24#64),
        ewOf m0.dmem (m0.regs.X2.toBitVec + 48#64)] := by
    unfold inTerms
    rw [hm0]
    rfl
  have hbuf : EWsAt se.data.dmem (loc m0 80) (inTerms m0) := by
    rw [ht]
    refine Bus.ewsAt_of_words _ fun i hi ↦ ?_
    change i < 6 at hi
    simp only [loc, NativeRustcVm.addr_add_add]
    match i, hi with
    | 0, _ => exact ⟨w80e, w88e, w96e⟩
    | 1, _ => exact ⟨w104e, w112e, w120e⟩
    | 2, _ => exact ⟨w128e, w136e, w144e⟩
    | 3, _ =>
      change WordAt _ _ (wordOf m0.dmem (m0.regs.X2.toBitVec + 0#64)) ∧
        WordAt _ _ (wordOf m0.dmem (m0.regs.X2.toBitVec + 0#64 + 8#64)) ∧
        WordAt _ _ (wordOf m0.dmem (m0.regs.X2.toBitVec + 0#64 + 16#64))
      rw [NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add]
      exact ⟨w152e, w160e, w168e⟩
    | 4, _ =>
      change WordAt _ _ (wordOf m0.dmem (m0.regs.X2.toBitVec + 24#64)) ∧
        WordAt _ _ (wordOf m0.dmem (m0.regs.X2.toBitVec + 24#64 + 8#64)) ∧
        WordAt _ _ (wordOf m0.dmem (m0.regs.X2.toBitVec + 24#64 + 16#64))
      rw [NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add]
      exact ⟨w176e, w184e, w192e⟩
    | 5, _ =>
      change WordAt _ _ (wordOf m0.dmem (m0.regs.X2.toBitVec + 48#64)) ∧
        WordAt _ _ (wordOf m0.dmem (m0.regs.X2.toBitVec + 48#64 + 8#64)) ∧
        WordAt _ _ (wordOf m0.dmem (m0.regs.X2.toBitVec + 48#64 + 16#64))
      rw [NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add]
      exact ⟨w200e, w208e, w216e⟩
  have r19 := r0 (.X19, m0.regs.X0) (by simp [regList])
  have r21 := r0 (.X21, m0.regs.X1) (by simp [regList])
  have hx0 : (sa.data.regs.getXReg .X0).toBitVec = out m0 24 := by
    have e := hma.regs .X0 (.bin .add .W64 (.reg .X19) (.lit 24)) rfl
    simpa [Sym.eval, BinOp.apply, Env.ofMachine_regs, r19, out] using e
  have hx1 : sa.data.regs.getXReg .X1 = m0.regs.X1 := (Bus.mov_reg hma (r := .X1) (r' := .X21) rfl).trans r21
  have hx2 : sa.data.regs.X2 = 6 := UInt64.toBitVec_inj.mp (hma.regs .X2 (.lit 6) rfl)
  have hx3 : sa.data.regs.X3.toBitVec = loc m0 80 := hma.regs .X3 (.ptr 0 80) rfl
  have hx4 : sa.data.regs.X4 = 6 := UInt64.toBitVec_inj.mp (hma.regs .X4 (.lit 6) rfl)
  let live : List XReg := [.X0, .X1, .X2, .X3, .X4]
  have kb : Bus.KeepRegs live sa.data sb.data := Bus.KeepRegs.of_block hmb rfl
  have kc : Bus.KeepRegs live sb.data sc.data := Bus.KeepRegs.of_block hmc rfl
  have kd : Bus.KeepRegs live sc.data sd.data := Bus.KeepRegs.of_block hmd rfl
  have ke : Bus.KeepRegs live sd.data se.data := Bus.KeepRegs.of_block hme rfl
  have ks := ((kb.trans kc).trans kd).trans ke
  have h0 : se.data.regs.X0.toBitVec = out m0 24 := by
    change (se.data.regs.getXReg .X0).toBitVec = _
    rw [ks .X0 (by simp [live]), hx0]
  have harg : DotArgs m0 80 6 se.data := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change se.data.regs.getXReg .X1 = _
      rw [ks .X1 (by simp [live])]; exact hx1
    · change (se.data.regs.getXReg .X2).toNat = _
      rw [ks .X2 (by simp [live])]; exact congrArg UInt64.toNat hx2
    · change (se.data.regs.getXReg .X3).toBitVec = _
      rw [ks .X3 (by simp [live])]; exact hx3
    · change (se.data.regs.getXReg .X4).toNat = _
      rw [ks .X4 (by simp [live])]; exact congrArg UInt64.toNat hx4
  have hks := keepOutput h (keepOutput h (keepOutput h (keepOutput h (keepOutput h hs (by decide) hsa)
      (by decide) hsb) (by decide) hsc) (by decide) hsd) (by decide) hse
  refine dotOut h hd fe harg (by decide) (by decide) (by decide) hbuf (len_inTerms _) h0 (by decide) pce
    fun m' f ans cs hs ↦ ?_
  have apart (o : Nat) (ho : o + 24 ≤ 24) (_ : o + 24 ≤ 96) : ∀ i < 24,
      ¬ InRange (out m0 24) 24 (out m0 o + BitVec.ofNat 64 i) := fun i hi hq ↦ by
    have hn := h.output.1.2
    have hB (j : Nat) (hj : j < 96) : (out m0 j).toNat = m0.regs.X0.toBitVec.toNat + j :=
      NativeRustcVm.toNat_add_ofNat (by unfold NoWrap at hn; omega)
    have hA : NoWrap (out m0 24) 24 := by
      unfold NoWrap at hn ⊢; rw [hB 24 (by decide)]; omega
    rw [NativeRustcVm.addr_add_add, Sym.inRange_iff hA, hB 24 (by decide), hB (o + i) (by omega)] at hq
    omega
  exact cont m' f (re.call cs) (keepDot h fe hs hks (by decide) (apart _ (by decide) (by decide))) ans

/-- The memory dot's tuple is gathered from three independently readable operands. -/
theorem memory (hp : Placed code k) (h : Pre m0) (hd : DotSpec)
    (f0 : Frame m0 m) (r0 : Regs m0 m)
    (hs : EWAt m.dmem (out m0 0) (stateFp m0))
    (hi : EWAt m.dmem (out m0 24) (inFp m0))
    (cont : ∀ m, Frame m0 m → Regs m0 m → EWAt m.dmem (out m0 0) (stateFp m0) → EWAt m.dmem (out m0 24) (inFp m0) →
      EWAt m.dmem (out m0 48) (memFp m0) →
      Eventually (step1 Host.exe) (Goal m0) ⟨m, Host.addrOf (k + b3Offset)⟩) :
    Eventually (step1 Host.exe) (Goal m0) ⟨m, Host.addrOf (k + b2Offset)⟩ := by
  have hbA := splitBlock (n := 12) (infix_of b2_in_code (by decide) hp) (by decide)
  have hbB := splitBlock (n := 6) hbA.2 (by decide)
  have hbC := splitBlock (n := 2) hbB.2 (by decide)
  have hbD := splitBlock (n := 1) hbC.2 (by decide)
  have rv := r0 (.X23, m0.regs.X4) (by simp [regList])
  have ri := r0 (.X24, m0.regs.X5) (by simp [regList])
  have rc0 := r0 (.X28, stackArg m0 16) (by simp [regList])
  refine argBlock h f0 h.memory.1 rv hbA.1 run_memTail rfl (by decide) (by decide)
    fun sa fa hma hsa pca ↦ ?_
  have ra : Regs m0 sa.data := r0.block hma (by
    simp only [regList, List.forall_mem_cons]
    exact ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl, .inr (argReg hma rfl), .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, nofun⟩)
  have w320a := writeLoc hma 320 (by decide) (v := .load 1 24 8) (by decide)
    (inputWord h f0 h.memory (by decide : 24 + 8 ≤ 72))
  have w328a := writeLoc hma 328 (by decide) (v := .load 1 32 8) (by decide)
    (inputWord h f0 h.memory (by decide : 32 + 8 ≤ 72))
  have w336a := writeLoc hma 336 (by decide) (v := .load 1 40 8) (by decide)
    (inputWord h f0 h.memory (by decide : 40 + 8 ≤ 72))
  have w344a := writeLoc hma 344 (by decide) (v := .load 1 48 8) (by decide)
    (inputWord h f0 h.memory (by decide : 48 + 8 ≤ 72))
  have w352a := writeLoc hma 352 (by decide) (v := .load 1 56 8) (by decide)
    (inputWord h f0 h.memory (by decide : 56 + 8 ≤ 72))
  have w360a := writeLoc hma 360 (by decide) (v := .load 1 64 8) (by decide)
    (inputWord h f0 h.memory (by decide : 64 + 8 ≤ 72))
  have h11 : sa.data.regs.getXReg .X11 = wordOf m0.dmem (m0.regs.X4.toBitVec + BitVec.ofNat 64 16) :=
    UInt64.toBitVec_inj.mp ((hma.regs .X11 (.load 1 16 8) rfl).trans (inputWord h f0 h.memory (by decide)))
  refine at_pc pca ?_
  refine argBlock h fa h.memIndex.1 (ra (.X24, m0.regs.X5) (by simp [regList])) hbB.1 run_memIndex rfl
    (by decide) (by decide) fun sb fb hmb hsb pcb ↦ ?_
  have rb : Regs m0 sb.data := ra.block hmb (by
    simp only [regList, List.forall_mem_cons]
    exact ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inr (argReg hmb rfl), .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, nofun⟩)
  have w224b := writeLoc hmb 224 (by decide) (v := .lit 2) (y := 2) (by decide) rfl
  have w232b := writeLoc hmb 232 (by decide) (v := .lit 0) (y := 0) (by decide) rfl
  have w240b := writeLoc hmb 240 (by decide) (v := .lit 0) (y := 0) (by decide) rfl
  have w248b := writeLoc hmb 248 (by decide) (v := .load 1 0 8) (by decide)
    (inputWord h fa h.memIndex (by decide : 0 + 8 ≤ 24))
  have w256b := writeLoc hmb 256 (by decide) (v := .load 1 8 8) (by decide)
    (inputWord h fa h.memIndex (by decide : 8 + 8 ≤ 24))
  have w264b := writeLoc hmb 264 (by decide) (v := .load 1 16 8) (by decide)
    (inputWord h fa h.memIndex (by decide : 16 + 8 ≤ 24))
  have w320b := keepLoc hmb w320a (by decide) (by decide)
  have w328b := keepLoc hmb w328a (by decide) (by decide)
  have w336b := keepLoc hmb w336a (by decide) (by decide)
  have w344b := keepLoc hmb w344a (by decide) (by decide)
  have w352b := keepLoc hmb w352a (by decide) (by decide)
  have w360b := keepLoc hmb w360a (by decide) (by decide)
  refine at_pc pcb ?_
  refine argBlock h fb h.memCount.1 (rb (.X28, stackArg m0 16) (by simp [regList])) hbC.1 run_memCountPair rfl
    (by decide) (by decide) fun sc fc hmc hsc pcc ↦ ?_
  have rc : Regs m0 sc.data := rb.block hmc (by
    simp only [regList, List.forall_mem_cons]
    exact ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inr (argReg hmc rfl), .inl rfl, nofun⟩)
  have w272c := writeLoc hmc 272 (by decide) (v := .load 1 0 8) (by decide)
    (inputWord h fb h.memCount (by decide : 0 + 8 ≤ 24))
  have w280c := writeLoc hmc 280 (by decide) (v := .load 1 8 8) (by decide)
    (inputWord h fb h.memCount (by decide : 8 + 8 ≤ 24))
  have w224c := keepLoc hmc w224b (by decide) (by decide)
  have w232c := keepLoc hmc w232b (by decide) (by decide)
  have w240c := keepLoc hmc w240b (by decide) (by decide)
  have w248c := keepLoc hmc w248b (by decide) (by decide)
  have w256c := keepLoc hmc w256b (by decide) (by decide)
  have w264c := keepLoc hmc w264b (by decide) (by decide)
  have w320c := keepLoc hmc w320b (by decide) (by decide)
  have w328c := keepLoc hmc w328b (by decide) (by decide)
  have w336c := keepLoc hmc w336b (by decide) (by decide)
  have w344c := keepLoc hmc w344b (by decide) (by decide)
  have w352c := keepLoc hmc w352b (by decide) (by decide)
  have w360c := keepLoc hmc w360b (by decide) (by decide)
  refine at_pc pcc ?_
  refine argBlock h fc h.memory.1 (rc (.X23, m0.regs.X4) (by simp [regList])) hbD.1 run_memHead rfl
    (by decide) (by decide) fun sd fd hmd hsd pcd ↦ ?_
  have rd : Regs m0 sd.data := rc.block hmd (by
    simp only [regList, List.forall_mem_cons]
    exact ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl, .inr (argReg hmd rfl), .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, nofun⟩)
  have h10 : sd.data.regs.getXReg .X10 = wordOf m0.dmem (m0.regs.X4.toBitVec + BitVec.ofNat 64 0) :=
    UInt64.toBitVec_inj.mp ((hmd.regs .X10 (.load 1 0 8) rfl).trans (inputWord h fc h.memory (by decide)))
  have h8 : sd.data.regs.getXReg .X8 = wordOf m0.dmem (m0.regs.X4.toBitVec + BitVec.ofNat 64 8) :=
    UInt64.toBitVec_inj.mp ((hmd.regs .X8 (.load 1 8 8) rfl).trans (inputWord h fc h.memory (by decide)))
  have w224d := keepLoc hmd w224c (by decide) (by decide)
  have w232d := keepLoc hmd w232c (by decide) (by decide)
  have w240d := keepLoc hmd w240c (by decide) (by decide)
  have w248d := keepLoc hmd w248c (by decide) (by decide)
  have w256d := keepLoc hmd w256c (by decide) (by decide)
  have w264d := keepLoc hmd w264c (by decide) (by decide)
  have w272d := keepLoc hmd w272c (by decide) (by decide)
  have w280d := keepLoc hmd w280c (by decide) (by decide)
  have w320d := keepLoc hmd w320c (by decide) (by decide)
  have w328d := keepLoc hmd w328c (by decide) (by decide)
  have w336d := keepLoc hmd w336c (by decide) (by decide)
  have w344d := keepLoc hmd w344c (by decide) (by decide)
  have w352d := keepLoc hmd w352c (by decide) (by decide)
  have w360d := keepLoc hmd w360c (by decide) (by decide)
  refine at_pc pcd ?_
  refine argBlock h fd h.memCount.1 (rd (.X28, stackArg m0 16) (by simp [regList])) hbD.2 run_memCountRest rfl
    (by decide) (by decide) fun se fe hme hse pce ↦ ?_
  have re : Regs m0 se.data := rd.block hme (by
    simp only [regList, List.forall_mem_cons]
    exact ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, .inr (argReg hme rfl), .inl rfl, nofun⟩)
  have w288e := writeLoc hme 288 (by decide) (v := .load 1 16 8) (by decide)
    (inputWord h fd h.memCount (by decide : 16 + 8 ≤ 24))
  have w296e := writeLoc hme 296 (by decide) (v := .reg .X10) (by decide)
    (show (Sym.reg .X10).eval _ = (wordOf m0.dmem (m0.regs.X4.toBitVec + BitVec.ofNat 64 0)).toBitVec by
      rw [Sym.eval, Env.ofMachine_regs, h10])
  have w304e := writeLoc hme 304 (by decide) (v := .reg .X8) (by decide)
    (show (Sym.reg .X8).eval _ = (wordOf m0.dmem (m0.regs.X4.toBitVec + BitVec.ofNat 64 8)).toBitVec by
      rw [Sym.eval, Env.ofMachine_regs, h8])
  have w312e := writeLoc hme 312 (by decide) (v := .reg .X11) (by decide)
    (show (Sym.reg .X11).eval _ = (wordOf m0.dmem (m0.regs.X4.toBitVec + BitVec.ofNat 64 16)).toBitVec by
      rw [Sym.eval, Env.ofMachine_regs, ((Bus.mov_reg hmd rfl).trans ((Bus.mov_reg hmc rfl).trans ((Bus.mov_reg hmb rfl).trans h11)))])
  have w224e := keepLoc hme w224d (by decide) (by decide)
  have w232e := keepLoc hme w232d (by decide) (by decide)
  have w240e := keepLoc hme w240d (by decide) (by decide)
  have w248e := keepLoc hme w248d (by decide) (by decide)
  have w256e := keepLoc hme w256d (by decide) (by decide)
  have w264e := keepLoc hme w264d (by decide) (by decide)
  have w272e := keepLoc hme w272d (by decide) (by decide)
  have w280e := keepLoc hme w280d (by decide) (by decide)
  have w320e := keepLoc hme w320d (by decide) (by decide)
  have w328e := keepLoc hme w328d (by decide) (by decide)
  have w336e := keepLoc hme w336d (by decide) (by decide)
  have w344e := keepLoc hme w344d (by decide) (by decide)
  have w352e := keepLoc hme w352d (by decide) (by decide)
  have w360e := keepLoc hme w360d (by decide) (by decide)
  rw [NativeRustcVm.addr_add_zero] at w248e w272e
  have hm0 : (mem m0).toList =
      [ewOf m0.dmem (m0.regs.X4.toBitVec + 0#64), ewOf m0.dmem (m0.regs.X4.toBitVec + 24#64),
        ewOf m0.dmem (m0.regs.X4.toBitVec + 48#64)] := rfl
  have ht : memTerms m0 =
      [sepMemW, inp m0 m0.regs.X5, inp m0 (stackArg m0 16),
        ewOf m0.dmem (m0.regs.X4.toBitVec + 0#64), ewOf m0.dmem (m0.regs.X4.toBitVec + 24#64),
        ewOf m0.dmem (m0.regs.X4.toBitVec + 48#64)] := by
    unfold memTerms
    rw [hm0]
    rfl
  have hbuf : EWsAt se.data.dmem (loc m0 224) (memTerms m0) := by
    rw [ht]
    refine Bus.ewsAt_of_words _ fun i hi ↦ ?_
    change i < 6 at hi
    simp only [loc, NativeRustcVm.addr_add_add]
    match i, hi with
    | 0, _ => exact ⟨w224e, w232e, w240e⟩
    | 1, _ => exact ⟨w248e, w256e, w264e⟩
    | 2, _ => exact ⟨w272e, w280e, w288e⟩
    | 3, _ =>
      change WordAt _ _ (wordOf m0.dmem (m0.regs.X4.toBitVec + 0#64)) ∧
        WordAt _ _ (wordOf m0.dmem (m0.regs.X4.toBitVec + 0#64 + 8#64)) ∧
        WordAt _ _ (wordOf m0.dmem (m0.regs.X4.toBitVec + 0#64 + 16#64))
      rw [NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add]
      exact ⟨w296e, w304e, w312e⟩
    | 4, _ =>
      change WordAt _ _ (wordOf m0.dmem (m0.regs.X4.toBitVec + 24#64)) ∧
        WordAt _ _ (wordOf m0.dmem (m0.regs.X4.toBitVec + 24#64 + 8#64)) ∧
        WordAt _ _ (wordOf m0.dmem (m0.regs.X4.toBitVec + 24#64 + 16#64))
      rw [NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add]
      exact ⟨w320e, w328e, w336e⟩
    | 5, _ =>
      change WordAt _ _ (wordOf m0.dmem (m0.regs.X4.toBitVec + 48#64)) ∧
        WordAt _ _ (wordOf m0.dmem (m0.regs.X4.toBitVec + 48#64 + 8#64)) ∧
        WordAt _ _ (wordOf m0.dmem (m0.regs.X4.toBitVec + 48#64 + 16#64))
      rw [NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add]
      exact ⟨w344e, w352e, w360e⟩
  have r19 := r0 (.X19, m0.regs.X0) (by simp [regList])
  have r21 := r0 (.X21, m0.regs.X1) (by simp [regList])
  have hx0 : (sa.data.regs.getXReg .X0).toBitVec = out m0 48 := by
    have e := hma.regs .X0 (.bin .add .W64 (.reg .X19) (.lit 48)) rfl
    simpa [Sym.eval, BinOp.apply, Env.ofMachine_regs, r19, out] using e
  have hx1 : sa.data.regs.getXReg .X1 = m0.regs.X1 := (Bus.mov_reg hma (r := .X1) (r' := .X21) rfl).trans r21
  have hx2 : sa.data.regs.X2 = 6 := UInt64.toBitVec_inj.mp (hma.regs .X2 (.lit 6) rfl)
  have hx3 : sa.data.regs.X3.toBitVec = loc m0 224 := hma.regs .X3 (.ptr 0 224) rfl
  have hx4 : sa.data.regs.X4 = 6 := UInt64.toBitVec_inj.mp (hma.regs .X4 (.lit 6) rfl)
  let live : List XReg := [.X0, .X1, .X2, .X3, .X4]
  have kb : Bus.KeepRegs live sa.data sb.data := Bus.KeepRegs.of_block hmb rfl
  have kc : Bus.KeepRegs live sb.data sc.data := Bus.KeepRegs.of_block hmc rfl
  have kd : Bus.KeepRegs live sc.data sd.data := Bus.KeepRegs.of_block hmd rfl
  have ke : Bus.KeepRegs live sd.data se.data := Bus.KeepRegs.of_block hme rfl
  have ks := ((kb.trans kc).trans kd).trans ke
  have h0 : se.data.regs.X0.toBitVec = out m0 48 := by
    change (se.data.regs.getXReg .X0).toBitVec = _
    rw [ks .X0 (by simp [live]), hx0]
  have harg : DotArgs m0 224 6 se.data := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change se.data.regs.getXReg .X1 = _
      rw [ks .X1 (by simp [live])]; exact hx1
    · change (se.data.regs.getXReg .X2).toNat = _
      rw [ks .X2 (by simp [live])]; exact congrArg UInt64.toNat hx2
    · change (se.data.regs.getXReg .X3).toBitVec = _
      rw [ks .X3 (by simp [live])]; exact hx3
    · change (se.data.regs.getXReg .X4).toNat = _
      rw [ks .X4 (by simp [live])]; exact congrArg UInt64.toNat hx4
  have hks := keepOutput h (keepOutput h (keepOutput h (keepOutput h (keepOutput h hs (by decide) hsa)
      (by decide) hsb) (by decide) hsc) (by decide) hsd) (by decide) hse
  have hki := keepOutput h (keepOutput h (keepOutput h (keepOutput h (keepOutput h hi (by decide) hsa)
      (by decide) hsb) (by decide) hsc) (by decide) hsd) (by decide) hse
  refine dotOut h hd fe harg (by decide) (by decide) (by decide) hbuf (len_memTerms _) h0 (by decide) pce
    fun m' f ans cs hs ↦ ?_
  have apart (o : Nat) (ho : o + 24 ≤ 48) (_ : o + 24 ≤ 96) : ∀ i < 24,
      ¬ InRange (out m0 48) 24 (out m0 o + BitVec.ofNat 64 i) := fun i hi hq ↦ by
    have hn := h.output.1.2
    have hB (j : Nat) (hj : j < 96) : (out m0 j).toNat = m0.regs.X0.toBitVec.toNat + j :=
      NativeRustcVm.toNat_add_ofNat (by unfold NoWrap at hn; omega)
    have hA : NoWrap (out m0 48) 24 := by
      unfold NoWrap at hn ⊢; rw [hB 48 (by decide)]; omega
    rw [NativeRustcVm.addr_add_add, Sym.inRange_iff hA, hB 48 (by decide), hB (o + i) (by omega)] at hq
    omega
  exact cont m' f (re.call cs) (keepDot h fe hs hks (by decide) (apart _ (by decide) (by decide))) (keepDot h fe hs hki (by decide) (apart _ (by decide) (by decide))) ans

end
end NativeRustcVmArm.Bus.Fingerprints
