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

/-- The memory dot's tuple is gathered from three independently readable operands. -/
theorem memory (hp : Placed code k) (h : Pre m0) (hd : DotSpec)
    (f0 : Frame m0 m) (r0 : Regs m0 m) (hfp : EWAt m.dmem (out m0 0) (stateFp m0))
    (cont : ∀ m, Frame m0 m → Regs m0 m → EWAt m.dmem (out m0 0) (stateFp m0) →
      EWAt m.dmem (out m0 24) (memFp m0) →
      Eventually (step1 Host.exe) (Goal m0) ⟨m, Host.addrOf (k + b2Offset)⟩) :
    Eventually (step1 Host.exe) (Goal m0) ⟨m, Host.addrOf (k + b1Offset)⟩ := by
  have hbA := splitBlock (n := 12) (infix_of b1_in_code (by native_decide) hp) (by native_decide)
  have hbB := splitBlock (n := 6) hbA.2 (by native_decide)
  have hbC := splitBlock (n := 2) hbB.2 (by native_decide)
  have hbD := splitBlock (n := 1) hbC.2 (by native_decide)
  refine argBlock h f0 h.memory.1 r0.x24 hbA.1 run_memTail rfl (by native_decide) (by native_decide)
    fun sa fa hma hsa pca ↦ ?_
  have ra : Regs m0 sa.data := ⟨(Bus.mov_reg hma (r := .X19) (r' := .X19) rfl).trans r0.x19,
    (Bus.mov_reg hma (r := .X20) (r' := .X20) rfl).trans r0.x20,
    (Bus.mov_reg hma (r := .X21) (r' := .X21) rfl).trans r0.x21,
    (Bus.mov_reg hma (r := .X22) (r' := .X22) rfl).trans r0.x22,
    (Bus.mov_reg hma (r := .X23) (r' := .X23) rfl).trans r0.x23,
    argReg hma rfl,
    (Bus.mov_reg hma (r := .X25) (r' := .X25) rfl).trans r0.x25,
    (Bus.mov_reg hma (r := .X26) (r' := .X26) rfl).trans r0.x26⟩
  have w176a := writeLoc hma 176 (by native_decide) (v := .load 1 24 8) (by native_decide)
    (inputWord h f0 h.memory (by decide : 24 + 8 ≤ 72))
  have w184a := writeLoc hma 184 (by native_decide) (v := .load 1 32 8) (by native_decide)
    (inputWord h f0 h.memory (by decide : 32 + 8 ≤ 72))
  have w192a := writeLoc hma 192 (by native_decide) (v := .load 1 40 8) (by native_decide)
    (inputWord h f0 h.memory (by decide : 40 + 8 ≤ 72))
  have w200a := writeLoc hma 200 (by native_decide) (v := .load 1 48 8) (by native_decide)
    (inputWord h f0 h.memory (by decide : 48 + 8 ≤ 72))
  have w208a := writeLoc hma 208 (by native_decide) (v := .load 1 56 8) (by native_decide)
    (inputWord h f0 h.memory (by decide : 56 + 8 ≤ 72))
  have w216a := writeLoc hma 216 (by native_decide) (v := .load 1 64 8) (by native_decide)
    (inputWord h f0 h.memory (by decide : 64 + 8 ≤ 72))
  have h11 : sa.data.regs.getXReg .X11 = wordOf m0.dmem (m0.regs.X2.toBitVec + BitVec.ofNat 64 16) :=
    UInt64.toBitVec_inj.mp ((hma.regs .X11 (.load 1 16 8) rfl).trans (inputWord h f0 h.memory (by native_decide)))
  refine at_pc pca ?_
  refine argBlock h fa h.memIndex.1 ra.x25 hbB.1 run_memIndex rfl (by native_decide) (by native_decide)
    fun sb fb hmb hsb pcb ↦ ?_
  have rb : Regs m0 sb.data := ⟨(Bus.mov_reg hmb (r := .X19) (r' := .X19) rfl).trans ra.x19,
    (Bus.mov_reg hmb (r := .X20) (r' := .X20) rfl).trans ra.x20,
    (Bus.mov_reg hmb (r := .X21) (r' := .X21) rfl).trans ra.x21,
    (Bus.mov_reg hmb (r := .X22) (r' := .X22) rfl).trans ra.x22,
    (Bus.mov_reg hmb (r := .X23) (r' := .X23) rfl).trans ra.x23,
    (Bus.mov_reg hmb (r := .X24) (r' := .X24) rfl).trans ra.x24,
    argReg hmb rfl,
    (Bus.mov_reg hmb (r := .X26) (r' := .X26) rfl).trans ra.x26⟩
  have w80b := writeLoc hmb 80 (by native_decide) (v := .lit 2) (y := 2) (by native_decide) rfl
  have w88b := writeLoc hmb 88 (by native_decide) (v := .lit 0) (y := 0) (by native_decide) rfl
  have w96b := writeLoc hmb 96 (by native_decide) (v := .lit 0) (y := 0) (by native_decide) rfl
  have w104b := writeLoc hmb 104 (by native_decide) (v := .load 1 0 8) (by native_decide)
    (inputWord h fa h.memIndex (by decide : 0 + 8 ≤ 24))
  have w112b := writeLoc hmb 112 (by native_decide) (v := .load 1 8 8) (by native_decide)
    (inputWord h fa h.memIndex (by decide : 8 + 8 ≤ 24))
  have w120b := writeLoc hmb 120 (by native_decide) (v := .load 1 16 8) (by native_decide)
    (inputWord h fa h.memIndex (by decide : 16 + 8 ≤ 24))
  have w176b := keepLoc hmb w176a (by native_decide) (by native_decide)
  have w184b := keepLoc hmb w184a (by native_decide) (by native_decide)
  have w192b := keepLoc hmb w192a (by native_decide) (by native_decide)
  have w200b := keepLoc hmb w200a (by native_decide) (by native_decide)
  have w208b := keepLoc hmb w208a (by native_decide) (by native_decide)
  have w216b := keepLoc hmb w216a (by native_decide) (by native_decide)
  refine at_pc pcb ?_
  refine argBlock h fb h.memCount.1 rb.x23 hbC.1 run_memCountPair rfl (by native_decide) (by native_decide)
    fun sc fc hmc hsc pcc ↦ ?_
  have rc : Regs m0 sc.data := ⟨(Bus.mov_reg hmc (r := .X19) (r' := .X19) rfl).trans rb.x19,
    (Bus.mov_reg hmc (r := .X20) (r' := .X20) rfl).trans rb.x20,
    (Bus.mov_reg hmc (r := .X21) (r' := .X21) rfl).trans rb.x21,
    (Bus.mov_reg hmc (r := .X22) (r' := .X22) rfl).trans rb.x22,
    argReg hmc rfl,
    (Bus.mov_reg hmc (r := .X24) (r' := .X24) rfl).trans rb.x24,
    (Bus.mov_reg hmc (r := .X25) (r' := .X25) rfl).trans rb.x25,
    (Bus.mov_reg hmc (r := .X26) (r' := .X26) rfl).trans rb.x26⟩
  have w128c := writeLoc hmc 128 (by native_decide) (v := .load 1 0 8) (by native_decide)
    (inputWord h fb h.memCount (by decide : 0 + 8 ≤ 24))
  have w136c := writeLoc hmc 136 (by native_decide) (v := .load 1 8 8) (by native_decide)
    (inputWord h fb h.memCount (by decide : 8 + 8 ≤ 24))
  have w80c := keepLoc hmc w80b (by native_decide) (by native_decide)
  have w88c := keepLoc hmc w88b (by native_decide) (by native_decide)
  have w96c := keepLoc hmc w96b (by native_decide) (by native_decide)
  have w104c := keepLoc hmc w104b (by native_decide) (by native_decide)
  have w112c := keepLoc hmc w112b (by native_decide) (by native_decide)
  have w120c := keepLoc hmc w120b (by native_decide) (by native_decide)
  have w176c := keepLoc hmc w176b (by native_decide) (by native_decide)
  have w184c := keepLoc hmc w184b (by native_decide) (by native_decide)
  have w192c := keepLoc hmc w192b (by native_decide) (by native_decide)
  have w200c := keepLoc hmc w200b (by native_decide) (by native_decide)
  have w208c := keepLoc hmc w208b (by native_decide) (by native_decide)
  have w216c := keepLoc hmc w216b (by native_decide) (by native_decide)
  refine at_pc pcc ?_
  refine argBlock h fc h.memory.1 rc.x24 hbD.1 run_memHead rfl (by native_decide) (by native_decide)
    fun sd fd hmd hsd pcd ↦ ?_
  have rd : Regs m0 sd.data := ⟨(Bus.mov_reg hmd (r := .X19) (r' := .X19) rfl).trans rc.x19,
    (Bus.mov_reg hmd (r := .X20) (r' := .X20) rfl).trans rc.x20,
    (Bus.mov_reg hmd (r := .X21) (r' := .X21) rfl).trans rc.x21,
    (Bus.mov_reg hmd (r := .X22) (r' := .X22) rfl).trans rc.x22,
    (Bus.mov_reg hmd (r := .X23) (r' := .X23) rfl).trans rc.x23,
    argReg hmd rfl,
    (Bus.mov_reg hmd (r := .X25) (r' := .X25) rfl).trans rc.x25,
    (Bus.mov_reg hmd (r := .X26) (r' := .X26) rfl).trans rc.x26⟩
  have h10 : sd.data.regs.getXReg .X10 = wordOf m0.dmem (m0.regs.X2.toBitVec + BitVec.ofNat 64 0) :=
    UInt64.toBitVec_inj.mp ((hmd.regs .X10 (.load 1 0 8) rfl).trans (inputWord h fc h.memory (by native_decide)))
  have h8 : sd.data.regs.getXReg .X8 = wordOf m0.dmem (m0.regs.X2.toBitVec + BitVec.ofNat 64 8) :=
    UInt64.toBitVec_inj.mp ((hmd.regs .X8 (.load 1 8 8) rfl).trans (inputWord h fc h.memory (by native_decide)))
  have w80d := keepLoc hmd w80c (by native_decide) (by native_decide)
  have w88d := keepLoc hmd w88c (by native_decide) (by native_decide)
  have w96d := keepLoc hmd w96c (by native_decide) (by native_decide)
  have w104d := keepLoc hmd w104c (by native_decide) (by native_decide)
  have w112d := keepLoc hmd w112c (by native_decide) (by native_decide)
  have w120d := keepLoc hmd w120c (by native_decide) (by native_decide)
  have w128d := keepLoc hmd w128c (by native_decide) (by native_decide)
  have w136d := keepLoc hmd w136c (by native_decide) (by native_decide)
  have w176d := keepLoc hmd w176c (by native_decide) (by native_decide)
  have w184d := keepLoc hmd w184c (by native_decide) (by native_decide)
  have w192d := keepLoc hmd w192c (by native_decide) (by native_decide)
  have w200d := keepLoc hmd w200c (by native_decide) (by native_decide)
  have w208d := keepLoc hmd w208c (by native_decide) (by native_decide)
  have w216d := keepLoc hmd w216c (by native_decide) (by native_decide)
  refine at_pc pcd ?_
  refine argBlock h fd h.memCount.1 rd.x23 hbD.2 run_memCountRest rfl (by native_decide) (by native_decide)
    fun se fe hme hse pce ↦ ?_
  have re : Regs m0 se.data := ⟨(Bus.mov_reg hme (r := .X19) (r' := .X19) rfl).trans rd.x19,
    (Bus.mov_reg hme (r := .X20) (r' := .X20) rfl).trans rd.x20,
    (Bus.mov_reg hme (r := .X21) (r' := .X21) rfl).trans rd.x21,
    (Bus.mov_reg hme (r := .X22) (r' := .X22) rfl).trans rd.x22,
    argReg hme rfl,
    (Bus.mov_reg hme (r := .X24) (r' := .X24) rfl).trans rd.x24,
    (Bus.mov_reg hme (r := .X25) (r' := .X25) rfl).trans rd.x25,
    (Bus.mov_reg hme (r := .X26) (r' := .X26) rfl).trans rd.x26⟩
  have w144e := writeLoc hme 144 (by native_decide) (v := .load 1 16 8) (by native_decide)
    (inputWord h fd h.memCount (by decide : 16 + 8 ≤ 24))
  have w152e := writeLoc hme 152 (by native_decide) (v := .reg .X10) (by native_decide)
    (show (Sym.reg .X10).eval _ = (wordOf m0.dmem (m0.regs.X2.toBitVec + BitVec.ofNat 64 0)).toBitVec by
      rw [Sym.eval, Env.ofMachine_regs, h10])
  have w160e := writeLoc hme 160 (by native_decide) (v := .reg .X8) (by native_decide)
    (show (Sym.reg .X8).eval _ = (wordOf m0.dmem (m0.regs.X2.toBitVec + BitVec.ofNat 64 8)).toBitVec by
      rw [Sym.eval, Env.ofMachine_regs, h8])
  have w168e := writeLoc hme 168 (by native_decide) (v := .reg .X11) (by native_decide)
    (show (Sym.reg .X11).eval _ = (wordOf m0.dmem (m0.regs.X2.toBitVec + BitVec.ofNat 64 16)).toBitVec by
      rw [Sym.eval, Env.ofMachine_regs, ((Bus.mov_reg hmd rfl).trans ((Bus.mov_reg hmc rfl).trans ((Bus.mov_reg hmb rfl).trans h11)))])
  have w80e := keepLoc hme w80d (by native_decide) (by native_decide)
  have w88e := keepLoc hme w88d (by native_decide) (by native_decide)
  have w96e := keepLoc hme w96d (by native_decide) (by native_decide)
  have w104e := keepLoc hme w104d (by native_decide) (by native_decide)
  have w112e := keepLoc hme w112d (by native_decide) (by native_decide)
  have w120e := keepLoc hme w120d (by native_decide) (by native_decide)
  have w128e := keepLoc hme w128d (by native_decide) (by native_decide)
  have w136e := keepLoc hme w136d (by native_decide) (by native_decide)
  have w176e := keepLoc hme w176d (by native_decide) (by native_decide)
  have w184e := keepLoc hme w184d (by native_decide) (by native_decide)
  have w192e := keepLoc hme w192d (by native_decide) (by native_decide)
  have w200e := keepLoc hme w200d (by native_decide) (by native_decide)
  have w208e := keepLoc hme w208d (by native_decide) (by native_decide)
  have w216e := keepLoc hme w216d (by native_decide) (by native_decide)
  rw [NativeRustcVm.addr_add_zero] at w104e w128e
  have hm0 : (mem m0).toList =
      [ewOf m0.dmem (m0.regs.X2.toBitVec + 0#64), ewOf m0.dmem (m0.regs.X2.toBitVec + 24#64),
        ewOf m0.dmem (m0.regs.X2.toBitVec + 48#64)] := rfl
  have ht : memTerms m0 =
      [sepMemW, inp m0 m0.regs.X3, inp m0 m0.regs.X7,
        ewOf m0.dmem (m0.regs.X2.toBitVec + 0#64), ewOf m0.dmem (m0.regs.X2.toBitVec + 24#64),
        ewOf m0.dmem (m0.regs.X2.toBitVec + 48#64)] := by
    unfold memTerms
    rw [hm0]
    rfl
  have hbuf : EWsAt se.data.dmem (loc m0 80) (memTerms m0) := by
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
  have hx0 : (sa.data.regs.getXReg .X0).toBitVec = out m0 24 := by
    have e := hma.regs .X0 (.bin .add .W64 (.reg .X19) (.lit 24)) rfl
    simpa [Sym.eval, BinOp.apply, Env.ofMachine_regs, r0.x19, out] using e
  have hx1 : sa.data.regs.getXReg .X1 = m0.regs.X1 := (Bus.mov_reg hma (r := .X1) (r' := .X21) rfl).trans r0.x21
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
  have hfp' := keepOutput h (keepOutput h (keepOutput h (keepOutput h (keepOutput h hfp (by native_decide) hsa)
      (by native_decide) hsb) (by native_decide) hsc) (by native_decide) hsd) (by native_decide) hse
  exact dotOut h hd fe harg (by native_decide) (by native_decide) (by native_decide) hbuf (len_memTerms _) h0 (by native_decide) pce
    fun m' f ans cs hs ↦ cont m' f (re.call cs) (keepDot h fe hs hfp' (by native_decide) (fun i hi hq ↦ by
      have hn := h.output.1.2
      have hB (j : Nat) (hj : j < 72) : (out m0 j).toNat = m0.regs.X0.toBitVec.toNat + j :=
        NativeRustcVm.toNat_add_ofNat (by unfold NoWrap at hn; omega)
      rw [NativeRustcVm.addr_add_add, Nat.zero_add, Sym.inRange_iff (by rw [hB 24 (by native_decide)]; unfold NoWrap at hn; omega),
        hB 24 (by native_decide), hB i (by omega)] at hq
      omega)) ans

end
end NativeRustcVmArm.Bus.Fingerprints
