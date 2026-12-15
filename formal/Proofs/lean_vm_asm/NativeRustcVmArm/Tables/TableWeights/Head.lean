module

public import NativeRustcVmArm.Tables.TableWeights.Turn

/-! Read the challenge's upper two limbs; read the equality coordinate only in the in-bounds
branch. These blocks leave the weights untouched and choose the two high limbs of the equality
factor, plus its low-limb adjustment. -/

namespace NativeRustcVmArm.Tables.TableWeights

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.TableWeights NativeVm.Model

public section

variable [Host] {m0 : MachineData} {k : Nat}

private theorem keepHead {c : Nat} {d d' : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}
    (hst : StackOk m0 tableWeightsStack) (p : Head m0 c d)
    (hm : Match (EnvAt m0 d rs) S d') (hwf : (EnvAt m0 d rs).WF)
    (kl : KeepsLive S) (kc : KeepsCfg S) (kw : KeepsWeights S)
    (x19 : S.reg .X19 = some (.reg .X19)) (x22 : S.reg .X22 = some (.reg .X22))
    (x20 : rg d' .X20 = rg d .X20) (x21 : rg d' .X21 = rg d .X21) : Head m0 c d' := by
  have hf := p.live.keepBlock hst hm hwf kl
  exact ⟨p.lt, hf, p.cfg.keepBlock hm hwf kc (hm.regs .X19 _ x19),
    ⟨x20.trans p.cursor.x20, x21.trans p.cursor.x21, (hm.regs .X22 _ x22).trans p.cursor.x22⟩,
    p.weights.keepBlock hf hst hm hwf kw⟩

/-- The factor block starts with the challenge's second and third limbs in X24 and X23. -/
theorem adjust (hp : Placed code k) (hst : StackOk m0 tableWeightsStack)
    (hs : SliceOk m0 m0.regs.X4 m0.regs.X5 tableWeightsStack)
    (he : SliceOk m0 m0.regs.X2 m0.regs.X3 tableWeightsStack)
    {c : Nat} {st : MachineState} (pc : st.pc = Host.addrOf (k + b10Offset)) (p : Head m0 c st.data)
    {R : MachineState → Prop}
    (cont : ∀ u, u.pc = Host.addrOf (k + b3Offset) → Head m0 c u.data → Adj m0 c u.data →
      Eventually (step1 Host.exe) R u) : Eventually (step1 Host.exe) R st := by
  obtain ⟨hr, ha⟩ := read_coord hs p.lt
  let env := EnvAt m0 st.data [(off (pt m0) (24 * c), 24)]
  have hwf : env.WF := wfRead hst p.live.frame.kept (pointIn hst p.live hr ha).1 ha
  have hpt := coordAt hst p.live hs p.lt
  have hz : env.load 0 72 8 = rg m0 .X3 :=
    (load_fw 72).trans (p.live.fields (72, rg m0 .X3) (by right; left))
  have hc64 : c < 2 ^ 64 := p.lt.trans m0.regs.X5.toNat_lt
  have test : (SBool.cmp .ult .W64 (.reg .X22) (.load 0 72 8)).eval env =
      decide (c < m0.regs.X3.toNat) := by
    change CmpOp.apply .ult .W64 (rg st.data .X22) (env.load 0 72 8) = _
    rw [p.cursor.x22, hz, wordIndex hc64]
    rfl
  refine exec_at (infix_of b10_in_code (by simp [b10]) hp) run_b10 hwf pc (matchPoint hst p.live p.cursor)
    fun v hv pcv ↦ ?_
  have x20 : rg v.data .X20 = rg st.data .X20 :=
    (hv.regs .X20 (.ptr 1 0) rfl).trans ((eval_ptr (i := 1) rfl).trans p.cursor.x20.symm)
  have hvp := keepHead hst p hv hwf (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl x20 (hv.regs .X21 _ rfl)
  have x24 : rg v.data .X24 = (ch m0 c).c1.toBitVec :=
    (hv.regs .X24 (.load 1 8 8) rfl).trans (inputLoad (m0 := m0) hpt 1)
  have x23 : rg v.data .X23 = (ch m0 c).c2.toBitVec :=
    (hv.regs .X23 (.load 1 16 8) rfl).trans (inputLoad (m0 := m0) hpt 2)
  simp only [PcOk, test] at pcv
  by_cases h : c < m0.regs.X3.toNat
  · have pc2 : v.pc = Host.addrOf (k + b2Offset) := by
      simpa only [h, decide_true, ↓reduceIte, hp.label (j := b2Offset) label_2_at] using pcv
    obtain ⟨hre, hae⟩ := read_coord he h
    let ee := EnvAt m0 v.data [(off (ep m0) (24 * c), 24)]
    have hwe : ee.WF := wfRead hst hvp.live.frame.kept (pointIn hst hvp.live hre hae).1 hae
    have hew := coordAt hst hvp.live he h
    refine exec_at (infix_of b2_in_code (by simp [b2]) hp) run_b2 hwe pc2 (matchEq hst hvp.live hvp.cursor)
      fun u hu pcu ↦ ?_
    have a0 : ee.load 1 0 8 = ((E m0).getD c 0).c0.toBitVec := inputLoad (m0 := m0) hew 0
    have a1 : ee.load 1 8 8 = ((E m0).getD c 0).c1.toBitVec := inputLoad (m0 := m0) hew 1
    have a2 : ee.load 1 16 8 = ((E m0).getD c 0).c2.toBitVec := inputLoad (m0 := m0) hew 2
    have x21 : rg u.data .X21 = rg v.data .X21 := by
      refine (hu.regs .X21 (.ptr 1 16) rfl).trans ?_
      change off (off (ep m0) (24 * c)) 16 = rg v.data .X21
      rw [hvp.cursor.x21, off_off]
    have hup := keepHead hst hvp hu hwe (by decide +kernel) (by decide +kernel) (by decide +kernel)
      rfl rfl (hu.regs .X20 _ rfl) x21
    simp only [PcOk] at pcu
    refine cont u (pcu.trans (by rw [Nat.add_assoc, b2_next])) hup
      ⟨?_, (hu.regs .X24 _ rfl).trans x24, (hu.regs .X23 _ rfl).trans x23, ?_, ?_⟩
    · have h8 := hu.regs .X8 _ rfl
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at h8
      change rg u.data .X8 = ee.load 1 0 8 ^^^ 1#64 at h8
      rw [h8, a0, adj_c0, BitVec.xor_comm]
    · have h25 := hu.regs .X25 _ rfl
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at h25
      change rg u.data .X25 = ee.load 1 8 8 ^^^ rg v.data .X24 at h25
      rw [h25, a1, x24, fac_c1]
    · have h26 := hu.regs .X26 _ rfl
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at h26
      change rg u.data .X26 = ee.load 1 16 8 ^^^ rg v.data .X23 at h26
      rw [h26, a2, x23, fac_c2]
  · have pc11 : v.pc = Host.addrOf (k + b11Offset) := by
      simpa only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b10_next] using pcv
    have hwv := wfFrame hst hvp.live.frame.kept
    refine exec_at (infix_of b11_in_code (by simp [b11]) hp) run_b11 hwv pc11
      (matchFrame hst hvp.live.frame) fun u hu pcu ↦ ?_
    have hup := keepHead hst hvp hu hwv (by decide +kernel) (by decide +kernel) (by decide +kernel)
      rfl rfl (hu.regs .X20 _ rfl) (hu.regs .X21 _ rfl)
    simp only [PcOk] at pcu
    have he0 := E_none (m0 := m0) h
    refine cont u (pcu.trans (hp.label label_3_at)) hup
      ⟨?_, (hu.regs .X24 _ rfl).trans x24, (hu.regs .X23 _ rfl).trans x23, ?_, ?_⟩
    · rw [adj_c0, he0]
      exact hu.regs .X8 (.lit 1) rfl
    · rw [fac_c1, he0, show (0 : EW).c1.toBitVec = 0#64 by rfl, BitVec.zero_xor]
      exact (hu.regs .X25 (.reg .X24) rfl).trans x24
    · rw [fac_c2, he0, show (0 : EW).c2.toBitVec = 0#64 by rfl, BitVec.zero_xor]
      exact (hu.regs .X26 (.reg .X23) rfl).trans x23

end
end NativeRustcVmArm.Tables.TableWeights
