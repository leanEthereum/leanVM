module

public import NativeRustcVmArm.Tables.TableWeights.Head

/-! Read the low limb and call the first multiplication; write the final product back and
advance the equality cursor. The point cursor already advanced at the first call. -/

namespace NativeRustcVmArm.Tables.TableWeights

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.TableWeights NativeVm.Model

@[expose] public section

abbrev Finished (m0 d : MachineData) : Prop := Live m0 d ∧ Weights m0 (n m0) 0 d

def firstFac (l : Fin 3) : Sym :=
  .ite (.cmp .ult .W64 (.reg .X22) (.load 0 56 8))
    (if l.val = 0 then .bin .eor .W64 (.reg .X8) (.load 1 0 8) else .reg (factorReg l))
    (if l.val = 0 then .load 1 0 8 else .reg (challengeReg l))

end

public section

variable [Host] {m0 : MachineData} {k : Nat}

/-- `b3` reads the challenge's low limb, advances the point cursor and starts the turn. -/
theorem firstMul (hp : Placed code k) (hmul : MulSpec) (hst : StackOk m0 tableWeightsStack)
    (hs : SliceOk m0 m0.regs.X4 m0.regs.X5 tableWeightsStack)
    {c : Nat} {st : MachineState} (pc : st.pc = Host.addrOf (k + b3Offset))
    (p : Head m0 c st.data) (a : Adj m0 c st.data) {R : MachineState → Prop}
    (cont : ∀ u, u.pc = Host.addrOf (k + b4Offset) → Turn m0 c 0 u.data → Eventually (step1 Host.exe) R u) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hr, ha⟩ := read_coord hs p.lt
  let env := EnvAt m0 st.data [(off (pt m0) (24 * c), 24)]
  have hwf : env.WF := wfRead hst p.live.frame.kept (pointIn hst p.live hr ha).1 ha
  have hpt := coordAt hst p.live hs p.lt
  have v0 : env.load 1 0 8 = (ch m0 c).c0.toBitVec := inputLoad (m0 := m0) hpt 0
  have ve : (.bin .eor .W64 (.reg .X8) (.load 1 0 8) : Sym).eval env = (fac m0 c).c0.toBitVec := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    change rg st.data .X8 ^^^ env.load 1 0 8 = _
    rw [a.x8, v0, fac_c0]
  have hc64 : c < 2 ^ 64 := p.lt.trans m0.regs.X5.toNat_lt
  have ht : (SBool.cmp .ult .W64 (.reg .X22) (.load 0 56 8)).eval env =
      decide (c < (H m0).getD 0 0) := by
    change CmpOp.apply .ult .W64 (rg st.data .X22) (env.load 0 56 8) = _
    rw [p.cursor.x22, show env.load 0 56 8 = hword m0 0 from height_eval p.cfg 0,
      wordIndex hc64, H_getD (by decide : 0 < 6)]
  have sel (l : Fin 3) : (firstFac l).eval env =
      (limb (if c < (H m0).getD 0 0 then fac m0 c else ch m0 c) l).toBitVec := by
    unfold firstFac
    rw [Sym.eval, ht]
    by_cases h : c < (H m0).getD 0 0
    · simp only [h, decide_true, ↓reduceIte]
      fin_cases l
      · exact ve
      · exact a.x25
      · exact a.x26
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      fin_cases l
      · exact v0
      · exact a.x24
      · exact a.x23
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) run_b3 hwf pc (matchPoint hst p.live p.cursor)
    fun v hv pcv ↦ ?_
  have hf := p.live.keepBlock hst hv hwf (by decide +kernel)
  have cfg := p.cfg.keepBlock hv hwf (by decide +kernel) (hv.regs .X19 _ rfl)
  have weights := p.weights.keepBlock hf hst hv hwf (by decide +kernel)
  have cursor : Cursor m0 c (c + 1) v.data := by
    refine ⟨?_, (hv.regs .X21 _ rfl).trans p.cursor.x21, (hv.regs .X22 _ rfl).trans p.cursor.x22⟩
    refine (hv.regs .X20 (.ptr 1 24) rfl).trans ?_
    change off (off (pt m0) (24 * c)) 24 = off (pt m0) (24 * (c + 1))
    rw [off_off, Nat.mul_succ]
  have factors : Factors m0 c v.data :=
    ⟨(hv.regs .X27 (.load 1 0 8) rfl).trans v0, (hv.regs .X24 _ rfl).trans a.x24,
      (hv.regs .X23 _ rfl).trans a.x23, (hv.regs .X28 _ rfl).trans ve,
      (hv.regs .X25 _ rfl).trans a.x25, (hv.regs .X26 _ rfl).trans a.x26⟩
  have ksel : ∀ l : Fin 3, wload (after b3 pointS) (factorOff + 8 * l.val) = firstFac l := by
    decide +kernel
  have hfac := ewAt_fw (fmap hst hf.frame.kept) (o := factorOff) (by decide : factorOff + 24 ≤ F)
    (v := if c < (H m0).getD 0 0 then fac m0 c else ch m0 c) fun l ↦ by
      have hl := l.isLt
      have hof : factorOff + 8 * l.val + 8 ≤ F := by change 248 + 8 * l.val + 8 ≤ 368; omega
      rw [wordAfter hv hwf hof, ← after_eq run_b3, ksel l, sel l]
  obtain ⟨hx0, hx1, hx2⟩ := mulPtrs hv (j := 0) (by decide +kernel)
  exact callMul hmul hst p.lt 0 pcv hf cfg cursor factors weights hx0 hx1 hx2 hfac
    fun u pcu pu ↦ cont u (pcu.trans (by rw [Nat.add_assoc, b3_next])) pu

/-- `b9` stores the sixth product, then either repeats the turn or goes to the copy-out. -/
theorem closeTurn (hp : Placed code k) (hst : StackOk m0 tableWeightsStack)
    (hs : SliceOk m0 m0.regs.X4 m0.regs.X5 tableWeightsStack)
    {c : Nat} (hc : c < n m0) {st : MachineState} (pc : st.pc = Host.addrOf (k + b9Offset))
    (p : Turn m0 c 5 st.data) {R : MachineState → Prop}
    (again : ∀ u, u.pc = Host.addrOf (k + b10Offset) → Head m0 (c + 1) u.data → Eventually (step1 Host.exe) R u)
    (finish : ∀ u, u.pc = Host.addrOf (k + b12Offset) → Finished m0 u.data → Eventually (step1 Host.exe) R u) :
    Eventually (step1 Host.exe) R st := by
  have hwf := wfFrame hst p.live.frame.kept
  have hn : 24 * n m0 ≤ 2 ^ 64 := by
    have hl := hs.1.2
    change (pt m0).toNat + 24 * n m0 ≤ 2 ^ 64 at hl
    omega
  have hn' : 24 * n m0 < 2 ^ 64 := by omega
  have cmp : (SBool.cmp .eq .W64 (.reg .X20) (.load 0 64 8)).eval (EnvAt m0 st.data) =
      decide (c + 1 = n m0) := by
    change CmpOp.apply .eq .W64 (rg st.data .X20) ((EnvAt m0 st.data).load 0 64 8) = _
    rw [p.cursor.x20, load_fw, p.cfg.fields (64, endPt m0) (by simp [setup])]
    apply Bool.eq_iff_iff.mpr
    simp only [CmpOp.apply, low_W64, off, beq_iff_eq, decide_eq_true_eq]
    rw [BitVec.add_right_inj, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn', Nat.mod_eq_of_lt (by omega : 24 * (c + 1) < 2 ^ 64)]
    omega
  refine exec_at (infix_of b9_in_code (by simp [b9]) hp) run_b9 hwf pc (matchMul hst p.live p.cfg)
    fun u hm pcu ↦ ?_
  have f := p.live.keepBlock hst hm hwf (by decide +kernel)
  have w := copyPrev hst p f hm hwf (by decide +kernel)
  have cfg := p.cfg.keepBlock hm hwf (by decide +kernel)
    ((hm.regs .X19 (.ptr 0 80) rfl).trans p.cfg.x19.symm)
  simp only [PcOk, cmp] at pcu
  by_cases h : c + 1 = n m0
  · have pc' : u.pc = Host.addrOf (k + b12Offset) := by
      simpa only [h, decide_true, ↓reduceIte, hp.label (j := b12Offset) label_6_at] using pcu
    refine finish u pc' ⟨f, fun i ↦ ?_⟩
    have hi := i.isLt
    rw [← h]
    simpa only [hi, ↓reduceIte, Nat.not_lt_zero] using w i
  · have pc' : u.pc = Host.addrOf (k + b10Offset) := by
      simpa only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b9_next] using pcu
    refine again u pc' ⟨by omega, f, cfg,
      ⟨(hm.regs .X20 _ rfl).trans p.cursor.x20, ?_, ?_⟩, fun i ↦ ?_⟩
    · have he := hm.regs .X21 _ rfl
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at he
      change rg u.data .X21 = rg st.data .X21 + 24#64 at he
      rw [he, p.cursor.x21]
      change off (off (ep m0) (24 * c + 16)) 24 = off (ep m0) (24 * (c + 1) + 16)
      rw [off_off, Nat.mul_succ, show 24 * c + 16 + 24 = 24 * c + 24 + 16 by omega]
    · have he := hm.regs .X22 _ rfl
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at he
      change rg u.data .X22 = rg st.data .X22 + 1#64 at he
      rw [he, p.cursor.x22, BitVec.ofNat_add]
    · have hi := i.isLt
      simpa only [hi, ↓reduceIte, Nat.not_lt_zero] using w i

end
end NativeRustcVmArm.Tables.TableWeights
