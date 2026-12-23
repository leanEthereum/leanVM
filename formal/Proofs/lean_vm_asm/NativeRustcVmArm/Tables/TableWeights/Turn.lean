module

public import NativeRustcVmArm.Tables.TableWeights.Mid

/-! Multiplications for weights 1 through 5, after the first product. Each call site has the
same contract, checked against its own instruction block, including weight 5's register height. -/

namespace NativeRustcVmArm.Tables.TableWeights

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.TableWeights NativeVm.Model

@[expose] public section

abbrev Copies (S : SState) (j : Nat) : Prop := KeepsLive S ∧ KeepsCfg S ∧ StoresPrev j S

abbrev MulBlock (S : SState) (j : Fin 6) : Prop :=
  Copies S j ∧ CallPtrs j S ∧ KeepsCursor S ∧ KeepsFactors S ∧ S.reg .X19 = some (.ptr 0 80) ∧
  ∀ l : Fin 3, wload S (factorOff + 8 * l.val) = selectSym j l

end

public section

variable [Host] {m0 : MachineData} {k : Nat}

theorem copyPrev {c prev : Nat} {d d' : MachineData} {S : SState}
    (hst : StackOk m0 tableWeightsStack) (p : Turn m0 c prev d)
    (hf : Live m0 d') (hm : Match (EnvAt m0 d) S d') (hwf : (EnvAt m0 d).WF)
    (hk : StoresPrev (prev + 1) S) : Weights m0 c (prev + 1) d' := by
  refine weightsBlock (fmap hst hf.frame.kept) fun i l ↦ ?_
  have he : weightOff i + 8 * l.val + 8 ≤ F := by
    change 80 + 24 * i.val + 8 * l.val + 8 ≤ 368
    have := i.isLt
    have := l.isLt
    omega
  rw [wordAfter hm hwf he, hk i l, Sym.eval, load_fw]
  by_cases hi : i.val = prev
  · simp only [hi, Nat.lt_succ_self, ↓reduceIte]
    exact fw_ewAt p.product l
  · have hf' : ¬ i.val + 1 = prev + 1 := by omega
    have ht : i.val < prev + 1 ↔ i.val < prev := by omega
    simp only [hf', ↓reduceIte, ht]
    exact fw_ewAt (p.weights i) l

theorem mulPtrs {d d' : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState} {j : Fin 6}
    (hm : Match (EnvAt m0 d rs) S d') (hp : CallPtrs j S) :
    rg d' .X0 = off (fb m0) productOff ∧ rg d' .X1 = off (fb m0) (weightOff j) ∧
      rg d' .X2 = off (fb m0) factorOff := by
  refine ⟨hm.regs _ _ hp.1, ?_, hm.regs _ _ hp.2.2⟩
  have hx := hm.regs .X1 _ hp.2.1
  change rg d' .X1 = fb m0 + BitVec.ofInt 64 (↑(weightOff j) : Int) at hx
  rw [BitVec.ofInt_natCast] at hx
  exact hx

private theorem nextMul (hmul : MulSpec) (hst : StackOk m0 tableWeightsStack)
    {c : Nat} (hc : c < n m0) (j : Fin 6) (hj : 0 < j.val) {st : MachineState}
    (p : Turn m0 c (j.val - 1) st.data) {b : List Directive} {o : Nat}
    (hb : b.IsInfixAt Host.prog o) (pc : st.pc = Host.addrOf o) {S : SState}
    (run : exec b mulS = some (S, .call NativeRustcVmArm.Vm.EWMul.entryLabel)) (cert : MulBlock S j)
    {R : MachineState → Prop}
    (cont : ∀ u, u.pc = Host.addrOf (o + b.length) → Turn m0 c j u.data → Eventually (step1 Host.exe) R u) :
    Eventually (step1 Host.exe) R st := by
  have hwf := wfFrame hst p.live.frame.kept
  refine exec_at hb run hwf pc (matchMul hst p.live p.cfg) fun v hm hp ↦ ?_
  obtain ⟨⟨kl, kc, kw⟩, kr, ki, kf, k19, ks⟩ := cert
  have f := p.live.keepBlock hst hm hwf kl
  have cfg := p.cfg.keepBlock hm hwf kc ((hm.regs .X19 _ k19).trans p.cfg.x19.symm)
  have hi := p.cursor.keepBlock hm ki
  have hf := p.factors.keepBlock hm kf
  have hprev : j.val - 1 + 1 = j.val := by omega
  have hweights := copyPrev hst p f hm hwf (hprev.symm ▸ kw)
  rw [hprev] at hweights
  have hc64 : c < 2 ^ 64 := hc.trans m0.regs.X5.toNat_lt
  have hfac := ewAt_fw (fmap hst f.frame.kept) (o := factorOff) (by decide : factorOff + 24 ≤ F)
    (v := if c < (H m0).getD j 0 then fac m0 c else ch m0 c) fun l ↦ by
      have hb : factorOff + 8 * l.val + 8 ≤ F := by
        change 248 + 8 * l.val + 8 ≤ 368
        have := l.isLt
        omega
      rw [wordAfter hm hwf hb, ks l]
      exact select_eval hc64 p.cfg p.cursor p.factors j l
  obtain ⟨x0, x1, x2⟩ := mulPtrs hm kr
  exact callMul hmul hst hc j hp f cfg hi hf hweights x0 x1 x2 hfac cont

/-- The suffix of the unrolled multiplications, after the product of weight zero. -/
theorem restMul (hp : Placed code k) (hmul : MulSpec) (hst : StackOk m0 tableWeightsStack)
    {c : Nat} (hc : c < n m0) {st : MachineState} (pc : st.pc = Host.addrOf (k + b4Offset))
    (p : Turn m0 c 0 st.data) {R : MachineState → Prop}
    (cont : ∀ u, u.pc = Host.addrOf (k + b9Offset) → Turn m0 c 5 u.data → Eventually (step1 Host.exe) R u) :
    Eventually (step1 Host.exe) R st := by
  refine nextMul hmul hst hc (1 : Fin 6) (by native_decide) p
    (infix_of b4_in_code (by simp [b4]) hp) pc run_b4 (by native_decide) fun u pcu hu ↦ ?_
  refine nextMul hmul hst hc (2 : Fin 6) (by native_decide) hu
    (infix_of b5_in_code (by simp [b5]) hp) (pcu.trans (by rw [Nat.add_assoc, b4_next]))
    run_b5 (by native_decide) fun v pcv hv ↦ ?_
  refine nextMul hmul hst hc (3 : Fin 6) (by native_decide) hv
    (infix_of b6_in_code (by simp [b6]) hp) (pcv.trans (by rw [Nat.add_assoc, b5_next]))
    run_b6 (by native_decide) fun w pcw hw ↦ ?_
  refine nextMul hmul hst hc (4 : Fin 6) (by native_decide) hw
    (infix_of b7_in_code (by simp [b7]) hp) (pcw.trans (by rw [Nat.add_assoc, b6_next]))
    run_b7 (by native_decide) fun x pcx hx ↦ ?_
  refine nextMul hmul hst hc (5 : Fin 6) (by native_decide) hx
    (infix_of b8_in_code (by simp [b8]) hp) (pcx.trans (by rw [Nat.add_assoc, b7_next]))
    run_b8 (by native_decide) fun y pcy hy ↦ ?_
  exact cont y (pcy.trans (by rw [Nat.add_assoc, b8_next])) hy

end
end NativeRustcVmArm.Tables.TableWeights
