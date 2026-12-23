module

public import NativeRustcVmArm.Whir.EachRowOfFinalLevel.IterC

namespace NativeRustcVmArm.Whir.EachRowOfFinalLevel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.EachRowOfFinalLevel NativeVm.Model
open NativeRustcVm.Transcript (OptEWAt off off_off)
open EachRow (frameEnv frameWf frameMatch loadEW)

public section

variable [Host] {k : Nat} {m d : MachineData} {a : NativeRustcVm.Region} {q : BitVec 64}
variable {rows : RowsW} {mu j : Nat} {query : UInt64} {v w : EW} {Q : MachineState → Prop}

omit [Host] in
private theorem wordBEq (a b : UInt64) : (a.toBitVec == b.toBitVec) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, UInt64.toBitVec_inj]

private theorem limbsKeep {S : SState} {d' : MachineData} {env : Env} (h : Limbs v d)
    (hm : Match env S d') (he : ∀ r ∈ ([.X28, .X21, .X23] : List XReg),
      S.reg r = some (.reg r))
    (henv : ∀ r, env.regs r = (d.regs.getXReg r).toBitVec) : Limbs v d' := by
  refine ⟨?_, ?_, ?_⟩
  · have h' := hm.regs .X28 (.reg .X28) (he _ (by simp))
    sym_simp at h'
    exact (h'.trans (henv _)).trans h.low
  · have h' := hm.regs .X21 (.reg .X21) (he _ (by simp))
    sym_simp at h'
    exact (h'.trans (henv _)).trans h.mid
  · have h' := hm.regs .X23 (.reg .X23) (he _ (by simp))
    sym_simp at h'
    exact (h'.trans (henv _)).trans h.high

omit [Host] in
private theorem resultWords (h : OptEWAt d.dmem (loc m 2368) (some w)) :
    let E := frameEnv m d frameBytes
    E.load 0 2368 8 = 1#64 ∧ E.load 0 2376 8 = w.c0.toBitVec ∧
      E.load 0 2384 8 = w.c1.toBitVec ∧ E.load 0 2392 8 = w.c2.toBitVec := by
  intro E
  have hw : NativeRustcVm.EWAt E.mem0 (off (E.base 0) 2376) w := by
    change NativeRustcVm.EWAt d.dmem (loc m 2376) w
    rw [show loc m 2376 = off (loc m 2368) 8 from (off_off (fb m) 2368 8).symm]
    exact h.2
  exact ⟨load_word h.1, loadEW hw⟩

private theorem testLimb (hp : Placed code k) (pre : EachRowFinalPre a q rows mu m)
    {b : List Directive} {o lit : Nat} {x : XReg} {word got : UInt64} {S : SState}
    (hk : b.IsInfixAt code o) (hb : b ≠ [])
    (hrun : exec b frameS = some (S, .cond (.not (.cmp .eq .W64 (.reg x) (.load 0 lit 8))) label_7))
    (hkeep : keepsRegs frameS S liveRegs = true) (hmem : S.mem = [])
    (hregs : ∀ r ∈ ([.X28, .X21, .X23] : List XReg), S.reg r = some (.reg r))
    (h : Live m j query d) (hv : Limbs v d) (hw : OptEWAt d.dmem (loc m 2368) (some w))
    (hx : (d.regs.getXReg x).toBitVec = got.toBitVec)
    (hy : (frameEnv m d frameBytes).load 0 lit 8 = word.toBitVec)
    (bad : ∀ d', Live m j query d' → (got == word) = false →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b13Offset)⟩)
    (ok : ∀ d', Live m j query d' → Limbs v d' → OptEWAt d'.dmem (loc m 2368) (some w) →
      (got == word) = true → Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + o + b.length)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + o)⟩ := by
  have hwf := frameWf h.fr pre.1.1 stackFrame
  have hm := frameMatch h.fr pre.1.1 stackFrame rfl
  refine exec_then (hk.trans hp.1 hb) hrun hwf hm fun s hm' pc ↦ ?_
  have hf := h.block hm hm' hwf rfl hkeep hmem
  have hd : s.data.dmem = d.dmem := hm'.dmem_eq hwf hmem
  have hv' := limbsKeep hv hm' hregs (fun _ ↦ rfl)
  simp only [PcOk] at pc
  sym_simp at pc
  rw [Env.ofMachine_regs, hx, hy, wordBEq] at pc
  cases he : got == word with
  | false =>
    have he' : s.pc = Labels.label label_7 := by simpa [he] using pc
    exact atPC (he'.trans (hp.label label_7_at)) (bad _ hf he)
  | true =>
    have he' : s.pc = Host.addrOf (k + o + b.length) := by simpa [he] using pc
    exact atPC he' (ok _ hf hv' (hd.symm ▸ hw) he)

private theorem highLimb (hp : Placed code k) (pre : EachRowFinalPre a q rows mu m)
    (h : Live m j query d) (hv : Limbs v d) (hw : OptEWAt d.dmem (loc m 2368) (some w))
    (hj : j < n m) (h0 : (v.c0 == w.c0) = true) (h1 : (v.c1 == w.c1) = true)
    (bad : ∀ d', Live m j query d' → (v == w) = false →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b13Offset)⟩)
    (ok : ∀ d', Live m j query d' → d'.regs.X8.toBitVec = remain m (j + 1) → (v == w) = true →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b2Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b12Offset)⟩ := by
  have hwf := frameWf h.fr pre.1.1 stackFrame
  have hm := frameMatch h.fr pre.1.1 stackFrame rfl
  refine exec_then (b12_in_code.trans hp.1 (by native_decide)) run_b12 hwf hm fun s hm' pc ↦ ?_
  have hf := h.block hm hm' hwf rfl (by native_decide) rfl
  have ll := (resultWords hw).2.2.2
  simp only [PcOk] at pc
  sym_simp at pc
  change s.pc = (if d.regs.X23.toBitVec == (frameEnv m d frameBytes).load 0 2392 8 then
    Labels.label label_1 else Host.addrOf (k + b12Offset + b12.length)) at pc
  rw [hv.high, ll, wordBEq] at pc
  have h8 := hm'.regs .X8 _ rfl
  sym_simp at h8
  change s.data.regs.X8.toBitVec = d.regs.X20.toBitVec - 8#64 at h8
  rw [h.rem, remNext hj] at h8
  cases he : v.c2 == w.c2 with
  | false =>
    have hn' : k + b12Offset + b12.length = k + b13Offset := by rw [Nat.add_assoc]; rfl
    have hb : s.pc = Host.addrOf (k + b13Offset) := by simpa [he, hn'] using pc
    exact atPC hb (bad _ hf (by simp only [EachRow.ew_beq, h0, h1, he, Bool.and_self, Bool.true_and]))
  | true =>
    have hb : s.pc = Labels.label label_1 := by simpa [he] using pc
    exact atPC (hb.trans (hp.label label_1_at)) (ok _ hf h8 (by simp only [EachRow.ew_beq, h0, h1, he, Bool.and_self]))

/-- The nonzero option tag and three exact limb comparisons select the back edge or rejection. -/
theorem compareRow (hp : Placed code k) (pre : EachRowFinalPre a q rows mu m)
    (h : Live m j query d) (hv : Limbs v d) (hw : OptEWAt d.dmem (loc m 2368) (some w)) (hj : j < n m)
    (bad : ∀ d', Live m j query d' → (v == w) = false →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b13Offset)⟩)
    (ok : ∀ d', Live m j query d' → d'.regs.X8.toBitVec = remain m (j + 1) → (v == w) = true →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b2Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b9Offset)⟩ := by
  have hwf := frameWf h.fr pre.1.1 stackFrame
  have hm := frameMatch h.fr pre.1.1 stackFrame rfl
  refine exec_then (b9_in_code.trans hp.1 (by native_decide)) run_b9 hwf hm fun s hm' pc ↦ ?_
  have hf := h.block hm hm' hwf rfl (by native_decide) rfl
  have hd : s.data.dmem = d.dmem := hm'.dmem_eq hwf rfl
  have hv' := limbsKeep hv hm' (by native_decide) (fun _ ↦ rfl)
  have hw' : OptEWAt s.data.dmem (loc m 2368) (some w) := hd.symm ▸ hw
  simp only [PcOk] at pc
  sym_simp at pc
  rw [(resultWords hw).1] at pc
  have no9 : k + b9Offset + b9.length = k + b10Offset := by rw [Nat.add_assoc]; rfl
  have hb : s.pc = Host.addrOf (k + b10Offset) := by
    simpa only [show (1#64 == 0#64) = false by native_decide, Bool.false_eq_true, ↓reduceIte, no9] using pc
  refine atPC hb (testLimb hp pre b10_in_code (by native_decide) run_b10 (by native_decide) rfl
    (by native_decide) hf hv' hw' hv'.low (resultWords hw').2.1 ?_ ?_)
  · intro d' hf h0
    exact bad _ hf (by simp only [EachRow.ew_beq, h0, Bool.false_and])
  · intro d' hf hv' hw' h0
    have no10 : k + b10Offset + b10.length = k + b11Offset := by rw [Nat.add_assoc]; rfl
    rw [no10]
    refine testLimb hp pre b11_in_code (by native_decide) run_b11 (by native_decide) rfl
      (by native_decide) hf hv' hw' hv'.mid (resultWords hw').2.2.1 ?_ ?_
    · intro d'' hf h1
      exact bad _ hf (by simp only [EachRow.ew_beq, h0, h1, Bool.false_and, Bool.true_and])
    · intro d'' hf hv' hw' h1
      have no11 : k + b11Offset + b11.length = k + b12Offset := by rw [Nat.add_assoc]; rfl
      rw [no11]
      exact highLimb hp pre hf hv' hw' hj h0 h1 bad ok

end

end NativeRustcVmArm.Whir.EachRowOfFinalLevel
