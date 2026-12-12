module

public import NativeRustcVmArm.Program.Evaluate.Calls
public import NativeRustcVmArm.Program.Evaluate.Exit
import NativeRustcVmArm.Transcript.Glue

/-!
# `evaluate`: multiplying and accumulating a block (AArch64)

At `b7`, a malformed block goes to the `None` exit. Otherwise `b8` multiplies its value by the
selector weight, and `b9` adds the product, continuing to `b5` or checking the final cursor (`b10`).
-/

namespace NativeRustcVmArm.Program.Evaluate

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Whir
open NativeRustcVm.Program.Evaluate
open NativeRustcVmArm.Vm.ProgramEvaluate
open NativeRustcVm (WordAt EWAt)

public section

variable [Host] {k : Nat} {m0 : MachineData} {b : Nat} {acc : EW × Nat}

omit [Host] in
private theorem ew_eq {v w : EW} (h0 : v.c0 = w.c0) (h1 : v.c1 = w.c1) : v = w := by
  cases v; cases w
  exact congrArg₂ EW.mk h0 h1

private theorem tail10 (hp : Placed code k) (h : P m0) (ha : acc.2 ≤ wN m0)
    (hr : resE m0 = rest (prg m0) (lowW m0) (hpt m0) (2 ^ hN m0) acc) {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b10Offset)) (hs : LS m0 (2 ^ hN m0) acc s.data) :
    Eventually (step1 Host.exe) (Goal m0) s := by
  have hfin : resE m0 = fin (prg m0) acc := by
    rw [hr, ← hpt_size, rest_end]
  have hwf := wf_fr h hs.fr
  have hm₀ := match_fr h hs.fr
  have hk : b10.IsInfixAt Host.prog (k + b10Offset) := b10_in_code.trans hp.1 (List.cons_ne_nil _ _)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hk10, hw10⟩ := f_keeps
  refine exec_at hk run_b10 hwf hpc hm₀ fun s' hm hpc' ↦ ?_
  rw [← after_eq run_b10] at hm
  have hfr := hs.fr.of_regs hm₀ hm hwf rfl hk10 hw10
  have hd := hm.dmem_eq hwf hw10
  have hlt : acc.2 < 2 ^ 64 := Nat.lt_of_le_of_lt ha m0.regs.X2.toNat_lt
  have hc : (SBool.cmp .eq .W64 (.load 0 16 8) (.reg .X20)).eval
      (Env.ofMachine s.data [(fb m0, 144)]) = decide (acc.2 = wN m0) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, Sym.low_W64, Env.ofMachine_regs]
    rw [load_fr (rs := []) hs.cur, bv_beq_toNat]
    change decide (acc.2.toUInt64.toNat = s.data.regs.X20.toNat) = _
    rw [natCast_toUInt64_toNat hlt, hs.x20]
  have hc' : (SBool.cmp .eq .W64 (.load 0 16 8) (.reg .X20)).not.eval
      (Env.ofMachine s.data [(fb m0, 144)]) = !decide (acc.2 = wN m0) :=
    congrArg Bool.not hc
  simp only [PcOk, hc'] at hpc'
  by_cases hend : acc.2 = wN m0
  · simp only [hend, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc'
    refine done11 hp h (hpc'.trans (by rw [Nat.add_assoc, b10_next])) hfr (hd ▸ hs.out) ?_
    rw [hfin, fin, prg_size, ite_eq_left hend]
    congr 1
    exact (ew_eq ((Match.reg_eq hm₀ hm (r := .X28) rfl rfl).trans hs.x28)
      ((Match.reg_eq hm₀ hm (r := .X29) rfl rfl).trans hs.x29)).symm
  · simp only [hend, decide_false, Bool.not_false, ↓reduceIte] at hpc'
    rw [hp.label (j := b13Offset) label_9_at] at hpc'
    exact fail13 hp h hpc' hfr (hd ▸ hs.out) (by rw [hfin, fin, prg_size, ite_eq_right hend])

private theorem advance (hp : Placed code k) (h : P m0) (h64 : pN m0 < 64)
    (hb : b < 2 ^ hN m0) {s : MachineState} (hs : LS m0 b acc s.data)
    (hpc : s.pc = Host.addrOf (k + b9Offset)) (prod : EW) (hmul : ewRet s.data = prod) :
    Eventually (step1 Host.exe) (fun s' ↦
      s'.pc = Host.addrOf (k + if b + 1 < 2 ^ hN m0 then b5Offset else b10Offset) ∧
      LS m0 (b + 1) (acc.1 + prod, acc.2) s'.data) s := by
  have hwf := wf_fr h hs.fr
  have hm₀ := match_fr h hs.fr
  have hk : b9.IsInfixAt Host.prog (k + b9Offset) := b9_in_code.trans hp.1 (List.cons_ne_nil _ _)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hk9, hw9, -⟩ := f_keeps
  refine exec_at hk run_b9 hwf hpc hm₀ fun s' hm hpc' ↦ .done _ ?_
  rw [← after_eq run_b9] at hm
  have hfr := hs.fr.of_regs hm₀ hm hwf rfl hk9 hw9
  have hd := hm.dmem_eq hwf hw9
  have hn : hN m0 < 64 := Nat.lt_of_le_of_lt (Nat.sub_le ..) h64
  have hpw : 2 ^ hN m0 ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have h27 : s.data.regs.X27.toBitVec = BitVec.ofNat 64 (b + 1) := by
    rw [← hs.x27]
    change s.data.regs.X27.toBitVec = BitVec.ofNat 64 s.data.regs.X27.toBitVec.toNat
    rw [BitVec.ofNat_toNat]
    simp
  have ht : (SBool.cmp .eq .W64 (.bin .lsrv .W64 (.reg .X27) (.reg .X24)) (.lit 0)).eval
      (Env.ofMachine s.data [(fb m0, 144)]) = decide (b + 1 < 2 ^ hN m0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, Sym.low_W64, Sym.ext_W64,
      Env.ofMachine_regs, beq_iff_eq, decide_eq_true_eq]
    change (s.data.regs.X27.toBitVec >>> (s.data.regs.X24.toNat % 64 : Nat) = 0#64) ↔ _
    rw [h27, hs.x24, Nat.mod_eq_of_lt hn]
    exact shr_eq_zero (by omega)
  simp only [PcOk] at hpc'
  rw [ht] at hpc'
  have hnext : s'.pc = Host.addrOf (k + if b + 1 < 2 ^ hN m0 then b5Offset else b10Offset) := by
    by_cases hlt : b + 1 < 2 ^ hN m0
    · simp only [hlt, decide_true, ↓reduceIte] at hpc' ⊢
      rw [hp.label (j := b5Offset) label_4_at] at hpc'
      exact hpc'
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc' ⊢
      exact hpc'.trans (by rw [Nat.add_assoc, b9_next])
  have x27 : s'.data.regs.X27.toNat = b + 1 + 1 := by
    show (s'.data.regs.getXReg .X27).toBitVec.toNat = _
    rw [hm.regs .X27 _ rfl]
    change ((Sym.bin .add .W64 (.reg .X27) (.lit 1)).eval
      (Env.ofMachine s.data [(fb m0, 144)])).toNat = _
    simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64, Env.ofMachine_regs]
    change (s.data.regs.X27.toBitVec + 1#64).toNat = _
    rw [NativeRustcVm.toNat_add_ofNat (show s.data.regs.X27.toBitVec.toNat + 1 < 2 ^ 64 from by
      change s.data.regs.X27.toNat + 1 < 2 ^ 64; rw [hs.x27]; omega)]
    exact congrArg (· + 1) hs.x27
  have x28 : s'.data.regs.X28 = (acc.1 + prod).c0 := by
    apply UInt64.toBitVec_inj.mp
    refine (hm.regs .X28 _ rfl).trans ?_
    change (Sym.bin .eor .W64 (.reg .X0) (.reg .X28)).eval (Env.ofMachine s.data [(fb m0, 144)]) = _
    simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64, Env.ofMachine_regs]
    change (s.data.regs.X0 ^^^ s.data.regs.X28).toBitVec = (acc.1 + prod).c0.toBitVec
    rw [show s.data.regs.X0 = prod.c0 from congrArg EW.c0 hmul, hs.x28, UInt64.xor_comm]
    rfl
  have x29 : s'.data.regs.X29 = (acc.1 + prod).c1 := by
    apply UInt64.toBitVec_inj.mp
    refine (hm.regs .X29 _ rfl).trans ?_
    change (Sym.bin .eor .W64 (.reg .X1) (.reg .X29)).eval (Env.ofMachine s.data [(fb m0, 144)]) = _
    simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64, Env.ofMachine_regs]
    change (s.data.regs.X1 ^^^ s.data.regs.X29).toBitVec = (acc.1 + prod).c1.toBitVec
    rw [show s.data.regs.X1 = prod.c1 from congrArg EW.c1 hmul, hs.x29, UInt64.xor_comm]
    rfl
  exact ⟨hnext, hfr, (Match.reg_eq hm₀ hm (r := .X19) rfl rfl).trans hs.x19,
    (Match.reg_eq hm₀ hm (r := .X20) rfl rfl).trans hs.x20, (Match.reg_eq hm₀ hm (r := .X21) rfl rfl).trans hs.x21,
    (congrArg UInt64.toNat (Match.reg_eq hm₀ hm (r := .X22) rfl rfl)).trans hs.x22,
    (congrArg UInt64.toBitVec (Match.reg_eq hm₀ hm (r := .X23) rfl rfl)).trans hs.x23,
    (congrArg UInt64.toNat (Match.reg_eq hm₀ hm (r := .X24) rfl rfl)).trans hs.x24,
    x27, x28, x29, hd ▸ hs.out, hd ▸ hs.cur, hd ▸ hs.low⟩

private theorem callMul (hp : Placed code k) (h : P m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {s : MachineState} (hs : LS m0 b acc s.data) (hpc : s.pc = Host.addrOf (k + b8Offset))
    {w v : EW} (h25 : s.data.regs.X25 = w.c0) (h26 : s.data.regs.X26 = w.c1)
    (hv : EWAt s.data.dmem (fb m0 + BitVec.ofNat 64 32) v) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b9Offset) ∧
      LS m0 b acc s'.data ∧ ewRet s'.data = w * v) s := by
  have hwf := wf_fr h hs.fr
  have hm₀ := match_fr h hs.fr
  have hk : b8.IsInfixAt Host.prog (k + b8Offset) := b8_in_code.trans hp.1 (List.cons_ne_nil _ _)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hk8, hw8, -⟩ := f_keeps
  refine exec_at hk run_b8 hwf hpc hm₀ fun mc hm hpc' ↦ ?_
  rw [← after_eq run_b8] at hm
  have hfr := hs.fr.of_regs hm₀ hm hwf rfl hk8 hw8
  have hd := hm.dmem_eq hwf hw8
  have hsc : LS m0 b acc mc.data := hs.move hfr acc.2 (live_kept hm₀ hm (by decide))
    (hd ▸ hs.out) (hd ▸ hs.cur) (hd ▸ hs.low)
  obtain ⟨hv0, hv1⟩ := NativeRustcVm.ewAt_iff.mp hv
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, NativeRustcVm.addr_add_add] at hv1
  have a0 : mc.data.regs.X0 = w.c0 := (UInt64.toBitVec_inj.mp (hm.regs .X0 _ rfl)).trans h25
  have a1 : mc.data.regs.X1 = w.c1 := (UInt64.toBitVec_inj.mp (hm.regs .X1 _ rfl)).trans h26
  have a2 : mc.data.regs.X2 = v.c0 :=
    UInt64.toBitVec_inj.mp ((hm.regs .X2 _ rfl).trans (load_fr (rs := []) hv0))
  have a3 : mc.data.regs.X3 = v.c1 :=
    UInt64.toBitVec_inj.mp ((hm.regs .X3 _ rfl).trans (load_fr (rs := []) hv1))
  have hle : 144 + ewMulStack ≤ NE := by decide
  refine call_then hpc' hmul (hfr.stackOk h.st rfl hle) fun s' hret ⟨r0, r1, hw, hsv⟩ ↦ .done _ ?_
  refine ⟨hret.trans (by rw [Nat.add_assoc, b8_next]), hsc.call h hle hw hsv, ?_⟩
  rw [a0, a1, a2, a3] at r0 r1
  cases w; cases v
  exact ew_eq r0 r1

private theorem result7 (hp : Placed code k) (h : P m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (h64 : pN m0 < 64) (hb : b < 2 ^ hN m0) {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b7Offset)) {x : Option (EW × Nat)}
    (hs : BlockResult m0 b acc.1 (eqEval (selectorPoint b (hpt m0).size) (hpt m0)) x s.data)
    (hx : (prg m0).blockValue acc.2 (lowW m0) = x)
    (hr : resE m0 = rest (prg m0) (lowW m0) (hpt m0) b acc) :
    Eventually (step1 Host.exe) (fun s' ↦ Goal m0 s' ∨ ∃ acc' : EW × Nat, acc'.2 ≤ wN m0 ∧
      resE m0 = rest (prg m0) (lowW m0) (hpt m0) (b + 1) acc' ∧
      s'.pc = Host.addrOf (k + if b + 1 < 2 ^ hN m0 then b5Offset else b10Offset) ∧
      LS m0 (b + 1) acc' s'.data) s := by
  let w := eqEval (selectorPoint b (hpt m0).size) (hpt m0)
  change BlockResult m0 b acc.1 w x s.data at hs
  rw [rest_succ _ _ _ (by rwa [hpt_size]) acc, estep, hx] at hr
  have hwf := wf_fr h hs.fr
  have hm₀ := match_fr h hs.fr
  have hk : b7.IsInfixAt Host.prog (k + b7Offset) := b7_in_code.trans hp.1 (List.cons_ne_nil _ _)
  obtain ⟨-, -, -, -, -, -, -, -, -, hk7, hw7, -⟩ := f_keeps
  refine exec_at hk run_b7 hwf hpc hm₀ fun s' hm hpc' ↦ ?_
  rw [← after_eq run_b7] at hm
  have hfr := hs.fr.of_regs hm₀ hm hwf rfl hk7 hw7
  have hd := hm.dmem_eq hwf hw7
  rcases x with _ | ⟨v, n⟩
  · have hlo : (Env.ofMachine s.data [(fb m0, 144)]).load 0 24 4 = 0#64 :=
      Transcript.load4_of_tag (w := 0) (.inl rfl) hs.value
    have ht : (SBool.bit .W32 (.load 0 24 4) 0).not.eval
        (Env.ofMachine s.data [(fb m0, 144)]) = true := by
      change (!(low .W32 ((Env.ofMachine s.data [(fb m0, 144)]).load 0 24 4)).getLsbD 0) = true
      rw [hlo]
      rfl
    simp only [PcOk, ht, ↓reduceIte] at hpc'
    rw [hp.label (j := b13Offset) label_9_at] at hpc'
    exact (fail13 hp h hpc' hfr (hd ▸ hs.out) hr).mono fun _ g ↦ .inl g
  · have hlo : (Env.ofMachine s.data [(fb m0, 144)]).load 0 24 4 = 1#64 :=
      Transcript.load4_of_tag (w := 1) (.inr rfl) hs.value.1
    have ht : (SBool.bit .W32 (.load 0 24 4) 0).not.eval
        (Env.ofMachine s.data [(fb m0, 144)]) = false := by
      change (!(low .W32 ((Env.ofMachine s.data [(fb m0, 144)]).load 0 24 4)).getLsbD 0) = false
      rw [hlo]
      rfl
    simp only [PcOk, ht, Bool.false_eq_true, ↓reduceIte] at hpc'
    have hb' := hs.next v n rfl
    have hb'' : LS m0 b (acc.1, n) s'.data := hb'.move hfr n (live_kept hm₀ hm (by decide))
      (hd ▸ hb'.out) (hd ▸ hb'.cur) (hd ▸ hb'.low)
    have hv : EWAt s'.data.dmem (fb m0 + BitVec.ofNat 64 32) v := by
      rw [hd]
      have hv' := hs.value.2
      rw [NativeRustcVm.Transcript.off, NativeRustcVm.addr_add_add] at hv'
      exact hv'
    refine (callMul hp h hmul hb'' (hpc'.trans (by rw [Nat.add_assoc, b7_next]))
      ((Match.reg_eq hm₀ hm (r := .X25) rfl rfl).trans hs.x25)
      ((Match.reg_eq hm₀ hm (r := .X26) rfl rfl).trans hs.x26) hv).bind fun s'' hmul' ↦ ?_
    obtain ⟨hpc'', hls, he⟩ := hmul'
    refine (advance hp h h64 hb hls hpc'' (w * v) he).mono fun _ hn ↦ .inr ⟨_, ?_, ?_, hn⟩
    · rw [← prg_size]; exact blockValue_le hx
    · exact hr

/-- The blocks' loop, by the number of blocks left. -/
theorem loop (hp : Placed code k) (h : P m0)
    (hef : Spec (Labels.label NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel)
      EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost)
    (hbv : Spec (Labels.label NativeRustcVmArm.Vm.ProgramBlockValue.entryLabel)
      ProgramBlockValuePre ProgramBlockValuePost)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (h64 : pN m0 < 64) : ∀ n b (acc : EW × Nat) (s : MachineState),
    2 ^ hN m0 - b = n → b < 2 ^ hN m0 → acc.2 ≤ wN m0 →
    resE m0 = rest (prg m0) (lowW m0) (hpt m0) b acc →
    s.pc = Host.addrOf (k + b5Offset) → LS m0 b acc s.data →
    Eventually (step1 Host.exe) (Goal m0) s := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b acc s hn hb ha hr hpc hs
    refine (callEq hp h hef h64 hs hpc).bind fun s6 ⟨hpc6, hs6, hweight⟩ ↦ ?_
    refine (callBV hp h hbv hs6 hpc6 ha rfl).bind fun s7 ⟨hpc7, hs7⟩ ↦ ?_
    rw [hweight] at hs7
    refine (result7 hp h hmul h64 hb hpc7 hs7 rfl hr).bind fun sr hout ↦ ?_
    rcases hout with g | ⟨a', ha', hr', hpc', hs'⟩
    · exact .done _ g
    by_cases hn' : b + 1 < 2 ^ hN m0
    · simp only [hn', ↓reduceIte] at hpc'
      exact ih _ (by omega) _ _ _ rfl hn' ha' hr' hpc' hs'
    · simp only [hn', ↓reduceIte] at hpc'
      have hend : b + 1 = 2 ^ hN m0 := by omega
      rw [hend] at hr' hs'
      exact tail10 hp h ha' hr' hpc' hs'

end

end NativeRustcVmArm.Program.Evaluate
