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
private theorem ew_eq {v w : EW} (h0 : v.c0 = w.c0) (h1 : v.c1 = w.c1) (h2 : v.c2 = w.c2) :
    v = w := by
  cases v; cases w
  cases h0; cases h1; cases h2
  rfl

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
      (Env.ofMachine s.data [(fb m0, 224)]) = decide (acc.2 = wN m0) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, Sym.low_W64, Env.ofMachine_regs]
    rw [load_fr (rs := []) hs.cur, bv_beq_toNat]
    change decide (acc.2.toUInt64.toNat = s.data.regs.X20.toNat) = _
    rw [natCast_toUInt64_toNat hlt, hs.x20]
  have hc' : (SBool.cmp .eq .W64 (.load 0 16 8) (.reg .X20)).not.eval
      (Env.ofMachine s.data [(fb m0, 224)]) = !decide (acc.2 = wN m0) :=
    congrArg Bool.not hc
  simp only [PcOk, hc'] at hpc'
  by_cases hend : acc.2 = wN m0
  · simp only [hend, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc'
    refine done11 hp h (hpc'.trans (by rw [Nat.add_assoc, b10_next])) hfr (hd ▸ hs.out) ?_
    rw [hfin, fin, prg_size, ite_eq_left hend]
    congr 1
    exact (ew_eq ((Match.reg_eq hm₀ hm (r := .X27) rfl rfl).trans hs.x27)
      ((Match.reg_eq hm₀ hm (r := .X28) rfl rfl).trans hs.x28)
      ((Match.reg_eq hm₀ hm (r := .X26) rfl rfl).trans hs.x26)).symm
  · simp only [hend, decide_false, Bool.not_false, ↓reduceIte] at hpc'
    rw [hp.label (j := b13Offset) label_9_at] at hpc'
    exact fail13 hp h hpc' hfr (hd ▸ hs.out) (by rw [hfin, fin, prg_size, ite_eq_right hend])

private theorem advance (hp : Placed code k) (h : P m0) (h64 : pN m0 < 64)
    (hb : b < 2 ^ hN m0) {s : MachineState} (hs : LS m0 b acc s.data)
    (hpc : s.pc = Host.addrOf (k + b9Offset)) (prod : EW)
    (hmul : EWAt s.data.dmem (fb m0 + BitVec.ofNat 64 48) prod) :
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
  have hpw : 2 ^ hN m0 ≤ 2 ^ 63 := Nat.pow_le_pow_right (by native_decide) (by omega)
  have h25 : s.data.regs.X25.toBitVec = BitVec.ofNat 64 (b + 1) := by
    rw [← hs.x25]
    change s.data.regs.X25.toBitVec = BitVec.ofNat 64 s.data.regs.X25.toBitVec.toNat
    rw [BitVec.ofNat_toNat]
    simp
  have ht : (SBool.cmp .eq .W64 (.bin .lsrv .W64 (.reg .X25) (.reg .X24)) (.lit 0)).eval
      (Env.ofMachine s.data [(fb m0, 224)]) = decide (b + 1 < 2 ^ hN m0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, Sym.low_W64, Sym.ext_W64,
      Env.ofMachine_regs, beq_iff_eq, decide_eq_true_eq]
    change (s.data.regs.X25.toBitVec >>> (s.data.regs.X24.toNat % 64 : Nat) = 0#64) ↔ _
    rw [h25, hs.x24, Nat.mod_eq_of_lt hn]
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
  have x25 : s'.data.regs.X25.toNat = b + 1 + 1 := by
    show (s'.data.regs.getXReg .X25).toBitVec.toNat = _
    rw [hm.regs .X25 (.bin .add .W64 (.reg .X25) (.lit 1)) (by native_decide)]
    sym_simp
    rw [Env.ofMachine_regs]
    change (s.data.regs.X25.toBitVec + 1#64).toNat = _
    rw [NativeRustcVm.toNat_add_ofNat (show s.data.regs.X25.toBitVec.toNat + 1 < 2 ^ 64 from by
      change s.data.regs.X25.toNat + 1 < 2 ^ 64; rw [hs.x25]; omega)]
    exact congrArg (· + 1) hs.x25
  obtain ⟨prod0, prod1, prod2⟩ := NativeRustcVm.ewAt_iff.mp hmul
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, NativeRustcVm.addr_add_add] at prod1
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, NativeRustcVm.addr_add_add] at prod2
  have limb {r : XReg} {o : Nat} {u x y : UInt64}
      (he : (after b9 frS).reg r = some (.bin .eor .W64 (.load 0 o 8) (.reg r)))
      (hw : WordAt s.data.dmem (fb m0 + BitVec.ofNat 64 o) y) (hx : s.data.regs.getXReg r = x) :
      s'.data.regs.getXReg r = u → u = x ^^^ y := by
    intro hu
    rw [← hu]
    apply UInt64.toBitVec_inj.mp
    rw [hm.regs r _ he]
    sym_simp
    rw [load_fr hw, Env.ofMachine_regs, hx, ← UInt64.toBitVec_xor, UInt64.xor_comm]
  exact ⟨hnext, hfr, (Match.reg_eq hm₀ hm (r := .X19) rfl rfl).trans hs.x19,
    (Match.reg_eq hm₀ hm (r := .X20) rfl rfl).trans hs.x20, (Match.reg_eq hm₀ hm (r := .X21) rfl rfl).trans hs.x21,
    (congrArg UInt64.toNat (Match.reg_eq hm₀ hm (r := .X22) rfl rfl)).trans hs.x22,
    (congrArg UInt64.toBitVec (Match.reg_eq hm₀ hm (r := .X23) rfl rfl)).trans hs.x23,
    (congrArg UInt64.toNat (Match.reg_eq hm₀ hm (r := .X24) rfl rfl)).trans hs.x24,
    x25, limb (r := .X27) rfl prod0 hs.x27 rfl, limb (r := .X28) rfl prod1 hs.x28 rfl,
    limb (r := .X26) rfl prod2 hs.x26 rfl,
    (congrArg UInt64.toBitVec (Match.reg_eq hm₀ hm (r := .X29) rfl rfl)).trans hs.x29,
    hd ▸ hs.out, hd ▸ hs.cur, hd ▸ hs.low⟩

private theorem callMul (hp : Placed code k) (h : P m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {s : MachineState} (hs : LS m0 b acc s.data) (hpc : s.pc = Host.addrOf (k + b8Offset))
    {w v : EW} (hw : EWAt s.data.dmem (fb m0 + BitVec.ofNat 64 24) w)
    (hv : EWAt s.data.dmem (fb m0 + BitVec.ofNat 64 80) v) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b9Offset) ∧
      LS m0 b acc s'.data ∧ EWAt s'.data.dmem (fb m0 + BitVec.ofNat 64 48) (w * v)) s := by
  have hwf := wf_fr h hs.fr
  have hm₀ : Match (Env.ofMachine s.data [(fb m0, 224)]) mulS s.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.st F_le rfl, trivial⟩
      (by rw [hs.fr.sp]; simp [Sym.eval]) ⟨by exact hs.x29, trivial⟩ trivial trivial trivial
  have hk : b8.IsInfixAt Host.prog (k + b8Offset) := b8_in_code.trans hp.1 (List.cons_ne_nil _ _)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hk8, hw8, -⟩ := f_keeps
  refine exec_at hk run_b8 hwf hpc hm₀ fun mc hm hpc' ↦ ?_
  rw [← after_eq run_b8] at hm
  have hfr := frame_write h hs.fr hm₀ hm hwf hk8 (by decide : 128 ≤ 128)
    (fun w h ↦ ⟨(hw8 w h).1, (hw8 w h).2.2⟩)
  have keepWord : ∀ o w, o + 8 ≤ 224 → o + 8 ≤ 104 →
      WordAt s.data.dmem (fb m0 + BitVec.ofNat 64 o) w →
      WordAt mc.data.dmem (fb m0 + BitVec.ofNat 64 o) w := fun o w hle hlo hw ↦
    fword_keep h hm hwf (lo := 104) (hi := 128) (by native_decide) (by native_decide) hw8 hle (.inl hlo) hw
  have low := area_keep h hm hwf
    (fun w h ↦ ⟨(hw8 w h).1, Nat.zero_le _, le_trans (hw8 w h).2.2 (by native_decide)⟩)
    h.l.1 h.l.2 (by rw [NativeRustcVm.length_ewsBytes]; exact hlw) hs.low
  have hsc : LS m0 b acc mc.data := hs.move hfr acc.2 (live_kept hm₀ hm (by native_decide))
    (keepWord 8 _ (by native_decide) (by native_decide) hs.out) (keepWord 16 _ (by native_decide) (by native_decide) hs.cur) low
  obtain ⟨v0, v1, v2⟩ := NativeRustcVm.ewAt_iff.mp hv
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, NativeRustcVm.addr_add_add] at v1
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, NativeRustcVm.addr_add_add] at v2
  have spill {o j : Nat} {v : UInt64}
      (hwrite : ∀ i < 8, findWrite 0 (o + i) (after b8 mulS).mem = some (.load 0 j 8, i))
      (hle : o + 8 ≤ 224) (hv : WordAt s.data.dmem (fb m0 + BitVec.ofNat 64 j) v) :
      WordAt mc.data.dmem (fb m0 + BitVec.ofNat 64 o) v := by
    have hw := Match.wordAt_write hm (r := 0) rfl hle hwrite
    rw [Sym.eval, load_fr hv, UInt64.ofBitVec_toBitVec] at hw
    exact hw
  have hcopy : EWAt mc.data.dmem (fb m0 + BitVec.ofNat 64 104) v := by
    rw [NativeRustcVm.ewAt_iff]
    refine ⟨spill (by native_decide) (by native_decide) v0, ?_, ?_⟩ <;> rw [NativeRustcVm.addr_add_add]
    · exact spill (by native_decide) (by native_decide) v1
    · exact spill (by native_decide) (by native_decide) v2
  have hw' : EWAt mc.data.dmem (fb m0 + BitVec.ofNat 64 24) w :=
    NativeRustcVm.BytesAt.of_sameOutside hw (frame_same h hm hwf (by native_decide) hw8) fun i hi hg ↦ by
      rw [NativeRustcVm.length_ewBytes] at hi
      exact fr_not_in h (by native_decide) (by omega) (.inl (by omega)) hg
  have hle : 224 + ewMulStack ≤ NE := by native_decide
  have a0 : mc.data.regs.X0.toBitVec = fb m0 + BitVec.ofNat 64 48 := hm.regs .X0 _ rfl
  have a1 : mc.data.regs.X1.toBitVec = fb m0 + BitVec.ofNat 64 24 := hm.regs .X1 _ rfl
  have a2 : mc.data.regs.X2.toBitVec = fb m0 + BitVec.ofNat 64 104 := hm.regs .X2 _ rfl
  have hpre : EWMulPre mc.data := by
    unfold EWMulPre
    rw [a0, a1, a2]
    obtain ⟨hm0, hs0⟩ := frame_arg h hfr hle (o := 48) (n := 24) (by native_decide) (by native_decide)
    obtain ⟨hm1, hs1⟩ := frame_arg h hfr hle (o := 24) (n := 24) (by native_decide) (by native_decide)
    obtain ⟨hm2, hs2⟩ := frame_arg h hfr hle (o := 104) (n := 24) (by native_decide) (by native_decide)
    exact ⟨hfr.stackOk h.st rfl hle, hm0, hs0, hm1, hs1, hm2, hs2⟩
  refine call_then hpc' hmul hpre fun s' hret ⟨he, hsame, hsv⟩ ↦ .done _ ?_
  rw [a0] at hsame
  refine ⟨hret.trans (by rw [Nat.add_assoc, b8_next]),
    hsc.callLocal h hle (by native_decide) (by native_decide) hsame hsv, ?_⟩
  rw [a0, a1, a2] at he
  exact he w v hw' hcopy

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
  · have hlo : (Env.ofMachine s.data [(fb m0, 224)]).load 0 72 4 = 0#64 :=
      Transcript.load4_of_tag (w := 0) (.inl rfl) hs.value
    have ht : (SBool.bit .W32 (.load 0 72 4) 0).not.eval
        (Env.ofMachine s.data [(fb m0, 224)]) = true := by
      change (!(low .W32 ((Env.ofMachine s.data [(fb m0, 224)]).load 0 72 4)).getLsbD 0) = true
      rw [hlo]
      rfl
    simp only [PcOk, ht, ↓reduceIte] at hpc'
    rw [hp.label (j := b13Offset) label_9_at] at hpc'
    exact (fail13 hp h hpc' hfr (hd ▸ hs.out) hr).mono fun _ g ↦ .inl g
  · have hlo : (Env.ofMachine s.data [(fb m0, 224)]).load 0 72 4 = 1#64 :=
      Transcript.load4_of_tag (w := 1) (.inr rfl) hs.value.1
    have ht : (SBool.bit .W32 (.load 0 72 4) 0).not.eval
        (Env.ofMachine s.data [(fb m0, 224)]) = false := by
      change (!(low .W32 ((Env.ofMachine s.data [(fb m0, 224)]).load 0 72 4)).getLsbD 0) = false
      rw [hlo]
      rfl
    simp only [PcOk, ht, Bool.false_eq_true, ↓reduceIte] at hpc'
    have hb' := hs.next v n rfl
    have hb'' : LS m0 b (acc.1, n) s'.data := hb'.move hfr n (live_kept hm₀ hm (by native_decide))
      (hd ▸ hb'.out) (hd ▸ hb'.cur) (hd ▸ hb'.low)
    have hv : EWAt s'.data.dmem (fb m0 + BitVec.ofNat 64 80) v := by
      rw [hd]
      have hv' := hs.value.2
      rw [NativeRustcVm.Transcript.off, NativeRustcVm.addr_add_add] at hv'
      exact hv'
    refine (callMul hp h hmul hb'' (hpc'.trans (by rw [Nat.add_assoc, b7_next]))
      (by rw [show s'.data.dmem = s.data.dmem from hd]; exact hs.sel) hv).bind fun s'' hmul' ↦ ?_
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
    refine (callBV hp h hbv hs6 hpc6 ha hweight rfl).bind fun s7 ⟨hpc7, hs7⟩ ↦ ?_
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
