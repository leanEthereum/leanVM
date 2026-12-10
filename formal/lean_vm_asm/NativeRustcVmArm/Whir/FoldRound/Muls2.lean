module

public import NativeRustcVmArm.Code.Vm.EWMul.Names
public import NativeRustcVmArm.Code.Vm.EWSquare.Names
public import NativeRustcVmArm.Whir.FoldRound.Muls

/-!
# `fold_round`: the six products, run

`muls`: from `b12` (`AtB12`) through the five calls to `EW::mul` and one to `EW::square` to
`b18` (`AtB18`).
-/

namespace NativeRustcVmArm.Whir.FoldRound

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir NativeRustcVmArm.Vm.FoldRound

public section

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {w : WhirStateW} {m0 : MachineData} {k : Nat}

/-- What the tail keeps, across a call to `EW::mul`. -/
theorem tb_call (h : FoldRoundPre a s0 w m0) {s : TState} {st m2 : MachineData}
    (hb : Tb a w m0 s st) (hf2 : FFr m0 m2)
    (hcs : ∀ r, calleeSaved r = true → m2.regs.getXReg r = st.regs.getXReg r)
    (hs : SameOutside st.dmem m2.dmem (InRange (stackBelow st ewMulStack) ewMulStack))
    (hk : Kept st.dmem m2.dmem) : Tb a w m0 s m2 :=
  ⟨hf2, (hcs .X19 rfl).trans hb.x19, (hcs .X20 rfl).trans hb.x20,
    ws_keep h hb.ws hs fun _ hq ↦ .inl (stack_sub h hb.fr mul_le hq),
    ts_stack h hb.fr mul_le hb.ts hk hs⟩

/-- The value of a register a block computes as the `xor` of two words. -/
theorem xor_reg {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r : XReg}
    {x y : Sym} (hr : S.reg r = some (.bin .eor .W64 x y)) {u v : UInt64}
    (hx : x.eval env = u.toBitVec) (hy : y.eval env = v.toBitVec) :
    m.regs.getXReg r = u ^^^ v := by
  refine reg_of hm hr ?_
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx, hy, UInt64.toBitVec_xor]

theorem reg_eval {env : Env} {r : XReg} {u : UInt64} (h : env.regs r = u.toBitVec) :
    (Sym.reg r).eval env = u.toBitVec := h

/-- **The six products.** -/
theorem muls (hp : Placed code k) (h : FoldRoundPre a s0 w m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hsq : Spec (Labels.label NativeRustcVmArm.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost)
    {st : MachineState} {s5 : TState} {u0 v c0 c1 : EW}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.FoldRound.b12Offset))
    (hb : AtB12 a s0 w m0 s5 u0 v c0 c1 st.data) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.FoldRound.b18Offset) →
      AtB18 a s0 w m0 s5 u0 v c0 c1 st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  -- `b12`: `β` into X29, X23, `P1`
  have hwf := state_wf h hb.base.fr
  have htb : Tb a w m0 (sq (sq s5).2).2 st.data :=
    ⟨hb.base.fr, hb.base.x19, hb.base.x20, hb.base.ws, hb.ts⟩
  have hm := state_match h htb
  refine exec_at (inf hp b12_in_code (by simp [b12])) run_b12 hwf hpc hm fun st1 hm1 hpc1 ↦ ?_
  simp only [PcOk, show k + NativeRustcVmArm.Vm.FoldRound.b12Offset + b12.length =
    k + NativeRustcVmArm.Vm.FoldRound.b13Offset from by
      rw [Nat.add_assoc, NativeRustcVmArm.Vm.FoldRound.b12_next]] at hpc1
  have hf1 : FFr m0 st1.data :=
    Fr.ofBlock hb.base.fr hm hm1 hwf rfl rfl rfl (fun _ h ↦ by cases h)
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf rfl
  have hk1 : ∀ r, calleeSaved r = true → r ≠ .X20 → r ≠ .X23 → r ≠ .X29 →
      st1.data.regs.getXReg r = st.data.regs.getXReg r := fun r hr a b c ↦
    reg_of hm1 (v := .reg r) (by cases r <;> first | rfl | contradiction) rfl
  have htb1 : Tb a w m0 (sq (sq s5).2).2 st1.data :=
    ⟨hf1, (hk1 .X19 rfl (by decide) (by decide) (by decide)).trans hb.base.x19, by
      apply UInt64.toBitVec_inj.mp
      have := reg_val hm1 (r := .X20) rfl
      simp [Sym.eval] at this
      exact this, by rw [hd1]; exact hb.base.ws, by rw [hd1]; exact hb.ts⟩
  have hcl := claim_load (st := st.data) htb
  have e0 : st1.data.regs.X0 = (alA s5).c0 :=
    (reg_of hm1 (r := .X0) (v := .reg .X22) rfl rfl).trans hb.x22
  have e1 : st1.data.regs.X1 = (alA s5).c1 :=
    (reg_of hm1 (r := .X1) (v := .reg .X25) rfl rfl).trans hb.x25
  have e2 : st1.data.regs.X2 = w.claim.c0 ^^^ u0.c0 :=
    xor_reg hm1 (r := .X2) rfl hcl.1 (reg_eval (congrArg UInt64.toBitVec hb.x21))
  have e3 : st1.data.regs.X3 = w.claim.c1 ^^^ u0.c1 :=
    xor_reg hm1 (r := .X3) rfl hcl.2 (reg_eval (congrArg UInt64.toBitVec hb.x24))
  have e29 : st1.data.regs.X29 = (beA s5).c0 :=
    (reg_of hm1 (r := .X29) (v := .reg .X0) rfl rfl).trans hb.x0
  have e23 : st1.data.regs.X23 = (beA s5).c1 :=
    (reg_of hm1 (r := .X23) (v := .reg .X1) rfl rfl).trans hb.x1
  refine mul_call h hmul hf1 hpc1 fun m2 hf2 h0 h1 hcs2 hs2 hk2 ↦ ?_
  rw [e0, e1, e2, e3] at h0 h1
  have htb2 := tb_call h htb1 hf2 hcs2 hs2 hk2
  have hfw2 : FW m2.dmem m0 [(32, c0.c0), (56, c1.c1), (64, c1.c0)] :=
    fw_call h hf1 mul_le (NativeRustcVm.SameOutside.mono hs2 fun _ hq ↦ .inl hq) (by simp)
      (by rw [hd1]; exact hb.fw)
  -- callee-saved values at `m2`
  have k2 : ∀ r, calleeSaved r = true → r ≠ .X20 → r ≠ .X23 → r ≠ .X29 →
      m2.regs.getXReg r = st.data.regs.getXReg r := fun r hr a b c ↦
    (hcs2 r hr).trans (hk1 r hr a b c)
  have f29 : m2.regs.X29 = (beA s5).c0 := (hcs2 .X29 rfl).trans e29
  have f23 : m2.regs.X23 = (beA s5).c1 := (hcs2 .X23 rfl).trans e23
  have f22 : m2.regs.X22 = (alA s5).c0 := (k2 .X22 rfl (by decide) (by decide) (by decide)).trans hb.x22
  have f25 : m2.regs.X25 = (alA s5).c1 := (k2 .X25 rfl (by decide) (by decide) (by decide)).trans hb.x25
  -- `b13`: `P1` saved, `P2 = α²`
  refine sqstep (st := ⟨m2, _⟩) hp h hsq b13_in_code (by simp [b13]) run_b13 rfl (by decide)
    (by decide) rfl rfl rfl htb2 fun st3 m3 hm3 hf3 htb3 h30 h31 hcs3 hs3 ↦ ?_
  have g0 : st3.data.regs.X0 = (alA s5).c0 :=
    (reg_of hm3 (r := .X0) (v := .reg .X22) rfl rfl).trans f22
  have g1 : st3.data.regs.X1 = (alA s5).c1 :=
    (reg_of hm3 (r := .X1) (v := .reg .X25) rfl rfl).trans f25
  rw [g0, g1] at h30 h31
  have k3 : ∀ r, calleeSaved r = true → m3.regs.getXReg r = m2.regs.getXReg r := fun r hr ↦
    (hcs3 r hr).trans (reg_of hm3 (v := .reg r)
      (by cases r <;> first | rfl | simp [calleeSaved] at hr) rfl)
  have hfw3 : FW m3.dmem m0 ([(32, c0.c0), (56, c1.c1), (64, c1.c0)] ++
      [(40, (p1 w s5 u0).c0), (48, (p1 w s5 u0).c1)]) := by
    refine FW.append (fw_through_sq h hf2 hm3 hf3 hs3 (os := [32, 56, 64]) rfl (by decide) hfw2)
      (fun o x hp ↦ ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fw_new_sq h hm3 hf3 hs3 (o := 40) (by decide) (v := .reg .X0) (by decide)
        (x := (p1 w s5 u0).c0) (reg_eval (congrArg UInt64.toBitVec h0)) _ _ (by simp)
    · exact fw_new_sq h hm3 hf3 hs3 (o := 48) (by decide) (v := .reg .X1) (by decide)
        (x := (p1 w s5 u0).c1) (reg_eval (congrArg UInt64.toBitVec h1)) _ _ (by simp)
  -- `b14`: `P3 = P2·v`
  refine mstep (st := ⟨m3, _⟩) hp h hmul b14_in_code (by simp [b14]) run_b14 rfl (by decide)
    (by decide) rfl rfl rfl htb3 fun st4 m4 hm4 hf4 htb4 h40 h41 hcs4 hs4 ↦ ?_
  have g40 : st4.data.regs.X0 = (alA s5).square.c0 :=
    (reg_of hm4 (r := .X0) (v := .reg .X0) rfl rfl).trans h30
  have g41 : st4.data.regs.X1 = (alA s5).square.c1 :=
    (reg_of hm4 (r := .X1) (v := .reg .X1) rfl rfl).trans h31
  have g42 : st4.data.regs.X2 = v.c0 := (reg_of hm4 (r := .X2) (v := .reg .X27) rfl rfl).trans
    ((k3 .X27 rfl).trans ((k2 .X27 rfl (by decide) (by decide) (by decide)).trans hb.x27))
  have g43 : st4.data.regs.X3 = v.c1 := (reg_of hm4 (r := .X3) (v := .reg .X28) rfl rfl).trans
    ((k3 .X28 rfl).trans ((k2 .X28 rfl (by decide) (by decide) (by decide)).trans hb.x28))
  rw [g40, g41, g42, g43] at h40 h41
  have k4 : ∀ r, calleeSaved r = true → m4.regs.getXReg r = m3.regs.getXReg r := fun r hr ↦
    (hcs4 r hr).trans (reg_of hm4 (v := .reg r)
      (by cases r <;> first | rfl | simp [calleeSaved] at hr) rfl)
  have hfw4 : FW m4.dmem m0 ([(32, c0.c0), (56, c1.c1), (64, c1.c0)] ++
      [(40, (p1 w s5 u0).c0), (48, (p1 w s5 u0).c1)]) :=
    fw_through h htb3.fr hm4 hf4 hs4 (os := [32, 56, 64, 40, 48]) rfl (by decide) hfw3
  -- `b15`: `c0`'s low word into X27, `P3` saved, `P4 = β·c0`
  refine mstep (st := ⟨m4, _⟩) hp h hmul b15_in_code (by simp [b15]) run_b15 rfl (by decide)
    (by decide) rfl rfl rfl htb4 fun st5 m5 hm5 hf5 htb5 h50 h51 hcs5 hs5 ↦ ?_
  have l32 : (frameEnv m0 m4).load 0 32 8 = c0.c0.toBitVec := fw_load rfl hfw4 (by simp)
  have b29 : m4.regs.X29 = (beA s5).c0 := (k4 .X29 rfl).trans ((k3 .X29 rfl).trans f29)
  have b23 : m4.regs.X23 = (beA s5).c1 := (k4 .X23 rfl).trans ((k3 .X23 rfl).trans f23)
  have g50 : st5.data.regs.X0 = (beA s5).c0 :=
    (reg_of hm5 (r := .X0) (v := .reg .X29) rfl rfl).trans b29
  have g51 : st5.data.regs.X1 = (beA s5).c1 :=
    (reg_of hm5 (r := .X1) (v := .reg .X23) rfl rfl).trans b23
  have g52 : st5.data.regs.X2 = c0.c0 := reg_of hm5 (r := .X2) (v := .load 0 32 8) rfl l32
  have g53 : st5.data.regs.X3 = c0.c1 := (reg_of hm5 (r := .X3) (v := .reg .X26) rfl rfl).trans
    ((k4 .X26 rfl).trans ((k3 .X26 rfl).trans
      ((k2 .X26 rfl (by decide) (by decide) (by decide)).trans hb.x26)))
  have g527 : st5.data.regs.X27 = c0.c0 := reg_of hm5 (r := .X27) (v := .load 0 32 8) rfl l32
  rw [g50, g51, g52, g53] at h50 h51
  have k5 : ∀ r, calleeSaved r = true → r ≠ .X27 → m5.regs.getXReg r = m4.regs.getXReg r :=
    fun r hr h27 ↦ (hcs5 r hr).trans (reg_of hm5 (v := .reg r)
      (by cases r <;> first | rfl | contradiction) rfl)
  have hfw5 : FW m5.dmem m0 (([(32, c0.c0), (56, c1.c1), (64, c1.c0)] ++
      [(40, (p1 w s5 u0).c0), (48, (p1 w s5 u0).c1)]) ++
      [(16, (p3 s5 v).c0), (24, (p3 s5 v).c1)]) := by
    refine FW.append (fw_through h htb4.fr hm5 hf5 hs5 (os := [32, 56, 64, 40, 48]) rfl
      (by decide) hfw4) (fun o x hp ↦ ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fw_new h hm5 hf5 hs5 (o := 16) (by decide) (v := .reg .X0) (by decide)
        (x := (p3 s5 v).c0) (reg_eval (congrArg UInt64.toBitVec h40)) _ _ (by simp)
    · exact fw_new h hm5 hf5 hs5 (o := 24) (by decide) (v := .reg .X1) (by decide)
        (x := (p3 s5 v).c1) (reg_eval (congrArg UInt64.toBitVec h41)) _ _ (by simp)
  -- `b16`: `P4.c0` into X28, `α.c0` and `P4.c1` saved, `P5 = α·β`
  refine mstep (st := ⟨m5, _⟩) hp h hmul b16_in_code (by simp [b16]) run_b16 rfl (by decide)
    (by decide) rfl rfl rfl htb5 fun st6 m6 hm6 hf6 htb6 h60 h61 hcs6 hs6 ↦ ?_
  have a22 : m5.regs.X22 = (alA s5).c0 :=
    (k5 .X22 rfl (by decide)).trans ((k4 .X22 rfl).trans ((k3 .X22 rfl).trans f22))
  have a25 : m5.regs.X25 = (alA s5).c1 :=
    (k5 .X25 rfl (by decide)).trans ((k4 .X25 rfl).trans ((k3 .X25 rfl).trans f25))
  have c29 : m5.regs.X29 = (beA s5).c0 := (k5 .X29 rfl (by decide)).trans b29
  have c23 : m5.regs.X23 = (beA s5).c1 := (k5 .X23 rfl (by decide)).trans b23
  have g60 : st6.data.regs.X0 = (alA s5).c0 :=
    (reg_of hm6 (r := .X0) (v := .reg .X22) rfl rfl).trans a22
  have g61 : st6.data.regs.X1 = (alA s5).c1 :=
    (reg_of hm6 (r := .X1) (v := .reg .X25) rfl rfl).trans a25
  have g62 : st6.data.regs.X2 = (beA s5).c0 :=
    (reg_of hm6 (r := .X2) (v := .reg .X29) rfl rfl).trans c29
  have g63 : st6.data.regs.X3 = (beA s5).c1 :=
    (reg_of hm6 (r := .X3) (v := .reg .X23) rfl rfl).trans c23
  have g628 : st6.data.regs.X28 = (p4 s5 c0).c0 :=
    (reg_of hm6 (r := .X28) (v := .reg .X0) rfl rfl).trans h50
  rw [g60, g61, g62, g63] at h60 h61
  have k6 : ∀ r, calleeSaved r = true → r ≠ .X28 → m6.regs.getXReg r = m5.regs.getXReg r :=
    fun r hr h28 ↦ (hcs6 r hr).trans (reg_of hm6 (v := .reg r)
      (by cases r <;> first | rfl | contradiction) rfl)
  have hfw6 : FW m6.dmem m0 ((([(32, c0.c0), (56, c1.c1), (64, c1.c0)] ++
      [(40, (p1 w s5 u0).c0), (48, (p1 w s5 u0).c1)]) ++
      [(16, (p3 s5 v).c0), (24, (p3 s5 v).c1)]) ++
      [(8, (p4 s5 c0).c1), (0, (alA s5).c0)]) := by
    refine FW.append (fw_through h htb5.fr hm6 hf6 hs6 (os := [32, 56, 64, 40, 48, 16, 24]) rfl
      (by decide) hfw5) (fun o x hp ↦ ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fw_new h hm6 hf6 hs6 (o := 8) (by decide) (v := .reg .X1) (by decide)
        (x := (p4 s5 c0).c1) (reg_eval (congrArg UInt64.toBitVec h51)) _ _ (by simp)
    · exact fw_new h hm6 hf6 hs6 (o := 0) (by decide) (v := .reg .X22) (by decide)
        (x := (alA s5).c0) (reg_eval (congrArg UInt64.toBitVec a22)) _ _ (by simp)
  -- `b17`: `P6 = P5·(c1 + c0)`
  refine mstep (st := ⟨m6, _⟩) hp h hmul b17_in_code (by simp [b17]) run_b17 rfl (by decide)
    (by decide) rfl rfl rfl htb6 fun st7 m7 hm7 hf7 htb7 h70 h71 hcs7 hs7 ↦ ?_
  have l64 : (frameEnv m0 m6).load 0 64 8 = c1.c0.toBitVec := fw_load rfl hfw6 (by simp)
  have l56 : (frameEnv m0 m6).load 0 56 8 = c1.c1.toBitVec := fw_load rfl hfw6 (by simp)
  have d27 : m6.regs.X27 = c0.c0 := (k6 .X27 rfl (by decide)).trans
    ((hcs5 .X27 rfl).trans g527)
  have d26 : m6.regs.X26 = c0.c1 := (k6 .X26 rfl (by decide)).trans
    ((k5 .X26 rfl (by decide)).trans ((k4 .X26 rfl).trans ((k3 .X26 rfl).trans
      ((k2 .X26 rfl (by decide) (by decide) (by decide)).trans hb.x26))))
  have g70 : st7.data.regs.X0 = (EW.mul (alA s5) (beA s5)).c0 :=
    (reg_of hm7 (r := .X0) (v := .reg .X0) rfl rfl).trans h60
  have g71 : st7.data.regs.X1 = (EW.mul (alA s5) (beA s5)).c1 :=
    (reg_of hm7 (r := .X1) (v := .reg .X1) rfl rfl).trans h61
  have g72 : st7.data.regs.X2 = c1.c0 ^^^ c0.c0 :=
    xor_reg hm7 (r := .X2) rfl l64 (reg_eval (congrArg UInt64.toBitVec d27))
  have g73 : st7.data.regs.X3 = c1.c1 ^^^ c0.c1 :=
    xor_reg hm7 (r := .X3) rfl l56 (reg_eval (congrArg UInt64.toBitVec d26))
  rw [g70, g71, g72, g73] at h70 h71
  have k7 : ∀ r, calleeSaved r = true → m7.regs.getXReg r = m6.regs.getXReg r := fun r hr ↦
    (hcs7 r hr).trans (reg_of hm7 (v := .reg r)
      (by cases r <;> first | rfl | simp [calleeSaved] at hr) rfl)
  have hfw7 := fw_through h htb6.fr hm7 hf7 hs7 (os := [32, 56, 64, 40, 48, 16, 24, 8, 0]) rfl
    (by decide) hfw6
  refine cont ⟨m7, _⟩ rfl {
    tb := htb7
    x0 := h70
    x1 := h71
    x28 := (k7 .X28 rfl).trans ((hcs6 .X28 rfl).trans g628)
    x21 := (k7 .X21 rfl).trans ((k6 .X21 rfl (by decide)).trans ((k5 .X21 rfl (by decide)).trans
      ((k4 .X21 rfl).trans ((k3 .X21 rfl).trans
        ((k2 .X21 rfl (by decide) (by decide) (by decide)).trans hb.x21)))))
    x24 := (k7 .X24 rfl).trans ((k6 .X24 rfl (by decide)).trans ((k5 .X24 rfl (by decide)).trans
      ((k4 .X24 rfl).trans ((k3 .X24 rfl).trans
        ((k2 .X24 rfl (by decide) (by decide) (by decide)).trans hb.x24)))))
    x25 := (k7 .X25 rfl).trans ((k6 .X25 rfl (by decide)).trans a25)
    x29 := (k7 .X29 rfl).trans ((k6 .X29 rfl (by decide)).trans c29)
    x23 := (k7 .X23 rfl).trans ((k6 .X23 rfl (by decide)).trans c23)
    fw := FW.sub hfw7 (by simp)
    model := hb.model }

end

end NativeRustcVmArm.Whir.FoldRound
