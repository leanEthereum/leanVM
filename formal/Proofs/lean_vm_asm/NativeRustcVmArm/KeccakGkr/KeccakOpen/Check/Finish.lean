module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Check.Calls

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen.Check

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Arrays NativeVm.Model
open NativeRustcVmArm.Vm.KeccakOpen
open NativeRustcVm (Region EWsAt EWAt)
open NativeRustcVm.KeccakGkr (off slicesOff rowsOff)

set_option linter.concreteInstances false

public section

variable [Host] {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m orig : MachineData} {k : Nat} {R : MachineState → Prop}

omit [Host] in
private theorem keepEW {st st' : MachineData} {n o p : Nat} {v : EW} (hS : StackOk m N)
    (hb : Body m st) (hs : SameOutside st.dmem st'.dmem (Clobber m st n o))
    (hn : n ≤ N) (ho : o + 24 ≤ F) (hp : p + 24 ≤ F) (hap : p + 24 ≤ o ∨ o + 24 ≤ p)
    (hv : EWAt st.dmem (loc m p) v) : EWAt st'.dmem (loc m p) v := by
  exact Clobber.keepLocal hb hs hn ho (by rwa [NativeRustcVm.length_ewBytes])
    (by rwa [NativeRustcVm.length_ewBytes]) hS hv

private theorem compare {st st' : MachineData} {S : SState} {v x y gamma : EW}
    (hm : Match (frameEnv m st F) S st')
    (hs : S.reg .X0 = some (.ite
      (((SBool.cmp .eq .W64 (.bin .eor .W64 (.load 0 280 8) (.load 0 256 8)) (.load 0 48 8)).ite
        (SBool.cmp .eq .W64 (.bin .eor .W64 (.load 0 288 8) (.load 0 264 8)) (.load 0 16 8))
        (.lit false)).ite
        (SBool.cmp .eq .W64 (.bin .eor .W64 (.load 0 296 8) (.load 0 272 8)) (.load 0 8 8))
        (.lit false)).not (.lit 0) (.lit 1)))
    (hr : Ready m gamma v st) (hx : EWAt st.dmem (loc m 256) x) (hy : EWAt st.dmem (loc m 280) y) :
    st'.regs.X0 = okWord (x + y == v) := by
  obtain ⟨x0, x1, x2⟩ := load_ew (env := frameEnv m st F) (r := 0) (o := 256) hx
  obtain ⟨y0, y1, y2⟩ := load_ew (env := frameEnv m st F) (r := 0) (o := 280) hy
  have v1 : (frameEnv m st F).load 0 16 8 = v.c1.toBitVec := Sumcheck.load_word hr.w16
  have v2 : (frameEnv m st F).load 0 8 8 = v.c2.toBitVec := Sumcheck.load_word hr.w8
  have v0 : (frameEnv m st F).load 0 48 8 = v.c0.toBitVec := Sumcheck.load_word hr.w48
  apply UInt64.toBitVec_inj.mp
  rw [show st'.regs.X0.toBitVec = _ from hm.regs .X0 _ hs]
  simp only [Sym.eval, SBool.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64,
    x0, x1, x2, y0, y1, y2, v0, v1, v2]
  have e (u w : UInt64) : (u.toBitVec == w.toBitVec) = (u == w) := by
    by_cases hw : u = w
    · subst w; simp
    · have hne : u.toBitVec ≠ w.toBitVec := fun he ↦ hw (UInt64.toBitVec_inj.mp he)
      simp [beq_eq_false_iff_ne.mpr hw, beq_eq_false_iff_ne.mpr hne]
  have hw : (x + y == v) = ((x.c0 ^^^ y.c0) == v.c0 && (x.c1 ^^^ y.c1) == v.c1 && (x.c2 ^^^ y.c2) == v.c2) := by
    obtain ⟨x₀, x₁, x₂⟩ := x
    obtain ⟨y₀, y₁, y₂⟩ := y
    obtain ⟨v₀, v₁, v₂⟩ := v
    rw [Bool.eq_iff_iff]
    change ((⟨x₀ ^^^ y₀, x₁ ^^^ y₁, x₂ ^^^ y₂⟩ : EW) == ⟨v₀, v₁, v₂⟩) = true ↔ _
    simp [and_assoc]
  rw [← UInt64.toBitVec_xor, ← UInt64.toBitVec_xor, ← UInt64.toBitVec_xor, e, e, e,
    UInt64.xor_comm y.c0 x.c0, UInt64.xor_comm y.c1 x.c1, UInt64.xor_comm y.c2 x.c2, hw]
  cases ((x.c0 ^^^ y.c0) == v.c0) <;> cases ((x.c1 ^^^ y.c1) == v.c1) <;>
    cases ((x.c2 ^^^ y.c2) == v.c2) <;> rfl

/-- The two row evaluations are scaled by their factors, and all three limbs are compared. -/
theorem finish (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m)
    (hmul : MulSpec) (hdot : DotSpec)
    {t : TState} {p sl : Array EW} {gamma value onInputs onInstance : EW}
    {st : MachineState} {inputs row : Array EW}
    (data : Opening a m t p sl orig)
    (hinputs : EWsAt orig.dmem (inRowA m) inputs.toList) (hi : inputs.size = 64)
    (hrow : EWsAt orig.dmem (comRowA m) row.toList) (hr : row.size = 64)
    (hpc : st.pc = Host.addrOf (k + b41Offset)) (hs : State m orig gamma value st.data)
    (hin : EWAt st.data.dmem (loc m 208) onInputs) (hon : EWAt st.data.dmem (loc m 232) onInstance)
    (cont : ∀ z, z.pc = Host.addrOf (k + b36Offset) → State m orig gamma value z.data →
      z.data.regs.X0 = okWord (onInputs * dot inputs sl + onInstance * gamma * dot row sl == value) →
      Eventually (step1 Host.exe) R z) : Eventually (step1 Host.exe) R st := by
  have hS := h.1
  have ls := data.out.2.1
  have ss : Source m orig (off (oA m) slicesOff) sl :=
    ⟨(external_out h).sub (by rw [ls]; native_decide), data.out.2.2⟩
  have si : Source m orig (inRowA m) inputs := by
    refine ⟨?_, hinputs⟩
    rw [hi, ← show off (inRowA m) 0 = inRowA m from NativeRustcVm.addr_add_zero _]
    exact (external_rows h).sub (by decide : 0 + 24 * 64 ≤ 24 * 128)
  have sr : Source m orig (comRowA m) row := by
    refine ⟨?_, hrow⟩
    rw [hr, ← show off (inRowA m) 1536 = comRowA m from NativeRustcVm.addr_add_add ..]
    exact (external_rows h).sub (by decide : 1536 + 24 * 64 ≤ 24 * 128)
  obtain ⟨wf41, m41⟩ := match_frame hS hs.body
  refine glue hp b41_in_code (by simp [b41]) run_b41 hpc hs wf41 m41 (by native_decide)
    fun c41 hm41 pc42 hs41 hd41 ↦ ?_
  refine evalDot (o := 176) h (by decide : F + dotStack ≤ N) hdot hs41 pc42 si ss (by native_decide) (by native_decide)
    (by rw [hi]; native_decide) (by rw [ls]; native_decide)
    (pointReg hm41 (r := .X0) rfl) ?_ ?_ ?_ ?_ fun z42 pc42' hs42 hiDot hk42 ↦ ?_
  · change (c41.data.regs.getXReg .X1).toBitVec = _
    rw [hm41.regs .X1 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    exact congrArg (· + 162816#64) hs.ready.x19
  · rw [hi]; exact congrArg BitVec.toNat (hm41.regs .X2 _ rfl)
  · change (c41.data.regs.getXReg .X3).toBitVec = _
    rw [hm41.regs .X3 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    exact congrArg (· + 872#64) hs.ready.x23
  · rw [ls]; exact congrArg BitVec.toNat (hm41.regs .X4 _ rfl)
  have hin42 := keepEW hS hs41.body hk42 (by native_decide) (by native_decide) (by decide : 208 + 24 ≤ F)
    (.inr (by native_decide)) (by rw [hd41]; exact hin)
  have hon42 := keepEW hS hs41.body hk42 (by native_decide) (by native_decide) (by decide : 232 + 24 ≤ F)
    (.inr (by native_decide)) (by rw [hd41]; exact hon)
  obtain ⟨wf42, m42⟩ := match_frame hS hs42.body
  refine glue hp b42_in_code (by simp [b42]) run_b42 (pc42'.trans (by rw [Nat.add_assoc]; rfl)) hs42 wf42 m42
    (by native_decide) fun c42 hm42 pc43 hs42' hd42 ↦ ?_
  refine mul h hmul hs42' pc43 (o := 256) (p := 208) (q := 176) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (pointReg hm42 (r := .X0) rfl) (pointReg hm42 (r := .X1) rfl) (pointReg hm42 (r := .X2) rfl)
    (by rw [hd42]; exact hin42)
    (by rw [hd42]; exact hiDot) fun z43 pc43' hs43 hiTerm hk43 ↦ ?_
  have hon43 := keepEW hS hs42'.body hk43 (by native_decide) (by native_decide) (by decide : 232 + 24 ≤ F)
    (.inl (by native_decide)) (by rw [hd42]; exact hon42)
  obtain ⟨wf43, m43⟩ := match_frame hS hs43.body
  refine glue hp b43_in_code (by simp [b43]) run_b43 (pc43'.trans (by rw [Nat.add_assoc]; rfl)) hs43 wf43 m43
    (by native_decide) fun c43 hm43 pc44 hs43' hd43 ↦ ?_
  refine mul h hmul hs43' pc44 (o := 304) (p := 232) (q := 328) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (pointReg hm43 (r := .X0) rfl) (pointReg hm43 (r := .X1) rfl) (pointReg hm43 (r := .X2) rfl)
    (by rw [hd43]; exact hon43)
    hs43'.ready.gammaAt fun z44 pc44' hs44 hgTerm hk44 ↦ ?_
  have hi44 := keepEW hS hs43'.body hk44 (by native_decide) (by native_decide) (by decide : 256 + 24 ≤ F)
    (.inl (by native_decide)) (by rw [hd43]; exact hiTerm)
  obtain ⟨wf44, m44⟩ := match_frame hS hs44.body
  refine glue hp b44_in_code (by simp [b44]) run_b44 (pc44'.trans (by rw [Nat.add_assoc]; rfl)) hs44 wf44 m44
    (by native_decide) fun c44 hm44 pc45 hs44' hd44 ↦ ?_
  refine evalDot (o := 176) h (by decide : F + dotStack ≤ N) hdot hs44' pc45 sr ss (by native_decide) (by native_decide)
    (by rw [hr]; native_decide) (by rw [ls]; native_decide)
    (pointReg hm44 (r := .X0) rfl) (congrArg UInt64.toBitVec (loaded hm44 (r := .X1) (o := 96) rfl hs44.ready.w96)) ?_ ?_ ?_
    fun z45 pc45' hs45 hrDot hk45 ↦ ?_
  · rw [hr]; exact congrArg BitVec.toNat (hm44.regs .X2 _ rfl)
  · change (c44.data.regs.getXReg .X3).toBitVec = _
    rw [hm44.regs .X3 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    exact congrArg (· + 872#64) hs44.ready.x23
  · rw [ls]; exact congrArg BitVec.toNat (hm44.regs .X4 _ rfl)
  have hi45 := keepEW hS hs44'.body hk45 (by native_decide) (by native_decide) (by decide : 256 + 24 ≤ F)
    (.inr (by native_decide)) (by rw [hd44]; exact hi44)
  have hg45 := keepEW hS hs44'.body hk45 (by native_decide) (by native_decide) (by decide : 304 + 24 ≤ F)
    (.inr (by native_decide)) (by rw [hd44]; exact hgTerm)
  obtain ⟨wf45, m45⟩ := match_frame hS hs45.body
  refine glue hp b45_in_code (by simp [b45]) run_b45 (pc45'.trans (by rw [Nat.add_assoc]; rfl)) hs45 wf45 m45
    (by native_decide) fun c45 hm45 pc46 hs45' hd45 ↦ ?_
  refine mul h hmul hs45' pc46 (o := 280) (p := 304) (q := 176) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (pointReg hm45 (r := .X0) rfl) (pointReg hm45 (r := .X1) rfl) (pointReg hm45 (r := .X2) rfl)
    (by rw [hd45]; exact hg45)
    (by rw [hd45]; exact hrDot) fun z46 pc46' hs46 hrTerm hk46 ↦ ?_
  have hi46 := keepEW hS hs45'.body hk46 (by native_decide) (by native_decide) (by decide : 256 + 24 ≤ F)
    (.inl (by native_decide)) (by rw [hd45]; exact hi45)
  obtain ⟨wf46, m46⟩ := match_frame hS hs46.body
  refine glue hp b46_in_code (by simp [b46]) run_b46 (pc46'.trans (by rw [Nat.add_assoc]; rfl)) hs46 wf46 m46
    (by native_decide) fun z hm' pc hs' _ ↦ ?_
  exact cont z (pc.trans (hp.label (j := b36Offset) label_19_at)) hs' (compare hm' rfl hs46.ready hi46 hrTerm)

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen.Check
