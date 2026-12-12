module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Check.Calls
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Exit
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Model

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen.Check

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Arrays NativeVm.Model
open NativeRustcVmArm.Vm.KeccakOpen
open NativeRustcVm (Region EWsAt)
open NativeRustcVm.KeccakGkr (off rowsOff slicesOff addInputWindows)

public section

variable [Host] {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m0 orig : MachineData} {k : Nat} {R : MachineState → Prop}

private theorem compare {m m' : MachineData} {S : SState} {v x y : EW}
    (hm : Match (Env.ofMachine m [(fbA m0, 296)]) S m')
    (hs : S.reg .X0 = some (.ite
      ((SBool.cmp .eq .W64 (.bin .eor .W64 (.reg .X0) (.reg .X23)) (.load 0 104 8)).ite
        (SBool.cmp .eq .W64 (.bin .eor .W64 (.reg .X1) (.reg .X24)) (.load 0 32 8))
        (.lit false)).not (.lit 0) (.lit 1)))
    (lo : NativeRustcVm.WordAt m.dmem (loc m0 104) v.c0)
    (hi : NativeRustcVm.WordAt m.dmem (loc m0 32) v.c1)
    (hx : Pair m .X23 .X24 = x) (hy : ewRet m = y) : m'.regs.X0 = okWord (x + y == v) := by
  have l := Sumcheck.load_word (env := Env.ofMachine m [(fbA m0, 296)]) (r := 0) lo
  have h := Sumcheck.load_word (env := Env.ofMachine m [(fbA m0, 296)]) (r := 0) hi
  apply UInt64.toBitVec_inj.mp
  rw [show m'.regs.X0.toBitVec = _ from hm.regs .X0 _ hs]
  have x0 := congrArg EW.c0 hx
  have x1 := congrArg EW.c1 hx
  have y0 : m.regs.getXReg .X0 = y.c0 := congrArg EW.c0 hy
  have y1 : m.regs.getXReg .X1 = y.c1 := congrArg EW.c1 hy
  simp only [Sym.eval, SBool.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, l, h,
    Env.ofMachine_regs, show m.regs.getXReg .X23 = x.c0 from x0,
    show m.regs.getXReg .X24 = x.c1 from x1, y0, y1]
  have e (u w : UInt64) : (u.toBitVec == w.toBitVec) = (u == w) := by
    by_cases hw : u = w
    · subst w; simp
    · have hne : u.toBitVec ≠ w.toBitVec := fun he ↦ hw (UInt64.toBitVec_inj.mp he)
      simp [beq_eq_false_iff_ne.mpr hw, beq_eq_false_iff_ne.mpr hne]
  have hw : (x + y == v) = ((x.c0 ^^^ y.c0) == v.c0 && (x.c1 ^^^ y.c1) == v.c1) := by
    cases x; cases y; cases v; rfl
  rw [← UInt64.toBitVec_xor, ← UInt64.toBitVec_xor, e, e, UInt64.xor_comm y.c0 x.c0,
    UInt64.xor_comm y.c1 x.c1, hw]
  cases ((x.c0 ^^^ y.c0) == v.c0) <;> cases ((x.c1 ^^^ y.c1) == v.c1) <;> rfl

/-- Blocks 40–45: scale the two dot products and compare their sum to the reduced claim. -/
theorem finish (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0)
    (hmul : MulSpec) (hdot : DotSpec)
    {t : TState} {p sl : Array EW} {gamma value onInputs onInstance : EW}
    {st : MachineState} {inputs row : Array EW}
    (data : DataAt a m0 t p sl gamma value orig)
    (hinputs : EWsAt orig.dmem (inRowA m0) inputs.toList) (hi : inputs.size = 64)
    (hrow : EWsAt orig.dmem (comRowA m0) row.toList) (hr : row.size = 64)
    (hpc : st.pc = Host.addrOf (k + b40Offset)) (hb : Body m0 st.data) (hs : Stable m0 orig st.data)
    (h22 : st.data.regs.X22.toBitVec = oA m0)
    (hin : Pair st.data .X23 .X25 = onInputs) (hon : ewRet st.data = onInstance)
    (cont : ∀ z, z.pc = Host.addrOf (k + b21Offset) → Body m0 z.data → Stable m0 orig z.data →
      z.data.regs.X0 = okWord (onInputs * dot inputs sl + onInstance * gamma * dot row sl == value) →
      Eventually (step1 Host.exe) R z) : Eventually (step1 Host.exe) R st := by
  have ls := data.out.2.1
  have ss : Source m0 orig (off (oA m0) 584) sl :=
    ⟨(external_out h).sub (by decide : 584 < 1608) (by rw [ls]; decide), data.out.2.2⟩
  have si : Source m0 orig (inRowA m0) inputs := by
    refine ⟨?_, hinputs⟩
    rw [hi]
    have he : off (inRowA m0) 0 = inRowA m0 := NativeRustcVm.addr_add_zero _
    rw [← he]
    exact (external_rows h).sub (by decide : 0 < 16 * 128) (by decide : 0 + 16 * 64 ≤ 16 * 128)
  have sr : Source m0 orig (comRowA m0) row := by
    refine ⟨?_, hrow⟩
    rw [hr]
    have he : off (inRowA m0) 1024 = comRowA m0 := NativeRustcVm.addr_add_add ..
    rw [← he]
    exact (external_rows h).sub (by decide : 1024 < 16 * 128) (by decide : 1024 + 16 * 64 ≤ 16 * 128)
  have d40 := hs.data h data
  obtain ⟨wf40, m40⟩ := match_body h hb
  refine block hp b40_in_code (by simp [b40]) e40 hpc hb hs wf40 m40 rfl (by decide) rfl
    fun c40 hm40 pc41 hb40 hs40 ↦ ?_
  refine eval₂ h (by decide : 272 + dotStack ≤ keccakOpenStack) hdot hb40 hs40 pc41 si ss ?_ ?_ ?_ ?_
    fun z41 pc41' hb41 hs41 hiDot sv41 ↦ ?_
  · rw [show c40.data.regs.X0.toBitVec = _ from hm40.regs .X0 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    have he := Sumcheck.load_word (env := Env.ofMachine st.data [(fbA m0, 296)]) (r := 0) d40.w16
    rw [he, UInt64.toBitVec_ofBitVec]
    rfl
  · rw [hi]; exact congrArg BitVec.toNat (hm40.regs .X1 _ rfl)
  · rw [show c40.data.regs.X2.toBitVec = _ from hm40.regs .X2 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    exact congrArg (· + 584#64) h22
  · rw [ls]; exact congrArg BitVec.toNat (hm40.regs .X3 _ rfl)
  refine block hp b41_in_code (by simp [b41]) e41 (pc41'.trans (by rw [Nat.add_assoc, b40_next]))
    hb41 hs41 (Env.wf_nil _) (match_nil _) rfl (by decide) rfl fun c41 hm41 pc42 hb41' hs41' ↦ ?_
  have a41 : ewRet c41.data = onInputs := by
    change Pair c41.data .X0 .X1 = _
    unfold Pair
    rw [moved hm41 (r' := .X23) rfl, moved hm41 (r' := .X25) rfl, sv41.1 .X23 rfl, sv41.1 .X25 rfl,
      moved hm40 (r' := .X23) rfl, moved hm40 (r' := .X25) rfl]
    exact hin
  have b41' : Pair c41.data .X2 .X3 = dot inputs sl := by
    unfold Pair
    rw [moved hm41 (r' := .X0) rfl, moved hm41 (r' := .X1) rfl]
    exact hiDot
  refine mul h hmul hb41' hs41' pc42 a41 b41' fun z42 pc42' hb42 hs42 hiTerm sv42 ↦ ?_
  have d42 := hs42.data h data
  obtain ⟨wf42, m42⟩ := match_body h hb42
  refine block hp b42_in_code (by simp [b42]) e42 (pc42'.trans (by rw [Nat.add_assoc, b41_next]))
    hb42 hs42 wf42 m42 rfl (by decide) rfl fun c42 hm42 pc43 hb42' hs42' ↦ ?_
  have a42 : ewRet c42.data = onInstance := by
    change Pair c42.data .X0 .X1 = _
    unfold Pair
    rw [moved hm42 (r' := .X19) rfl, moved hm42 (r' := .X26) rfl, sv42.1 .X19 rfl, sv42.1 .X26 rfl,
      moved hm41 (r' := .X19) rfl, moved hm41 (r' := .X26) rfl, sv41.1 .X19 rfl, sv41.1 .X26 rfl,
      moved hm40 (r' := .X0) rfl, moved hm40 (r' := .X1) rfl]
    exact hon
  have b42' : Pair c42.data .X2 .X3 = gamma := by
    unfold Pair
    rw [loaded hm42 rfl d42.w136, loaded hm42 rfl d42.w128]
  refine mul h hmul hb42' hs42' pc43 a42 b42' fun z43 pc43' hb43 hs43 hgTerm sv43 ↦ ?_
  have d43 := hs43.data h data
  obtain ⟨wf43, m43⟩ := match_body h hb43
  refine block hp b43_in_code (by simp [b43]) e43 (pc43'.trans (by rw [Nat.add_assoc, b42_next]))
    hb43 hs43 wf43 m43 rfl (by decide) rfl fun c43 hm43 pc44 hb43' hs43' ↦ ?_
  refine eval₂ h (by decide : 272 + dotStack ≤ keccakOpenStack) hdot hb43' hs43' pc44 sr ss
    (congrArg UInt64.toBitVec (loaded (r := .X0) hm43 rfl d43.w96)) ?_ ?_ ?_
    fun z44 pc44' hb44 hs44 hrDot sv44 ↦ ?_
  · rw [hr]; exact congrArg BitVec.toNat (hm43.regs .X1 _ rfl)
  · rw [show c43.data.regs.X2.toBitVec = _ from hm43.regs .X2 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    have hreg : z43.data.regs.getXReg .X22 = st.data.regs.getXReg .X22 := by
      rw [sv43.1 .X22 rfl, moved hm42 rfl, sv42.1 .X22 rfl, moved hm41 rfl, sv41.1 .X22 rfl, moved hm40 rfl]
    exact congrArg (· + 584#64) ((congrArg UInt64.toBitVec hreg).trans h22)
  · rw [ls]; exact congrArg BitVec.toNat (hm43.regs .X3 _ rfl)
  refine block hp b44_in_code (by simp [b44]) e44 (pc44'.trans (by rw [Nat.add_assoc, b43_next]))
    hb44 hs44 (Env.wf_nil _) (match_nil _) rfl (by decide) rfl fun c44 hm44 pc45 hb44' hs44' ↦ ?_
  have a44 : ewRet c44.data = onInstance * gamma := by
    change Pair c44.data .X0 .X1 = _
    unfold Pair
    rw [moved hm44 (r' := .X19) rfl, moved hm44 (r' := .X20) rfl, sv44.1 .X19 rfl, sv44.1 .X20 rfl,
      moved hm43 (r' := .X0) rfl, moved hm43 (r' := .X1) rfl]
    exact hgTerm
  have b44' : Pair c44.data .X2 .X3 = dot row sl := by
    unfold Pair
    rw [moved hm44 (r' := .X0) rfl, moved hm44 (r' := .X1) rfl]
    exact hrDot
  refine mul h hmul hb44' hs44' pc45 a44 b44' fun z45 pc45' hb45 hs45 hrTerm sv45 ↦ ?_
  have xi : Pair z45.data .X23 .X24 = onInputs * dot inputs sl := by
    unfold Pair
    rw [sv45.1 .X23 rfl, sv45.1 .X24 rfl, moved hm44 rfl, moved hm44 rfl, sv44.1 .X23 rfl, sv44.1 .X24 rfl,
      moved hm43 rfl, moved hm43 rfl, sv43.1 .X23 rfl, sv43.1 .X24 rfl,
      moved hm42 (r' := .X0) rfl, moved hm42 (r' := .X1) rfl]
    exact hiTerm
  have d45 := hs45.data h data
  obtain ⟨wf45, m45⟩ := match_body h hb45
  refine block hp b45_in_code (by simp [b45]) e45 (pc45'.trans (by rw [Nat.add_assoc, b44_next]))
    hb45 hs45 wf45 m45 rfl (by decide) rfl fun z hm' pc hb' hs' ↦ ?_
  refine cont z (pc.trans (label_at hp b21_in_code rfl)) hb' hs' ?_
  exact compare hm' rfl d45.w104 d45.w32 xi hrTerm

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen.Check
