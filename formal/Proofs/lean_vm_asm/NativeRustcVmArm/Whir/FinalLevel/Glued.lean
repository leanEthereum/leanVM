module

public import NativeRustcVmArm.Whir.FinalLevel.GluedStep

/-! Initialize the weight from the basis result, then include every glued claim. -/

namespace NativeRustcVmArm.Whir.FinalLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir NativeRustcVmArm.Vm.FinalLevel
open NativeRustcVm (EWAt WordAt)
open NativeRustcVmArm.Transcript (load_ofMachine load_of_wordAt eval_ptr wordAt_write)

public section

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {level : LeanVM.Parameters.Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {w : WhirStateW} {m0 : MachineData} {k : Nat}

private theorem loop (hp : Placed code k) (c : Ctx a s0 level ba b w m0)
    (hge : ∀ g, Spec (Labels.label NativeRustcVmArm.Vm.GluedEval.entryLabel) (GluedEvalPre g) (GluedEvalPost g))
    {folded tail : Array EW} {claim : EW} {s5 : TState}
    (done : ∀ u : MachineState, u.pc = Host.addrOf (k + b37Offset) →
      FinalData a m0 u.data w folded tail claim s5 →
      u.data.regs.X22 = (finalWeight m0.regs.X6.toNat b w tail).c0 →
      WordAt u.data.dmem (loc m0 2088) (finalWeight m0.regs.X6.toNat b w tail).c1 →
      WordAt u.data.dmem (loc m0 2096) (finalWeight m0.regs.X6.toNat b w tail).c2 →
      Eventually (step1 Host.exe) (Goal a s0 level b w m0) u) :
    ∀ n i (st : MachineState), i + n = w.glued.size → i < w.glued.size →
      st.pc = Host.addrOf (k + b32Offset) → GInv a m0 st.data b w folded tail claim s5 i →
      Eventually (step1 Host.exe) (Goal a s0 level b w m0) st := by
  intro n
  induction n with
  | zero => intro i st hn hi; exact absurd hi (by omega)
  | succ n ih =>
    intro i st hn hi hpc h
    exact gstep hp c hge hpc hi h (fun u hpc' hi' h' ↦ ih (i + 1) u (by omega) hi' hpc' h') done

/-- The basis weight is available before `b30`. A zero glued count goes directly to the terminal
call; a nonzero count consumes exactly that many 2576-byte records. -/
theorem glued (hp : Placed code k) (c : Ctx a s0 level ba b w m0)
    (hge : ∀ g, Spec (Labels.label NativeRustcVmArm.Vm.GluedEval.entryLabel) (GluedEvalPre g) (GluedEvalPost g))
    {st : MachineState} {folded tail : Array EW} {claim : EW} {s5 : TState}
    (hpc : st.pc = Host.addrOf (k + b30Offset)) (h : FinalData a m0 st.data w folded tail claim s5)
    (h29 : st.data.regs.X29.toBitVec = pA m0) (h26 : st.data.regs.X26.toNat = (w.alphas ++ tail).size)
    (hval : EWAt st.data.dmem (loc m0 2112) (weightAt m0.regs.X6.toNat b w tail 0))
    (done : ∀ u : MachineState, u.pc = Host.addrOf (k + b37Offset) →
      FinalData a m0 u.data w folded tail claim s5 →
      u.data.regs.X22 = (finalWeight m0.regs.X6.toNat b w tail).c0 →
      WordAt u.data.dmem (loc m0 2088) (finalWeight m0.regs.X6.toNat b w tail).c1 →
      WordAt u.data.dmem (loc m0 2096) (finalWeight m0.regs.X6.toNat b w tail).c2 →
      Eventually (step1 Host.exe) (Goal a s0 level b w m0) u) :
    Eventually (step1 Host.exe) (Goal a s0 level b w m0) st := by
  let wt := weightAt m0.regs.X6.toNat b w tail 0
  let n := w.glued.size
  have hn : n ≤ 5 := c.wa.glued_le
  have hin : WhirIn m0 (pA m0) 760 finalLevelStack := whirIn_pre c.pIn (by native_decide)
  have hwf := c.wf1 h.fr hin
  have hm := c.match1 (n := 760) (r := .X29) h.fr h29
  have lcount : (fenv m0 st.data [(pA m0, 760)]).load 1 752 8 = w.glued.size.toUInt64.toBitVec :=
    load_ofMachine (r := 1) (o := 752) rfl (c.glued_len h.fr)
  have natcnt : ((fenv m0 st.data [(pA m0, 760)]).load 1 752 8).toNat = n := by
    rw [lcount, UInt64.toNat_toBitVec, Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  refine exec_at (inf hp b30_in_code (by simp [b30])) run_b30 hwf hpc hm fun u hu hpu ↦ ?_
  have hu' : Match (fenv m0 st.data [(pA m0, 760)]) (after b30 (wS 760)) u.data := after_eq run_b30 ▸ hu
  have wr : ∀ y ∈ (after b30 (wS 760)).mem, y.r = 0 ∧ y.off + y.n ≤ 2160 := by native_decide
  have hfu := c.fr_block h.fr hm hu' hwf rfl wr
  have hs := c.suffix_stk hu' hwf wr
  have hmass : 24 * folded.size ≤ 768 := by
    rw [h.size]; have : 2 ^ mu m0 ≤ 32 := Nat.pow_le_pow_right (by native_decide) c.mu5; omega
  have du := h.saved hfu (fun r hr ↦ reg_of hu' (kept_of (by native_decide) r hr) rfl)
    (NativeRustcVm.Layout.BytesAt.of_same h.fold (Ctx.same_block hu' hwf (o := 32) (len := 768)
      (by native_decide) (by native_decide)) (by rwa [NativeRustcVm.length_ewsBytes, Array.length_toList]))
    (NativeRustcVm.Layout.BytesAt.of_same h.point (c.same_in hs c.point_in) (by
      have := c.alphas
      change w.alphas.size + mu m0 ≤ 30 at this
      simp only [NativeRustcVm.length_ewsBytes, Array.length_toList, Array.size_append, h.tail_size]
      omega))
    (word_same h.ptr (Ctx.same_block hu' hwf (by native_decide) (by native_decide)))
    (word_same h.claimHigh (Ctx.same_block hu' hwf (by native_decide) (by native_decide)))
    (c.ts_stk (hu'.kept hwf) hs h.ts)
  obtain ⟨l0, l1, l2⟩ := frame_load_ew (rs := [(pA m0, 760)]) hval
  have x22 : u.data.regs.X22 = wt.c0 := reg_of hu (r := .X22) (v := .load 0 2112 8) rfl l0
  have wm : WordAt u.data.dmem (loc m0 2088) wt.c1 := by
    have hw := wordAt_write hu' (r := 0) (o := 2088) rfl (by decide : 2088 + 8 ≤ 2256)
      (v := .load 0 2120 8) (by native_decide)
    simpa only [Sym.eval, l1, UInt64.ofBitVec_toBitVec] using hw
  have wh : WordAt u.data.dmem (loc m0 2096) wt.c2 := by
    have hw := wordAt_write hu' (r := 0) (o := 2096) rfl (by decide : 2096 + 8 ≤ 2256)
      (v := .load 0 2128 8) (by native_decide)
    simpa only [Sym.eval, l2, UInt64.ofBitVec_toBitVec] using hw
  let cnt := Sym.ite (.cmp .ult .W64 (.load 1 752 8) (.lit 6))
    (.bin .mul .W64 (.load 1 752 8) (.lit 2576)) (.lit 0)
  have vcount : (cnt.eval (fenv m0 st.data [(pA m0, 760)])).toNat = 2576 * n := by
    dsimp only [cnt]
    rw [ite_ult (by exact natcnt.trans_lt (by omega)) (by native_decide)]
    sym_simp
    rw [BitVec.toNat_mul, natcnt]
    change (n * 2576) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  have x24 : u.data.regs.X24.toNat = 2576 * n :=
    (congrArg BitVec.toNat (hu.regs .X24 cnt rfl)).trans vcount
  have x21 : u.data.regs.X21.toBitVec = gluedAddr m0 0 := by
    rw [show u.data.regs.X21.toBitVec = _ from hu.regs .X21
      (.ite (.cmp .ult .W64 (.load 1 752 8) (.lit 6)) (.ptr 1 760) (.lit 8)) rfl,
      ite_ult (by exact natcnt.trans_lt (by omega)) (by native_decide)]
    rfl
  simp only [PcOk] at hpu
  change u.pc = (if (SBool.cmp .eq .W64 cnt (.lit 0)).eval (fenv m0 st.data [(pA m0, 760)]) = true
    then Labels.label label_22 else Host.addrOf (k + b30Offset + b30.length)) at hpu
  have hb : (SBool.cmp .eq .W64 cnt (.lit 0)).eval (fenv m0 st.data [(pA m0, 760)]) = decide (n = 0) := by
    simp only [SBool.eval, CmpOp.apply, low_W64]
    rw [bv_beq_toNat, vcount]
    change decide (2576 * n = 0) = decide (n = 0)
    simp
  rw [hb] at hpu
  by_cases hz : n = 0
  · simp only [hz, decide_true, ↓reduceIte] at hpu
    have hw : wt = finalWeight m0.regs.X6.toNat b w tail := by rw [← weightAt_size, show w.glued.size = 0 from hz]
    exact done u (hpu.trans (hp.label label_22_at)) du (hw ▸ x22) (hw ▸ wm) (hw ▸ wh)
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpu
    refine c.fblock hp b31_in_code (by simp [b31]) run_b31 rfl rfl
      (hpu.trans (by rw [Nat.add_assoc, b30_next])) hfu fun v hv hpv hfv hdv hkv ↦ ?_
    have hpv' := hpv.trans (by rw [Nat.add_assoc, b31_next])
    have v29 : v.data.regs.X29 = wt.c1 := reg_of hv (r := .X29) (v := .load 0 2088 8) rfl
      (load_of_wordAt wm)
    have v25 : v.data.regs.X25 = wt.c2 := reg_of hv (r := .X25) (v := .load 0 2096 8) rfl
      (load_of_wordAt wh)
    exact loop hp c hge done n 0 v (Nat.zero_add _) (Nat.pos_of_ne_zero hz) hpv'
      ⟨du.regs hfv hdv (fun r hr ↦ hkv r (kept_of (by native_decide) r hr)),
        (congrArg UInt64.toNat ((hkv .X26 rfl).trans (reg_of hu (r := .X26) (v := .reg .X26) rfl rfl))).trans h26,
        (congrArg UInt64.toBitVec (hkv .X21 rfl)).trans x21,
        (congrArg UInt64.toNat (hkv .X24 rfl)).trans x24, (hkv .X22 rfl).trans x22, v29, v25⟩

end
end NativeRustcVmArm.Whir.FinalLevel
