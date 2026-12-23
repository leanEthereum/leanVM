module

public import Bridge.NativeRustcVmArm.Code.Vm.SumcheckOfSumcheckPlain.Names
public import NativeRustcVmArm.Tables.TableSumcheck.Entry
public import NativeRustcVmArm.Bus.GkrModel

/-!
# `table_sumcheck`: the sumcheck

`b2` calls the plain sumcheck with degree parameter `4`, `n` rounds, and the mutable target.
Its `Option<EW>` is at `736`, its challenge slots at `16`. `b3` branches on `None`.
-/

namespace NativeRustcVmArm.Tables.TableSumcheck

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TableSumcheck
open NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeVm.Model NativeRustcVm.Tables
open NativeRustcVmArm.Sumcheck (Ctx At)
open NativeRustcVm (ewOf)

public section

section
variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {heights : Array Nat} {bus : BusResultW}
  {m0 : MachineData}

/-- On success, the cubic challenges are at `16`, the claim at `744`, and the transcript
contains the sumcheck's next state. -/
theorem sum (hp : Placed code k)
    (hsc : ∀ a s c, Spec (Labels.label NativeRustcVmArm.Vm.SumcheckOfSumcheckPlain.entryLabel)
      (SumcheckPlainPre a s c) (SumcheckPlainPost a s c))
    (hpre : TableSumcheckPre a s heights bus m0) {n : Nat} (hn : heights.foldl max 0 = n)
    (hn30 : n ≤ 30) {m : MachineData}
    (hfr : Fr m0 1008 tableSumcheckStack slots keep (outs m0) m)
    (rg : Regs m0 m n) (hx25 : m.regs.getXReg .X25 = m0.regs.X4)
    (hts : TStateAt m.dmem m0.regs.X0.toBitVec a s)
    (hcp : NativeRustcVm.EWAt m.dmem m0.regs.X4.toBitVec (ewOf m0.dmem m0.regs.X4.toBitVec))
    (cont : ∀ (m3 : MachineData) (xs : Array EW) (c : EW) (s1 : TState),
      Fr m0 1008 tableSumcheckStack slots keep (outs m0) m3 → Regs m0 m3 n →
      (sumcheckPlain (ewOf m0.dmem m0.regs.X4.toBitVec) 4 n).run s = some ((xs, c), s1) →
      TStateAt m3.dmem m0.regs.X0.toBitVec a s1 → xs.size = n →
      (∀ i (h : i < xs.size), ewOf m3.dmem (fb m0 + BitVec.ofNat 64 (16 + 24 * i)) = xs[i]) →
      ewOf m3.dmem (fb m0 + BitVec.ofNat 64 744) = c →
      Eventually (step1 Host.exe) (Goal a s heights bus m0) ⟨m3, Host.addrOf (k + NativeRustcVmArm.Vm.TableSumcheck.b4Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s heights bus m0) ⟨m, Host.addrOf (k + NativeRustcVmArm.Vm.TableSumcheck.b2Offset)⟩ := by
  have hpre' := hpre
  obtain ⟨hS, hrc, -, hts0, htok, -, -, -, -, -, -, -, -, -, hc, -⟩ := hpre'
  have hN := hS.2.1
  have cx : Ctx m0 m0.regs.X0.toBitVec a tableSumcheckStack 1008 :=
    Bus.Gkr.ctx_of hS hrc hts0 htok N_ge rfl
  have hor := outs_not_rc hpre cx
  have hof := outs_not_frame hpre cx
  refine Bus.Gkr.Fr.runBlock hS N_ge rfl hfr (b2_in_code.trans hp.1 (by simp [b2])) run_b2 rfl rfl
    (by native_decide) (by native_decide) fun st hfr1 hd1 hm1 hpc1 ↦ ?_
  change Match (Env.ofMachine m [(fb m0, 1008)]) (Bus.after b2 sF) st.data at hm1
  obtain ⟨-, -, g0, g1, g2, g3, g4, g5, gm⟩ := ok_b2
  have e0 : st.data.regs.X0.toBitVec = fb m0 + BitVec.ofNat 64 736 := by
    show (st.data.regs.getXReg .X0).toBitVec = _
    rw [hm1.regs .X0 _ g0, eval_ptr0]; rfl
  have e1 : st.data.regs.X1.toBitVec = m0.regs.X0.toBitVec :=
    congrArg UInt64.toBitVec ((Bus.Gkr.reg_of hm1 g1).trans rg.x23)
  have e2 : st.data.regs.X2.toBitVec = m0.regs.X4.toBitVec :=
    congrArg UInt64.toBitVec ((Bus.Gkr.reg_of hm1 g2).trans hx25)
  have e3 : st.data.regs.X3.toNat = 4 := congrArg BitVec.toNat (Bus.Gkr.reg_lit hm1 g3)
  have e4 : st.data.regs.X4.toBitVec = fb m0 + BitVec.ofNat 64 16 := by
    show (st.data.regs.getXReg .X4).toBitVec = _
    rw [hm1.regs .X4 _ g4, eval_ptr0]; rfl
  have e5 : st.data.regs.X5.toNat = n := by
    show (st.data.regs.getXReg .X5).toNat = n
    rw [Bus.Gkr.reg_of hm1 g5]; exact rg.x24
  have rg1 : Regs m0 st.data n := rg.of fun r hr ↦ Bus.Gkr.reg_of hm1 (reg_keep gm (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
  have hat := Bus.Gkr.Fr.at_ cx hfr1 hor
  have hle : 1008 + sumcheckPlainStack ≤ tableSumcheckStack := by
    unfold tableSumcheckStack; omega
  have hpre1 : SumcheckPlainPre a s (ewOf m0.dmem m0.regs.X4.toBitVec) st.data := by
    unfold SumcheckPlainPre SumcheckOk
    rw [e0, e1, e2, e3, e4, e5]
    refine ⟨cx.stackOk hat hle, cx.rcAt hat hle, by rwa [hd1], cx.tstateOk hat hle,
      by native_decide, by native_decide, cx.outOk hat hle (o := 736) (n := 32) (by omega),
      cx.outOk hat hle (o := 16) (n := 24 * n) (by omega), ?_, by rwa [hd1],
      cx.outOk_sub hat hle hc, ?_, ?_⟩
    · unfold Apart
      rw [fb_add hS N_ge (by omega), fb_add hS N_ge (by omega)]
      omega
    · exact (cx.apart_of_stack (by decide : 736 + 32 ≤ 1008) hc.2.2.2.2.1).symm
    · exact (cx.apart_of_stack (show 16 + 24 * n ≤ 1008 by omega) hc.2.2.2.2.1).symm
  have hpc1' : st.pc = Labels.label NativeRustcVmArm.Vm.SumcheckOfSumcheckPlain.entryLabel ∧
      retOf st.data = Host.addrOf (k + NativeRustcVmArm.Vm.TableSumcheck.b3Offset) := hpc1
  refine Bus.Gkr.Fr.callLocal (o := 16) (n := 752)
    (X := fun q ↦ InRange (fb m0 + BitVec.ofNat 64 736) 32 q ∨
      InRange (fb m0 + BitVec.ofNat 64 16) (24 * n) q ∨
      InRange m0.regs.X4.toBitVec 24 q ∨ InRange m0.regs.X0.toBitVec tstateBytes q)
    hfr1 hN hle keep_callee (by native_decide) (by omega) hof (fun q hq ↦ ?_)
    (hsc a s (ewOf m0.dmem m0.regs.X4.toBitVec)) hpc1' hpre1
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun q h ↦ ?_, hq.2.2⟩)
    fun m2 hfr2 hq2 hcs2 _ ↦ ?_
  · rcases hq with h | h | h | h
    · exact .inr (inRange_fb hS N_ge (by omega) (by omega) (by omega) h)
    · exact .inr (inRange_fb hS N_ge (by omega) (by omega) (by omega) h)
    · exact .inl (.inr (.inr h))
    · exact .inl (.inl h)
  · rw [e0, e4, e5, e2, e1] at h
    rcases h with h | h | h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))
    · exact .inl h
  obtain ⟨⟨o1, o2, o3⟩, -, -⟩ := hq2
  rw [e3, e5] at o1 o2 o3
  rw [e0] at o1
  rw [e4] at o2
  rw [e1] at o3
  have hcs : ∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24],
      m2.regs.getXReg r = st.data.regs.getXReg r := fun r hr ↦ hcs2 r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  have rg2 := rg1.of hcs
  -- `b3`: the `Option`'s tag.
  refine Bus.Gkr.Fr.runBlock hS N_ge rfl hfr2 (b3_in_code.trans hp.1 (by simp [b3])) run_b3'
    ok_b3.2.1 ok_b3.1 (keep_of_mids ok_b3.2.2) (by native_decide) fun st3 hfr3 hd3 hm3 hpc3 ↦ ?_
  have rg3 := rg2.of fun r hr ↦ Bus.Gkr.reg_of hm3 (reg_keep ok_b3.2.2 (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
  have htag : ∀ w : UInt64, NativeRustcVm.WordAt m2.dmem (fb m0 + BitVec.ofNat 64 736) w →
      (Env.ofMachine m2 [(base m0 1008, 1008)]).load 0 736 8 = w.toBitVec := fun w h ↦
    load_word h
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64] at hpc3
  cases hr : (sumcheckPlain (ewOf m0.dmem m0.regs.X4.toBitVec) 4 n).run s with
  | none =>
    rw [hr] at o1
    rw [htag 0 o1] at hpc3
    simp only [show ((0 : UInt64).toBitVec == BitVec.ofNat 64 0) = true from rfl,
      ↓reduceIte] at hpc3
    have hres : res s heights bus m0 = none := by
      rw [res, tableSumcheck_run, hn, hr]; rfl
    exact Bus.Gkr.at_pc (hpc3.trans (hp.label (j := NativeRustcVmArm.Vm.TableSumcheck.b11Offset) NativeRustcVmArm.Vm.TableSumcheck.label_7_at)) (fail10 hp hS hfr3 hres)
  | some p =>
    obtain ⟨⟨xs, c⟩, s1⟩ := p
    rw [hr] at o1 o2 o3
    obtain ⟨o1a, o1b⟩ := o1
    rw [htag 1 o1a] at hpc3
    simp only [show ((1 : UInt64).toBitVec == BitVec.ofNat 64 0) = false from rfl,
      Bool.false_eq_true, ↓reduceIte] at hpc3
    rw [show k + NativeRustcVmArm.Vm.TableSumcheck.b3Offset + b3.length = k + NativeRustcVmArm.Vm.TableSumcheck.b4Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.TableSumcheck.b3_next]] at hpc3
    have hsz : xs.size = n := by
      have h' : NativeRustcVm.Sumcheck.sumcheckFn (ewOf m0.dmem m0.regs.X4.toBitVec) 4 (fun _ ↦ none) n s =
          some ((xs, c), s1) := by
        rw [NativeRustcVm.Sumcheck.sumcheckFn_none]; exact hr
      exact Bus.Gkr.sumcheckFn_size _ _ _ n h'
    have hsl := o2 xs c s1 rfl
    refine Bus.Gkr.at_pc hpc3 (cont st3.data xs c s1 hfr3 rg3 hr (by rw [hd3]; exact o3 _ _ rfl)
      hsz (fun i hi ↦ ?_) ?_)
    · rw [hd3]
      have := NativeRustcVm.ewsAt_getElem hsl (i := i) (by simpa using hi)
      rw [NativeRustcVm.addr_add_add] at this
      simpa using NativeRustcVm.ewOf_of_ewAt this
    · rw [hd3]
      have := NativeRustcVm.ewOf_of_ewAt o1b
      rwa [off, NativeRustcVm.addr_add_add] at this

end

end

end NativeRustcVmArm.Tables.TableSumcheck
