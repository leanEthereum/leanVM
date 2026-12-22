module

public import Bridge.NativeRustcVmArm.Code.Vm.TStateSumcheckRoundPoly.Names
public import NativeRustcVmArm.Sumcheck.Plain.Frame

/-! Read a round's polynomial with no equality constraint, or reject. -/
namespace NativeRustcVmArm.Sumcheck.Plain

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.SumcheckOfSumcheckPlain
open NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeVm.Model NativeRustcVm.Sumcheck

set_option linter.concreteInstances false

@[expose] public section

/-- At `b5`, round `i`'s polynomial is in the message buffer and its challenge is still unsqueezed. -/
structure Mid (a : NativeRustcVm.Region) (s : TState) (c : EW) (m0 : MachineData) (i : Nat)
    (xs msg : Array EW) (s1 : TState) (m : MachineData) : Prop where
  fr : FrP m0 m
  lt : i < nP m0
  fixed : Fixed m0 m
  x23 : (m.regs.getXReg .X23).toBitVec = slP m0 + BitVec.ofNat 64 (24 * i)
  x24 : (m.regs.getXReg .X24).toBitVec = BitVec.ofNat 64 (24 * (nP m0 - i))
  run : (sumcheckFn c (cntP m0) (fun _ ↦ none) (i + 1)).run s =
    some ((xs.push s1.sponge.squeeze.1, polyEval msg s1.sponge.squeeze.1),
      { s1 with sponge := s1.sponge.squeeze.2 })
  xsz : xs.size = i
  xs : NativeRustcVm.EWsAt m.dmem (slP m0) xs.toList
  msz : msg.size = cntP m0
  msg : NativeRustcVm.EWsAt m.dmem (fb m0 + BitVec.ofNat 64 8) msg.toList
  ts : TStateAt m.dmem (tP m0) a s1

/-- Either a completed rejection or a success ready for the exit copy. -/
abbrev Goal [Host] (a : NativeRustcVm.Region) (s : TState) (c : EW) (m0 : MachineData) (k : Nat)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ SumcheckPlainPost a s c m0 st.data) ∨
    (st.pc = Host.addrOf (k + b8Offset) ∧ Done a s c m0 st.data)

end

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {c : EW} {m0 : MachineData} {k : Nat}

/-- `b3` calls the round reader with the mutable claim and a local `None`; `b4` tests success. -/
theorem head_spec (hp : Placed code k)
    (hrp : ∀ a s c e, Spec (Labels.label NativeRustcVmArm.Vm.TStateSumcheckRoundPoly.entryLabel)
      (RoundPolyPre a s c e) (RoundPolyPost a s c e))
    (hpre : SumcheckPlainPre a s c m0) {i : Nat} {m : MachineData} (hi : Inv a s c m0 i m) :
    Eventually (step1 Host.exe)
      (fun st ↦ Goal a s c m0 k st ∨
        (st.pc = Host.addrOf (k + b5Offset) ∧ ∃ xs msg s1, Mid a s c m0 i xs msg s1 st.data))
      ⟨m, Host.addrOf (k + b3Offset)⟩ := by
  have g := geo hpre
  have hS := g.ok.1
  obtain ⟨ci, ⟨xs, si, hrun, hsz, hxs, hts⟩, hci⟩ := hi.run
  have hlt := hi.lt
  have hxslen : xs.toList.length ≤ nP m0 := by simp [hsz]; omega
  have hk3 := b3_in_code.trans hp.1 (by simp [b3])
  have hk4 := b4_in_code.trans hp.1 (by simp [b4])
  let env := Env.ofMachine m [(fb m0, 224)]
  have hwf := Bus.wf_frame (F := 224) hS (by native_decide) hi.fr.kept
  have hm : Match env frS m := Bus.match_frame hS (by native_decide) (by native_decide) hi.fr.sp
  refine exec_then hk3 run_b3 hwf hm fun st3 hm3 hpc3 ↦ ?_
  have hm3A : Match env (after b3 frS) st3.data := by rw [after_eq run_b3]; exact hm3
  have hW3 : ∀ w ∈ (after b3 frS).mem, w.r = 0 ∧ w.off + w.n ≤ 224 ∧
      ∀ p ∈ slotsP, w.off + w.n ≤ p.1 ∨ p.1 + 8 ≤ w.off := by
    rw [after_eq run_b3]; native_decide
  have hfr3 : FrP m0 st3.data :=
    Bus.Fr.block hi.fr g.hN (by native_decide) hm3A hwf (by rw [after_eq run_b3]) hW3
      (by rw [after_eq run_b3]; native_decide) slotsP8
  have hWr3 : ∀ q, Written env (after b3 frS) q → InRange (stackBelow m0 sumcheckPlainStack) sumcheckPlainStack q :=
    fun q hq ↦ g.ctx.inRange_frame (Written.inRange rfl g.ctx.noWrap_fr
      (fun w hw ↦ ⟨(hW3 w hw).1, (hW3 w hw).2.1⟩) hq)
  have hs3 := hm3A.sameOutside hwf
  have hts3 := g.t_keep hs3 (hm3A.kept hwf) (fun q hq ↦ .inl (hWr3 q hq)) hts
  have hxs3 := g.sl_keep hs3 (fun q hq ↦ .inl (hWr3 q hq)) hxslen hxs
  have hci3 := g.claim_keep hs3 (fun q hq ↦ .inl (hWr3 q hq)) hci
  have heq : OptEWAt st3.data.dmem (fb m0 + BitVec.ofNat 64 128) none :=
    NativeRustcVmArm.Sumcheck.Match.wordAt_write hm3 (r := 0) (o := 128) rfl (by native_decide)
      (v := .lit 0) (by native_decide)
  have hx0 : st3.data.regs.X0.toBitVec = tP m0 :=
    (hm3.regs .X0 _ rfl).trans (congrArg UInt64.toBitVec hi.fixed.x22)
  have hx1 : st3.data.regs.X1.toNat = cntP m0 :=
    congrArg BitVec.toNat ((hm3.regs .X1 _ rfl).trans (congrArg UInt64.toBitVec hi.fixed.x21))
  have hx2 : st3.data.regs.X2.toBitVec = cpP m0 :=
    (hm3.regs .X2 _ rfl).trans (congrArg UInt64.toBitVec hi.fixed.x20)
  have hx3 : st3.data.regs.X3.toBitVec = fb m0 + BitVec.ofNat 64 128 := hm3.regs .X3 _ rfl
  have hx4 : st3.data.regs.X4.toBitVec = fb m0 + BitVec.ofNat 64 8 := hm3.regs .X4 _ rfl
  have fixed3 := hi.fixed.of_match hm3 (by native_decide)
  refine call_then hpc3 (hrp a si ci none) (g.roundPolyPre hfr3 hts3 hci3 heq hx0 hx1 hx2 hx3 hx4)
    fun st4 hpc4 hpost4 ↦ ?_
  obtain ⟨hfr4, hmsg, hsl4, -⟩ := g.afterRoundPoly hfr3 hpost4 hx0 hx4 keepP_saved
  have hok4 := hpost4.1
  have hsv4 := hpost4.2.2.2.2
  rw [hx1] at hok4 hmsg
  have fixed4 := fixed3.saved hsv4
  have hx23 : (st4.data.regs.getXReg .X23).toBitVec = slP m0 + BitVec.ofNat 64 (24 * i) := by
    rw [hsv4.1 .X23 rfl, regKeep hm3 rfl]; exact hi.x23
  have hx24 : (st4.data.regs.getXReg .X24).toBitVec = BitVec.ofNat 64 (24 * (nP m0 - i)) := by
    rw [hsv4.1 .X24 rfl, regKeep hm3 rfl]; exact hi.x24
  have hwf4 := Bus.wf_frame (F := 224) hS (by native_decide) hfr4.kept
  have hm4 : Match (Env.ofMachine st4.data [(fb m0, 224)]) frS st4.data :=
    Bus.match_frame hS (by native_decide) (by native_decide) hfr4.sp
  refine exec_at hk4 run_b4 hwf4 hpc4 hm4 fun st5 hm5 hpc5 ↦ ?_
  obtain ⟨hfr5, hd5⟩ := frBlock hfr4 hS (by native_decide) (by native_decide) hm5 rfl rfl (by native_decide) (by native_decide)
  have fixed5 := fixed4.of_match hm5 (by native_decide)
  have hX0 : (Env.ofMachine st4.data [(fb m0, 224)]).regs .X0 = st4.data.regs.X0.toBitVec := rfl
  simp only [PcOk, SBool.eval, Sym.eval, hX0, getLsbD_low_zero] at hpc5
  cases hr : (sumcheckRoundPoly (cntP m0) ci none).run si with
  | none =>
    rw [hr] at hok4
    have hpc : st5.pc = Host.addrOf (k + b9Offset) := by
      rw [hpc5, hok4]; simp [okWord, hp.label (j := b9Offset) label_5_at]
    have hnone := sumcheckFn_run_none_le (sumcheckFn_run_succ_none hrun hr) (show i + 1 ≤ nP m0 by omega)
    obtain ⟨d, pc⟩ := st5
    simp only at hpc
    subst hpc
    exact Eventually.mono (exit_fail hp hpre hfr5 fixed5.x19 hnone) fun st h ↦ .inl (.inl h)
  | some p =>
    obtain ⟨msg, s1⟩ := p
    rw [hr] at hok4
    have hpc : st5.pc = Host.addrOf (k + b5Offset) := by
      rw [hpc5, hok4]; simp [okWord]; rfl
    obtain ⟨hmsg5, hts5⟩ := hmsg msg s1 hr
    refine .done _ (.inr ⟨hpc, xs, msg, s1, hfr5, hlt, fixed5, ?_, ?_,
      sumcheckFn_run_succ_some hrun hr, hsz, ?_, roundPoly_size g.ok.2.2.2.2.1 hr, ?_, ?_⟩)
    · exact (congrArg UInt64.toBitVec (regKeep hm5 (r := .X23) rfl)).trans hx23
    · exact (congrArg UInt64.toBitVec (regKeep hm5 (r := .X24) rfl)).trans hx24
    · rw [hd5]; exact hsl4 _ hxslen hxs3
    · rw [hd5]; exact hmsg5
    · rw [hd5]; exact hts5

end

end NativeRustcVmArm.Sumcheck.Plain
