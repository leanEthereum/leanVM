module

public import NativeRustcVmX64.Whir.FinalLevel.Point
public import Bridge.NativeRustcVmX64.Code.Vm.BasisWEval.Names

/-! Evaluate the basis on the once-rotated point. -/

namespace NativeRustcVmX64.Whir.Levels.FL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Transcript NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmX64.Whir.Levels
open NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.FinalLevel
open NativeRustcVm (WordAt EWAt EWsAt)

@[expose] public section

abbrev terminalTag : SBool := .not (.cmp .eq .W32 (.load 0 48 4) (.lit 1))

/-- The basis result and saved reduced claim, before the glued-weight scan. -/
structure BasisAt (a : NativeRustcVm.Region) (m base d : MachineData) (folded tail : Array EW)
    (w : WhirStateW) (claim weight : EW) (t : TState) : Prop where
  live : TerminalLive a m base d folded (w.alphas ++ tail).size t
  c0 : WordAt d.dmem (loc m 32) claim.c0
  c1 : WordAt d.dmem (loc m 120) claim.c1
  c2 : WordAt d.dmem (loc m 112) claim.c2
  tailPtr : WordAt d.dmem (loc m 40) (UInt64.ofBitVec (off (pA m) (32 + 24 * w.alphas.size)))
  weight : EWAt d.dmem (loc m 56) weight

end

public section

theorem terminal_one {x q : BitVec 64} {n : Nat} :
    NativeRustcVm.InAny [⟨x, n⟩] q ↔ NativeRustcVm.InRange x n q := by
  simp only [NativeRustcVm.inAny_cons_iff, NativeRustcVm.inAny_nil, or_false,
    NativeRustcVm.Region.Holds]

theorem terminal_change {m d d' : MachineData} {N j n : Nat} (h : ChangesIn d d' N [⟨loc m j, n⟩]) :
    Changes d d' N (loc m j) n :=
  fun q hq ↦ h q (fun hq' ↦ hq (hq'.elim (fun hq' ↦ .inl (terminal_one.mp hq')) Or.inr))

variable [Host] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {w : WhirStateW} {rounds : Array EW} {m : MachineData} {k : Nat}

omit [Host] in
theorem ult_ofNat {a b : Nat} (hab : a < b) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = true := by
  have ha := hab.trans hb
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, decide_eq_true hab]

/-- Both Option-returning weight callees set the low tag word to one. -/
theorem terminal_tag (hp : Placed code k) (c : Ctx a s level ba b w rounds m)
    {bl : List Directive} {j : Nat} (hb : bl.IsInfixAt code j) (hlen : bl.length = 2)
    (hex : exec bl body = some (after bl body, .cond terminalTag label_25))
    (hok : (after bl body).mem = [] ∧ (after bl body).regs = body.regs)
    {st : MachineState} (hf : Fr m 8 st.data) (hpc : st.pc = Host.addrOf (k + j))
    (htag : WordAt st.data.dmem (loc m 48) 1) :
    Eventually (step1 Host.exe) (fun v ↦ (∀ r, reg v.data r = reg st.data r) ∧
      v.data.dmem = st.data.dmem ∧ v.pc = Host.addrOf (k + j + 2)) st := by
  refine (cond_spec hp c hb (by intro h; rw [h] at hlen; cases hlen) hex hok hf hpc).bind
    fun v ⟨hr, hd, pc⟩ ↦ .done _ ⟨hr, hd, ?_⟩
  have he := load4_of_tag (Or.inr rfl) (show WordAt
    ((argEnv m st.data 2256 24 [] (fun _ ↦ 0) 0).mem0)
    ((argEnv m st.data 2256 24 [] (fun _ ↦ 0) 0).base 0 + BitVec.ofNat 64 48) 1 from htag)
  simp only [SBool.eval, Sym.eval, CmpOp.apply, he, hlen] at pc
  exact pc

private theorem basis_local_apart (c : Ctx a s level ba b w rounds m)
    {x : BitVec 64} {n : Nat} (h : WhirIn m x n finalLevelStack) : Apart x n (loc m 48) 32 := by
  have ha := h.2
  change Apart x n (stackBelow m finalLevelStack) (finalLevelStack + 8) at ha
  unfold Apart at ha ⊢
  rw [c.stk_toNat, stack_eq] at ha
  rw [c.loc_toNat (by decide : 48 < 2288)]
  have := c.geo.hN
  omega

/-- Run `BasisW::eval` on the rotated point, spilling the old claim and tail pointer first. -/
theorem rotate (hp : Placed code k) (c : Ctx a s level ba b w rounds m)
    (hbw : ∀ ba b, Spec (Labels.label NativeRustcVmX64.Vm.BasisWEval.entryLabel) (BasisWEvalPre ba b) (BasisWEvalPost b))
    {st : MachineState} {base : MachineData} {folded tail : Array EW} {claim : EW} {t : TState}
    (hpc : st.pc = Host.addrOf (k + b27Offset)) (I : PointAt a m base st.data folded tail w claim t)
    (hfold : folded.size ≤ 32) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + b29Offset) →
      BasisAt a m base st'.data folded tail w claim (b.eval (rotated m (w.alphas ++ tail))) t →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  let rot := rotated m (w.alphas ++ tail)
  have hrl : rot.toList.length ≤ 30 := I.buf.1
  let E := argEnv m st.data 2256 24 [] (fun _ ↦ 0) (Host.addrOf (k + b27Offset + b27.length)).toBitVec
  have wf : E.WF := c.wf0 I.live.fr.frame.kept
  have hrlen : E.load 0 208 8 = BitVec.ofNat 64 rot.toList.length := load_ofMachine rfl I.buf.2.1
  refine exec_at (infix_of b27_in_code (by simp [b27]) hp) run_b27 wf (fun _ _ ↦ rfl) hpc
    (match_body I.live.fr) fun v hv pcv ↦ ?_
  obtain ⟨fr, work, hl, hbase, hfa, hts⟩ := I.live.block c wf hv (o := 0) (by native_decide) (by native_decide) hfold
  have e0 : reg v.data .rdi = loc m 48 := (hv.regs .rdi _ rfl).trans (eval_ptr0A 48)
  have e1 : reg v.data .rsi = bA m := (hv.regs .rsi _ rfl).trans
    (load_ofMachine rfl (c.arg_keep I.live.fr.same (i := 1) (by native_decide)))
  have small := ult_ofNat (by omega : rot.toList.length < 31) (by decide : 31 < 2 ^ 64)
  have e2 : reg v.data .rdx = loc m 216 := by
    change v.data.regs.get64 .rdx = _
    rw [hv.regs .rdx _ rfl]
    simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, hrlen, small, Bool.not_true, Bool.false_eq_true, ite_false]
    exact (eval_ptr0A (m0 := m) 216)
  have e3 : (reg v.data .rcx).toNat = rot.toList.length := by
    change (v.data.regs.get64 .rcx).toNat = _
    rw [hv.regs .rcx _ rfl]
    simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, hrlen, small, ite_true, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rot.toList.length < 2 ^ 64)]
  have w32 := bytes_blk wf hv (by native_decide) (rs := [(0, 8), (40, 48), (112, 128)])
    (by native_decide) (j := 32) (by rw [NativeRustcVm.length_wordBytes]; native_decide)
    (by simp [NativeRustcVm.length_wordBytes]) I.c0
  have w120 : WordAt v.data.dmem (loc m 120) claim.c1 := by
    have hw := wordAt_write hv (r := 0) (o := 120) (sz := 2288) (v := .reg .r13) rfl
      (by native_decide) (by native_decide)
    simpa only [Sym.eval, E, argEnv, Env.ofMachine_regs, I.c1, UInt64.ofBitVec_toBitVec] using hw
  have w112 : WordAt v.data.dmem (loc m 112) claim.c2 := by
    have hw := wordAt_write hv (r := 0) (o := 112) (sz := 2288) (v := .reg .r12) rfl
      (by native_decide) (by native_decide)
    simpa only [Sym.eval, E, argEnv, Env.ofMachine_regs, I.c2, UInt64.ofBitVec_toBitVec] using hw
  have w40 : WordAt v.data.dmem (loc m 40) (UInt64.ofBitVec (off (pA m) (32 + 24 * w.alphas.size))) := by
    have hw := wordAt_write hv (r := 0) (o := 40) (sz := 2288) (v := .reg .r15) rfl
      (by native_decide) (by native_decide)
    simpa only [Sym.eval, E, argEnv, Env.ofMachine_regs, I.tailPtr] using hw
  have rotAt : EWsAt v.data.dmem (loc m 216) rot.toList := by
    have hs := I.buf.2.2
    change EWsAt st.data.dmem (off (loc m 208) 8) rot.toList at hs
    rw [off_off] at hs
    exact bytes_blk wf hv (by native_decide) (rs := [(0, 8), (40, 48), (112, 128)])
      (by native_decide) (by rw [NativeRustcVm.length_ewsBytes]; omega)
      (by simp) hs
  have hat := c.at_call (by native_decide) fr
  have hle : 2256 + basisWEvalStack ≤ finalLevelStack := by native_decide
  have hpre : BasisWEvalPre ba b v.data := by
    refine ⟨(c.sctx (by native_decide)).stackOk hat hle, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e1]; exact c.basis_at fr.same
    · rw [e1, e0]
      exact ⟨c.whirIn hat hle c.bp.1, basis_local_apart c c.bp.1, fun r hr ↦
        ⟨c.whirIn hat hle (c.bp.2.2 r hr).1, basis_local_apart c (c.bp.2.2 r hr).1⟩⟩
    · rw [e3]; omega
    · rw [e2]; exact c.sliceLoc (by native_decide) fr hle (by native_decide) (by rw [e3]; omega)
    · rw [e0]; exact c.inLoc (by native_decide) fr hle (by native_decide) (by native_decide)
    · rw [e1]; exact c.bap
    · rw [e2, e3]
      have hg := c.got_call fr (by native_decide) hle (areas := [(loc m 216, 24 * rot.toList.length)])
        (symbols := ["memset"]) (by native_decide) (fun ar har ↦ by
          rw [List.mem_singleton] at har; subst ar
          exact c.got_loc (by native_decide) (by omega))
      refine ⟨fun l hl ↦ ?_, hg.2⟩
      obtain ⟨hb, nw, hs, ha⟩ := hg.1 l hl
      refine ⟨hb, nw, hs, fun ar har ↦ ?_⟩
      rcases List.mem_cons.mp har with rfl | har
      · exact ha _ (by simp)
      · exact (c.gotBasis.1 l hl).2.2.2 ar har
  refine call_then pcv (hbw ba b) hpre fun v' pc' sp' ⟨out, hc, hsv⟩ ↦ ?_
  rw [e0, e2, slice_eq e3 rotAt, Array.toArray_toList] at out
  rw [e0] at hc
  have ch := terminal_change hc
  obtain ⟨fr', keep⟩ := c.call (by native_decide) fr hle hsv sp' (lo := 48) (n := 32)
    (by native_decide) (by native_decide) (fun _ h ↦ .inr h) ch
  have lv := terminal_after_call fr' work hl hbase hfa hfold keep (c.workCall fr hle (by native_decide) ch)
    ((hsv.1 .rbx rfl).trans ((hv.regs .rbx _ rfl).trans I.live.residual))
    ((congrArg BitVec.toNat ((hsv.1 .rbp rfl).trans (hv.regs .rbp _ rfl))).trans I.live.pointLen)
    (c.ts_call (by native_decide) fr hle hsv (fun _ h ↦ c.loc_not_t (by native_decide) h) ch hts)
    (by decide : 48 + 32 ≤ 80 ∨ 136 ≤ 48 ∧ 48 + 32 ≤ 936)
  refine (terminal_tag hp c b28_in_code rfl (run_b28.trans (by rw [after_eq run_b28]))
    (by native_decide) fr' (pc'.trans (by rw [Nat.add_assoc]; rfl)) out.1).bind fun z ⟨kr, hd, pc⟩ ↦ ?_
  refine cont z (pc.trans (by rw [Nat.add_assoc]; rfl)) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fr'.congr kr hd, hd ▸ lv.work, hd ▸ lv.len, hd ▸ lv.basePtr, hd ▸ lv.foldAt, hd ▸ lv.ts,
      (kr .rbx).trans lv.residual, (congrArg BitVec.toNat (kr .rbp)).trans lv.pointLen⟩
  · exact hd ▸ KeepF.word keep (by native_decide) (by native_decide) (by native_decide) w32
  · exact hd ▸ KeepF.word keep (by native_decide) (by native_decide) (by native_decide) w120
  · exact hd ▸ KeepF.word keep (by native_decide) (by native_decide) (by native_decide) w112
  · exact hd ▸ KeepF.word keep (by native_decide) (by native_decide) (by native_decide) w40
  · have hb := out.2
    rw [off_off] at hb
    exact hd ▸ hb

end

end NativeRustcVmX64.Whir.Levels.FL
