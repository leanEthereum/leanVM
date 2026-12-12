module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Check.Prepare

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVm (Region)
open NativeRustcVm.KeccakGkr (KeccakOutAt)

public section

variable [Host] {m0 : MachineData} {a : Region} {s : TState} {inst iw : Array EW}
  {first claim : KeccakClaimW} {x : OpenData} {k : Nat}

private theorem keepReg {d d' : MachineData} {env : Env} {T : SState} {rs : List Reg64}
    (hm : Match env T d) (hregs : CheckRegs rs T) (hsv : Saved d d')
    {r : Reg64} (hr : r ∈ rs) (hc : calleeSaved r = true) : reg d' r = env.regs r :=
  (hsv.1 r hc).trans (check_saved hm hregs hr)

omit [Host] in
private theorem check_bits (a b v : EW) :
    (((b.c1.toBitVec ^^^ v.c1.toBitVec) ^^^ a.c1.toBitVec) |||
      ((b.c0.toBitVec ^^^ v.c0.toBitVec) ^^^ a.c0.toBitVec) == 0#64) = (a + b == v) := by
  have e0 : ((b.c0.toBitVec ^^^ v.c0.toBitVec) ^^^ a.c0.toBitVec) = (a + b).c0.toBitVec ^^^ v.c0.toBitVec := by
    change _ = (a.c0.toBitVec ^^^ b.c0.toBitVec) ^^^ v.c0.toBitVec
    ac_rfl
  have e1 : ((b.c1.toBitVec ^^^ v.c1.toBitVec) ^^^ a.c1.toBitVec) = (a + b).c1.toBitVec ^^^ v.c1.toBitVec := by
    change _ = (a.c1.toBitVec ^^^ b.c1.toBitVec) ^^^ v.c1.toBitVec
    ac_rfl
  rw [e0, e1, Bool.eq_iff_iff]
  simp only [beq_iff_eq, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, UInt64.toBitVec_inj]
  generalize a + b = ab
  cases ab; cases v; simp [and_comm]

/-- The arithmetic tail returns to the epilogue with the factored opening's exact verdict. -/
theorem check_run (hp : Placed code k) (h : PreOk a s inst first claim iw m0)
    (hmle : Spec (Labels.label NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
      MleOfMultilinearEvalPre MleOfMultilinearEvalPost)
    (heq : Spec (Labels.label NativeRustcVmX64.Vm.EqEval.entryLabel) EqEvalPre EqEvalPost)
    (hdot : Spec (Labels.label NativeRustcVmX64.Vm.Dot.entryLabel) DotPre DotPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b36Offset))
    (hI : CheckInput a inst first claim iw x m0 st.data) :
    Eventually (step1 Host.exe) (fun d ↦ d.pc = Host.addrOf (k + b21Offset) ∧ Body m0 d.data ∧
      (reg d.data .r12).toNat % 256 = (x.check inst first claim iw == x.value).toNat ∧
      TStateAt d.data.dmem (tA m0) a x.state ∧ KeccakOutAt d.data.dmem (oA m0) x.pt x.sl) st := by
  let m := mleInst x inst claim
  let e := eqPack x inst claim
  let u := m * e
  let i := eqEval inst (stepPoint x inst)
  let inputDot := dot (x.inputsRow inst claim) x.sl
  let inputTerm := u * inputDot
  let ig := i * x.gamma
  let committedDot := dot (x.windowed inst first iw) x.sl
  let committedTerm := ig * committedDot
  have args := check_pieces h hI
  have hR := hI.ready
  have hst := h.stack
  have heqSt : F + eqEvalStack ≤ N := by decide
  have hmulSt : F + ewMulStack ≤ N := by decide
  have hdotSt : F + dotStack ≤ N := by decide
  refine check_mle_step hp h hmle hpc hI args ?_
  intro st37 pc37 hb37 hk36 hm hb37x kr36
  have hk37start := hk36.mono (by decide : 8 ≤ 32)
  obtain ⟨mid37, wr37, rdi37, rsi37, rdx37, rcx37, r1437, kr37⟩ := check_ok37
  refine check_call hst hb37 heqSt (infix_of b37_in_code (by simp [b37]) hp) pc37 check_exit37 mid37
    (by decide) wr37 (frame_only_wf hst hb37.fr.kept) (check_match hb37)
    (check_eq_spec heq (claimPack claim inst) (stepPack x inst)) ?_ (fun _ _ q ↦ q.2) ?_
  · intro mc hm hbc hk
    have di : reg mc .rdi = off (reg m0 .r8) 288 := (hm.regs _ _ rdi37).trans
      (check_load (hk37start.word (by decide) (by decide) hR.claimPoint))
    have dx : reg mc .rdx = off (oA m0) 72 := (hm.regs _ _ rdx37).trans
      (check_load (hk37start.word (by decide) (by decide) hR.packPtr))
    have sz := hk37start.word (by decide) (by decide) hR.packSize
    have si : reg mc .rsi = BitVec.ofNat 64 (inst.size - 4) :=
      (hm.regs _ _ rsi37).trans (check_load sz)
    have cx : reg mc .rcx = BitVec.ofNat 64 (inst.size - 4) :=
      (hm.regs _ _ rcx37).trans (check_load sz)
    have hk' := hk37start.trans hk
    refine ⟨⟨hbc.callStack hst heqSt, ?_, ?_⟩, ?_, ?_⟩
    · rw [di, si]; exact check_sliceOk hst hbc heqSt args.claimHigh.ok
    · rw [dx, cx]; exact check_sliceOk hst hbc heqSt args.pointHigh.ok
    · rw [di, si]; exact (args.claimHigh.keep hst hk').slice
    · rw [dx, cx]; exact (args.pointHigh.keep hst hk').slice
  intro mc37 st38 pc38 hb38 hm37 hk37 hc37 sv37 q37
  rw [Nat.add_assoc, b37_next] at pc38
  have e38 : ewRet st38.data = e := q37.1
  have m38lo : frameWord m0 st38.data 16 m.c0.toBitVec := hc37.word (by decide) (by decide)
    (check_spill hm37 (by decide) .rax (by decide) (check_ret0 hm))
  have m38hi : reg st38.data .r14 = m.c1.toBitVec :=
    (sv37.1 _ rfl).trans ((hm37.regs _ _ r1437).trans (check_ret1 hm))
  obtain ⟨mid38, wr38, rdi38, rsi38, rdx38, rcx38, kr38⟩ := check_ok38
  refine check_call hst hb38 hmulSt (infix_of b38_in_code (by simp [b38]) hp) pc38 check_exit38 mid38
    (by decide) wr38 (frame_only_wf hst hb38.fr.kept) (check_match hb38) (check_mul_spec hmul m e)
    ?_ (fun _ _ q ↦ q.2) ?_
  · intro mc hm hbc _
    exact ⟨hbc.callStack hst hmulSt, (hm.regs _ _ rdi38).trans (check_load m38lo),
      (hm.regs _ _ rsi38).trans m38hi, (hm.regs _ _ rdx38).trans (check_ret0 e38),
      (hm.regs _ _ rcx38).trans (check_ret1 e38)⟩
  intro mc38 st39 pc39 hb39 hm38 hk38 _ sv38 q38
  rw [Nat.add_assoc, b38_next] at pc39
  have hk39start := (hk37start.trans hk37).trans (hk38.mono (by decide))
  have u39 : ewRet st39.data = u := q38.1
  have rr39 {r : Reg64} (hr : r ∈ [.rbx, .rbp, .r12, .r13, .r15]) (hc : calleeSaved r = true) :
      reg st39.data r = reg st37.data r := by
    have hr' : r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      tauto
    exact (keepReg hm38 kr38 sv38 hr' hc).trans (keepReg hm37 kr37 sv37 hr hc)
  obtain ⟨mid39, wr39, rdi39, rsi39, rdx39, rcx39, r1439, kr39⟩ := check_ok39
  refine check_call hst hb39 heqSt (infix_of b39_in_code (by simp [b39]) hp) pc39 check_exit39 mid39
    (by decide) wr39 (frame_only_wf hst hb39.fr.kept) (check_match hb39)
    (check_eq_spec heq inst (stepPoint x inst)) ?_ (fun _ _ q ↦ q.2) ?_
  · intro mc hm hbc hk
    have di : reg mc .rdi = reg m0 .rsi := (hm.regs _ _ rdi39).trans
      ((rr39 (by simp) rfl).trans ((kr36 _ (by simp)).trans hI.r12))
    have sz := (rr39 (r := .r15) (by simp) rfl).trans ((kr36 _ (by simp)).trans hI.r15)
    have si : reg mc .rsi = BitVec.ofNat 64 inst.size := (hm.regs _ _ rsi39).trans sz
    have cx : reg mc .rcx = BitVec.ofNat 64 inst.size := (hm.regs _ _ rcx39).trans sz
    have dx : reg mc .rdx = off (oA m0) 8 := (hm.regs _ _ rdx39).trans
      ((rr39 (by simp) rfl).trans hb37x)
    have hk' := hk39start.trans hk
    refine ⟨⟨hbc.callStack hst heqSt, ?_, ?_⟩, ?_, ?_⟩
    · rw [di, si]; exact check_sliceOk hst hbc heqSt args.instAt.ok
    · rw [dx, cx]; exact check_sliceOk hst hbc heqSt args.instPoint.ok
    · rw [di, si]; exact (args.instAt.keep hst hk').slice
    · rw [dx, cx]; exact (args.instPoint.keep hst hk').slice
  intro mc39 st40 pc40 hb40 hm39 hk39 hc39 sv39 q39
  rw [Nat.add_assoc, b39_next] at pc40
  have hk40start := hk39start.trans hk39
  have i40 : ewRet st40.data = i := q39.1
  have u40lo : frameWord m0 st40.data 16 u.c0.toBitVec := hc39.word (by decide) (by decide)
    (check_spill hm39 (by decide) .rax (by decide) (check_ret0 u39))
  have u40hi : reg st40.data .r14 = u.c1.toBitVec :=
    (sv39.1 _ rfl).trans ((hm39.regs _ _ r1439).trans (check_ret1 u39))
  obtain ⟨mid40, wr40, rdi40, rsi40, rdx40, rcx40, rbx40, r1540, r1240, kr40⟩ := check_ok40
  refine check_call hst hb40 hdotSt (infix_of b40_in_code (by simp [b40]) hp) pc40 check_exit40 mid40
    (by decide) wr40 (frame_only_wf hst hb40.fr.kept) (check_match hb40)
    (check_dot_spec hdot (x.inputsRow inst claim) x.sl) ?_ (fun _ _ q ↦ q.2) ?_
  · intro mc hm hbc hk
    have di : reg mc .rdi = inputsA m0 := (hm.regs _ _ rdi40).trans
      (check_load (hk40start.word (by decide) (by decide) hR.inputsPtr))
    have dx : reg mc .rdx = off (oA m0) 584 := (hm.regs _ _ rdx40).trans
      (check_load (hk40start.word (by decide) (by decide) hR.slicesPtr))
    have si : reg mc .rsi = 64#64 := hm.regs _ _ rsi40
    have cx : reg mc .rcx = 64#64 := hm.regs _ _ rcx40
    have hk' := hk40start.trans (hk.mono (by decide))
    refine ⟨⟨hbc.callStack hst hdotSt, ?_, ?_⟩, ?_, ?_⟩
    · rw [di, si]; exact check_sliceOk hst hbc hdotSt args.rowI.ok
    · rw [dx, cx]; exact check_sliceOk hst hbc hdotSt args.slices.ok
    · rw [di, si]; exact (args.rowI.keep hst hk').slice
    · rw [dx, cx]; exact (args.slices.keep hst hk').slice
  intro mc40 st41 pc41 hb41 hm40 hk40 _ sv40 q40
  rw [Nat.add_assoc, b40_next] at pc41
  have dI41 : ewRet st41.data = inputDot := q40.1
  have u41lo := hk40.word (by decide) (by decide) u40lo
  have u41hi := (keepReg hm40 kr40 sv40 (r := .r14) (by simp) rfl).trans u40hi
  have i41lo : reg st41.data .r15 = i.c0.toBitVec := (sv40.1 _ rfl).trans ((hm40.regs _ _ r1540).trans (check_ret0 i40))
  have i41hi : reg st41.data .r12 = i.c1.toBitVec := (sv40.1 _ rfl).trans ((hm40.regs _ _ r1240).trans (check_ret1 i40))
  have sl41 : reg st41.data .rbx = off (oA m0) 584 := (sv40.1 _ rfl).trans
    ((hm40.regs _ _ rbx40).trans (check_load (hk40start.word (by decide) (by decide) hR.slicesPtr)))
  obtain ⟨mid41, wr41, rdi41, rsi41, rdx41, rcx41, kr41⟩ := check_ok41
  refine check_call hst hb41 hmulSt (infix_of b41_in_code (by simp [b41]) hp) pc41 check_exit41 mid41
    (by decide) wr41 (frame_only_wf hst hb41.fr.kept) (check_match hb41) (check_mul_spec hmul u inputDot)
    ?_ (fun _ _ q ↦ q.2) ?_
  · intro mc hm hbc _
    exact ⟨hbc.callStack hst hmulSt, (hm.regs _ _ rdi41).trans (check_load u41lo),
      (hm.regs _ _ rsi41).trans u41hi, (hm.regs _ _ rdx41).trans (check_ret0 dI41),
      (hm.regs _ _ rcx41).trans (check_ret1 dI41)⟩
  intro mc41 st42 pc42 hb42 hm41 hk41 _ sv41 q41
  rw [Nat.add_assoc, b41_next] at pc42
  have hk42start := hk40start.trans ((hk40.trans hk41).mono (by decide))
  have tI42 : ewRet st42.data = inputTerm := q41.1
  obtain ⟨mid42, wr42, rdi42, rsi42, rdx42, rcx42, r1442, kr42⟩ := check_ok42
  refine check_call hst hb42 hmulSt (infix_of b42_in_code (by simp [b42]) hp) pc42 check_exit42 mid42
    (by decide) wr42 (frame_only_wf hst hb42.fr.kept) (check_match hb42) (check_mul_spec hmul i x.gamma)
    ?_ (fun _ _ q ↦ q.2) ?_
  · intro mc hm hbc _
    exact ⟨hbc.callStack hst hmulSt,
      (hm.regs _ _ rdi42).trans ((keepReg hm41 kr41 sv41 (r := .r15) (by simp) rfl).trans i41lo),
      (hm.regs _ _ rsi42).trans ((keepReg hm41 kr41 sv41 (r := .r12) (by simp) rfl).trans i41hi),
      (hm.regs _ _ rdx42).trans (check_load (hk42start.word (by decide) (by decide) hR.gamma0)),
      (hm.regs _ _ rcx42).trans (check_load (hk42start.word (by decide) (by decide) hR.gamma1))⟩
  intro mc42 st43 pc43 hb43 hm42 hk42 hc42 sv42 q42
  rw [Nat.add_assoc, b42_next] at pc43
  have hk43start := hk42start.trans hk42
  have ig43 : ewRet st43.data = ig := q42.1
  have tI43hi : frameWord m0 st43.data 16 inputTerm.c1.toBitVec := hc42.word (by decide) (by decide)
    (check_spill hm42 (by decide) .rdx (by decide) (check_ret1 tI42))
  have tI43lo : reg st43.data .r14 = inputTerm.c0.toBitVec :=
    (sv42.1 _ rfl).trans ((hm42.regs _ _ r1442).trans (check_ret0 tI42))
  have sl43 := (keepReg hm42 kr42 sv42 (r := .rbx) (by simp) rfl).trans
    ((keepReg hm41 kr41 sv41 (r := .rbx) (by simp) rfl).trans sl41)
  obtain ⟨mid43, wr43, rdi43, rsi43, rdx43, rcx43, r1543, r1243, kr43⟩ := check_ok43
  refine check_call hst hb43 hdotSt (infix_of b43_in_code (by simp [b43]) hp) pc43 check_exit43 mid43
    (by decide) wr43 (frame_only_wf hst hb43.fr.kept) (check_match hb43)
    (check_dot_spec hdot (x.windowed inst first iw) x.sl) ?_ (fun _ _ q ↦ q.2) ?_
  · intro mc hm hbc hk
    have di : reg mc .rdi = committedA m0 := (hm.regs _ _ rdi43).trans
      (check_load (hk43start.word (by decide) (by decide) hR.committedPtr))
    have dx : reg mc .rdx = off (oA m0) 584 := (hm.regs _ _ rdx43).trans sl43
    have si : reg mc .rsi = 64#64 := hm.regs _ _ rsi43
    have cx : reg mc .rcx = 64#64 := hm.regs _ _ rcx43
    have hk' := hk43start.trans (hk.mono (by decide))
    refine ⟨⟨hbc.callStack hst hdotSt, ?_, ?_⟩, ?_, ?_⟩
    · rw [di, si]; exact check_sliceOk hst hbc hdotSt args.rowC.ok
    · rw [dx, cx]; exact check_sliceOk hst hbc hdotSt args.slices.ok
    · rw [di, si]; exact (args.rowC.keep hst hk').slice
    · rw [dx, cx]; exact (args.slices.keep hst hk').slice
  intro mc43 st44 pc44 hb44 hm43 hk43 _ sv43 q43
  rw [Nat.add_assoc, b43_next] at pc44
  have dC44 : ewRet st44.data = committedDot := q43.1
  have ig44lo : reg st44.data .r15 = ig.c0.toBitVec := (sv43.1 _ rfl).trans ((hm43.regs _ _ r1543).trans (check_ret0 ig43))
  have ig44hi : reg st44.data .r12 = ig.c1.toBitVec := (sv43.1 _ rfl).trans ((hm43.regs _ _ r1243).trans (check_ret1 ig43))
  obtain ⟨mid44, wr44, rdi44, rsi44, rdx44, rcx44, kr44⟩ := check_ok44
  refine check_call hst hb44 hmulSt (infix_of b44_in_code (by simp [b44]) hp) pc44 check_exit44 mid44
    (by decide) wr44 (frame_only_wf hst hb44.fr.kept) (check_match hb44)
    (check_mul_spec hmul ig committedDot) ?_ (fun _ _ q ↦ q.2) ?_
  · intro mc hm hbc _
    exact ⟨hbc.callStack hst hmulSt, (hm.regs _ _ rdi44).trans ig44lo,
      (hm.regs _ _ rsi44).trans ig44hi, (hm.regs _ _ rdx44).trans (check_ret0 dC44),
      (hm.regs _ _ rcx44).trans (check_ret1 dC44)⟩
  intro mc44 st45 pc45 hb45 hm44 hk44 _ sv44 q44
  rw [Nat.add_assoc, b44_next] at pc45
  have tC45 : ewRet st45.data = committedTerm := q44.1
  have tI45hi := (hk43.trans hk44).word (by decide) (by decide) tI43hi
  have tI45lo := (keepReg hm44 kr44 sv44 (r := .r14) (by simp) rfl).trans
    ((keepReg hm43 kr43 sv43 (r := .r14) (by simp) rfl).trans tI43lo)
  have rr45 {r : Reg64} (hr : r = .rbp ∨ r = .r13) : reg st45.data r = reg st.data r := by
    have hc : calleeSaved r = true := by rcases hr with rfl | rfl <;> rfl
    calc
      reg st45.data r = reg st44.data r := keepReg hm44 kr44 sv44 (by rcases hr with rfl | rfl <;> simp) hc
      _ = reg st43.data r := keepReg hm43 kr43 sv43 (by rcases hr with rfl | rfl <;> simp) hc
      _ = reg st42.data r := keepReg hm42 kr42 sv42 (by rcases hr with rfl | rfl <;> simp) hc
      _ = reg st41.data r := keepReg hm41 kr41 sv41 (by rcases hr with rfl | rfl <;> simp) hc
      _ = reg st40.data r := keepReg hm40 kr40 sv40 (by rcases hr with rfl | rfl <;> simp) hc
      _ = reg st39.data r := keepReg hm39 kr39 sv39 (by rcases hr with rfl | rfl <;> simp) hc
      _ = reg st37.data r := rr39 (by rcases hr with rfl | rfl <;> simp) hc
      _ = reg st.data r := kr36 _ (by rcases hr with rfl | rfl <;> simp)
  have v0 := (rr45 (.inl rfl)).trans hI.rbp
  have v1 := (rr45 (.inr rfl)).trans hI.r13
  have hwf := frame_only_wf hst hb45.fr.kept (ret := 0) (vs := fun _ ↦ 0)
  refine exec_at (infix_of b45_in_code (by simp [b45]) hp) check_exit45 hwf nofun pc45
    (check_match hb45) fun st21 hm21 hp21 ↦ ?_
  obtain ⟨mid45, mem45, reg45⟩ := check_ok45
  have hk45 := check_write_low (lo := 0) hst hwf hm21 (Nat.zero_le _) (by simp [CheckWrites, mem45])
  have hk := hk43start.trans (((hk43.trans hk44).trans (hk45.mono (by decide))).mono (by decide))
  have hb21 := hb45.frameBlock hst hwf hm21 mid45 (by rw [mem45]; simp)
  refine .done st21 ?_
  refine ⟨hp21.trans (label_of_infix hp b21_in_code rfl), hb21, ?_,
    check_ts_keep h hk hR.ts, check_out_keep h hk hR.out⟩
  have htest : checkCond.eval (checkEnv m0 st45.data [] 0) = (inputTerm + committedTerm == x.value) := by
    simp only [checkCond, SBool.eval, Sym.eval, Env.ofMachine_regs, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      check_ret0 tC45, check_ret1 tC45, v0, v1, tI45lo, check_load tI45hi]
    exact check_bits _ _ _
  rw [show reg st21.data .r12 = _ from hm21.regs _ _ reg45]
  show (BinOp.merge.apply .W8 _ (if checkCond.eval (checkEnv m0 st45.data [] 0) then 1#64 else 0#64)).toNat % 256 = _
  rw [Bus.merge8_toNat, htest]
  change _ = (inputTerm + committedTerm == x.value).toNat
  cases inputTerm + committedTerm == x.value <;> rfl

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
