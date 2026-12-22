module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Check.Prepare

/-! The final opening comparison: MLE times `eq_eval` on the input side, and
`eq_eval` times gamma on the committed side, each multiplied by the corresponding dot product. -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVm (Region)
open NativeRustcVm.KeccakGkr (KeccakOutAt)

set_option linter.concreteInstances false

private theorem keepReg [Labels] {d d' : MachineData} {env : Env} {T : SState}
    (hm : Match env T d) (hsv : Saved d d') {r : Reg64} {v : Sym}
    (hr : T.reg r = some v) (hc : calleeSaved r = true) : reg d' r = v.eval env :=
  (hsv.1 r hc).trans (hm.regs _ _ hr)

private theorem slot_words {m0 d : MachineData} {o : Nat} {x : EW} (h : SlotAt m0 d o x) :
    frameWord m0 d o x.c0.toBitVec ∧ frameWord m0 d (o + 8) x.c1.toBitVec ∧
      frameWord m0 d (o + 16) x.c2.toBitVec := by
  obtain ⟨h0, h1, h2⟩ := NativeRustcVm.ewAt_iff.mp h
  simp only [frameWord, UInt64.ofBitVec_toBitVec]
  refine ⟨h0, ?_, ?_⟩
  · have he : slotA m0 o + 8#64 = slotA m0 (o + 8) := by
      change off (slotA m0 o) 8 = slotA m0 (o + 8)
      rw [off_off]
    rwa [he] at h1
  · have he : slotA m0 o + 16#64 = slotA m0 (o + 16) := by
      change off (slotA m0 o) 16 = slotA m0 (o + 16)
      rw [off_off]
    rwa [he] at h2
private theorem check_bits (a b v : EW) :
    (((b.c2.toBitVec ^^^ a.c2.toBitVec) ^^^ v.c2.toBitVec) |||
      (((b.c1.toBitVec ^^^ a.c1.toBitVec) ^^^ v.c1.toBitVec) |||
       ((b.c0.toBitVec ^^^ a.c0.toBitVec) ^^^ v.c0.toBitVec)) == 0#64) = (a + b == v) := by
  have e0 : ((b.c0.toBitVec ^^^ a.c0.toBitVec) ^^^ v.c0.toBitVec) = (a + b).c0.toBitVec ^^^ v.c0.toBitVec := by
    change _ = (a.c0.toBitVec ^^^ b.c0.toBitVec) ^^^ v.c0.toBitVec
    ac_rfl
  have e1 : ((b.c1.toBitVec ^^^ a.c1.toBitVec) ^^^ v.c1.toBitVec) = (a + b).c1.toBitVec ^^^ v.c1.toBitVec := by
    change _ = (a.c1.toBitVec ^^^ b.c1.toBitVec) ^^^ v.c1.toBitVec
    ac_rfl
  have e2 : ((b.c2.toBitVec ^^^ a.c2.toBitVec) ^^^ v.c2.toBitVec) = (a + b).c2.toBitVec ^^^ v.c2.toBitVec := by
    change _ = (a.c2.toBitVec ^^^ b.c2.toBitVec) ^^^ v.c2.toBitVec
    ac_rfl
  rw [e0, e1, e2, Bool.eq_iff_iff]
  simp only [beq_iff_eq, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, UInt64.toBitVec_inj]
  generalize a + b = ab
  cases ab; cases v; simp [and_comm, and_assoc]

private theorem merge8_toNat (x v : BitVec 64) :
    (BinOp.merge.apply .W8 x v).toNat % 256 = v.toNat % 256 := by
  show (((x.extractLsb' 8 (64 - 8)) ++ (v.setWidth 8)).setWidth 64).toNat % 256 = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_append, BitVec.toNat_setWidth]
  have hv : v.toNat % 2 ^ 8 < 2 ^ 8 := Nat.mod_lt _ (by native_decide)
  rw [← Nat.shiftLeft_add_eq_or_of_lt hv, Nat.shiftLeft_eq,
    Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 2 ^ 64)]
  omega

private theorem compare_check [Host] {m0 : MachineData} {k : Nat} {st : MachineState}
    (hp : Placed code k) (hst : StackOk m0 N) (hpc : st.pc = Host.addrOf (k + b46Offset))
    (hb : Body m0 st.data) {u v x : EW}
    (hu : SlotAt m0 st.data 296 u) (hv : SlotAt m0 st.data 320 v)
    (hx : reg st.data .rbp = x.c0.toBitVec ∧ reg st.data .r13 = x.c1.toBitVec)
    (hx2 : frameWord m0 st.data 176 x.c2.toBitVec) :
    Eventually (step1 Host.exe) (fun d ↦ d.pc = Host.addrOf (k + b36Offset) ∧ Body m0 d.data ∧
      OkAl d.data (u + v == x) ∧ d.data.dmem = st.data.dmem) st := by
  have hwf := frame_only_wf hst hb.fr.kept (ret := 0) (vs := fun _ ↦ 0)
  refine exec_at (infix_of b46_in_code (by simp [b46]) hp) check_run46 hwf nofun hpc
    (check_match hb) fun st' hm hpc' ↦ ?_
  obtain ⟨hmid, hmem, hr⟩ := after_eq check_run46 ▸ check_ok46
  have hbody := hb.frameBlock hst hwf hm hmid (by rw [hmem]; simp)
  obtain ⟨hu0, hu1, hu2⟩ := slot_words hu
  obtain ⟨hv0, hv1, hv2⟩ := slot_words hv
  have ht : checkCond.eval (checkEnv m0 st.data [] 0) = (u + v == x) := by
    simp only [SBool.eval, Sym.eval, Env.ofMachine_regs, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      frame_load hu0, frame_load hu1, frame_load hu2, frame_load hv0, frame_load hv1, frame_load hv2,
      hx.1, hx.2, frame_load hx2]
    exact check_bits _ _ _
  refine .done _ ⟨hpc'.trans (label_of_infix hp b36_in_code rfl), hbody, ?_, hm.dmem_eq hwf hmem⟩
  unfold OkAl boolRet
  rw [show reg st'.data .rax = _ from hm.regs .rax _ hr]
  change (BinOp.merge.apply .W8 _ (if checkCond.eval (checkEnv m0 st.data [] 0) then 1#64 else 0#64)).toNat % 256 = _
  rw [merge8_toNat, ht]
  cases u + v == x <;> rfl

private theorem local_call [Host] {m0 : MachineData} {k j o : Nat} {st : MachineState}
    {R : MachineState → Prop} {ds : List Directive} {l : Label} {T : SState}
    {rs : List (Reg64 × Sym)} {P : MachineData → Prop} {S : Nat} {v x : EW}
    (hst : StackOk m0 N) (hb : Body m0 st.data) (hS : F + S ≤ N)
    (hplace : ds.IsInfixAt Host.prog (k + j)) (hpc : st.pc = Host.addrOf (k + j))
    (hexec : exec ds checkS = some (T, .call l)) (hshape : CheckMiddle T ((.rdi, loc o) :: rs))
    (hspec : Spec (Labels.label l) P (ArithmeticPost S v)) (ho : o + 32 ≤ 400)
    (hx : reg st.data .rbp = x.c0.toBitVec ∧ reg st.data .r13 = x.c1.toBitVec)
    (hpre : ∀ mc, Match (checkEnv m0 st.data [] (Host.addrOf (k + j + ds.length)).toBitVec) T mc →
      BodyAt m0 0 mc → CheckKeep m0 [] st.data mc → P mc)
    (cont : ∀ mc st', st'.pc = Host.addrOf (k + j + ds.length) → Body m0 st'.data →
      Match (checkEnv m0 st.data [] (Host.addrOf (k + j + ds.length)).toBitVec) T mc →
      CheckKeep m0 [o] st.data st'.data → Saved mc st'.data → SlotAt m0 st'.data o v →
      (reg st'.data .rbp = x.c0.toBitVec ∧ reg st'.data .r13 = x.c1.toBitVec) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨hm, hw, hr⟩ := hshape
  refine check_call hst hb hS hplace hpc hexec hm hw (frame_only_wf hst hb.fr.kept) (check_match hb)
    hspec ho (fun _ hm ↦ arg_loc hm (hr (.rdi, loc o) (by simp))) hpre
    fun mc st' pc' hb' hm' hk hsv hv ↦ cont mc st' pc' hb' hm' hk hsv hv ⟨?_, ?_⟩
  · exact (keepReg hm' hsv (hr (.rbp, .reg .rbp) (by simp)) rfl).trans hx.1
  · exact (keepReg hm' hsv (hr (.r13, .reg .r13) (by simp)) rfl).trans hx.2

public section

variable [Host] {m0 : MachineData} {a : Region} {s : TState} {inst iw : Array EW}
  {first claim : KeccakClaimW} {x : OpenData} {k : Nat}

/-- The arithmetic tail passes the exact three-limb comparison to the real epilogue. -/
theorem check_run (hp : Placed code k) (h : PreOk a s inst first claim iw m0)
    (hmle : Spec (Labels.label NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
      MleOfMultilinearEvalPre MleOfMultilinearEvalPost)
    (heq : Spec (Labels.label NativeRustcVmX64.Vm.EqEval.entryLabel) EqEvalPre EqEvalPost)
    (hdot : Spec (Labels.label NativeRustcVmX64.Vm.Dot.entryLabel) DotPre DotPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b37Offset))
    (hI : CheckInput a inst first claim iw x m0 st.data) :
    Eventually (step1 Host.exe) (fun d ↦ d.pc = Host.addrOf (k + b36Offset) ∧ Body m0 d.data ∧
      OkAl d.data (x.check inst first claim iw == x.value) ∧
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
  have heqSt : F + eqEvalStack ≤ N := by native_decide
  have hmulSt : F + ewMulStack ≤ N := by native_decide
  have hdotSt : F + dotStack ≤ N := by native_decide
  refine check_mle_step hp h hmle hpc hI args ?_
  intro st38 pc38 hb38 hk38 hm bx38 r1238 r1538 vp38 v1338
  -- `eq_eval` on the packing coordinates, paired with the just-computed low MLE.
  have r38 := check_ok38.2.2
  refine local_call hst hb38 heqSt (infix_of b38_in_code (by simp [b38]) hp) pc38
    (after_eq check_run38 ▸ check_run38) check_ok38 (check_eq_spec heq (claimPack claim inst) (stepPack x inst))
    (by native_decide) ⟨vp38, v1338⟩ ?_ ?_
  · intro mc hm hbc hk
    have hs := hk38.trans hk
    have size := hk38.word (by native_decide) (by native_decide) hR.packSize
    exact binary_pre hst hbc heqSt (by native_decide) (args.claimHigh.keep hst hs) (args.pointHigh.keep hst hs)
      (arg_loc hm (r38 (.rdi, loc 16) (by simp)))
      (arg_word hm (r38 (.rsi, word 88) (by simp)) (hk38.word (by native_decide) (by native_decide) hR.claimPoint))
      (arg_word hm (r38 (.rdx, word 96) (by simp)) size)
      ((arg_reg hm (r38 (.rcx, .reg .r15) (by simp))).trans r1538)
      (arg_word hm (r38 (.r8, word 96) (by simp)) size)
  intro mc38 st39 pc39 hb39 hm38 hk39 hsv38 he v39
  rw [Nat.add_assoc, b38_next] at pc39
  have k39 := hk38.trans hk39
  have bx39 : reg st39.data .rbx = slotA m0 144 := (keepReg hm38 hsv38 (r38 (.rbx, .reg .rbx) (by simp)) rfl).trans bx38
  have r1439 : reg st39.data .r14 = slotA m0 16 := keepReg hm38 hsv38 (r38 (.r14, loc 16) (by simp)) rfl |>.trans (eval_ptr0 24)
  have r1239 : reg st39.data .r12 = off (oA m0) 8 := (keepReg hm38 hsv38 (r38 (.r12, .reg .r12) (by simp)) rfl).trans r1238
  have r39 := check_ok39.2.2
  refine local_call hst hb39 hmulSt (infix_of b39_in_code (by simp [b39]) hp) pc39
    (after_eq check_run39 ▸ check_run39) check_ok39 (check_mul_spec hmul m e) (by native_decide) v39 ?_ ?_
  · intro mc mm hbc hk
    exact mul_pre hst hbc (by native_decide) (by native_decide) (by native_decide)
      (arg_loc mm (r39 (.rdi, loc 344) (by simp)))
      ((arg_reg mm (r39 (.rsi, .reg .rbx) (by simp))).trans bx39)
      ((arg_reg mm (r39 (.rdx, .reg .r14) (by simp))).trans r1439)
      ((hk39.trans hk).ew (by native_decide) (by native_decide) hm) (hk.ew (by native_decide) (by native_decide) he)
  intro mc39 st40 pc40 hb40 hm39 hk40 hsv39 hu v40
  rw [Nat.add_assoc, b39_next] at pc40
  have k40 := k39.trans hk40
  have r1540 : reg st40.data .r15 = slotA m0 344 := keepReg hm39 hsv39 (r39 (.r15, loc 344) (by simp)) rfl |>.trans (eval_ptr0 352)
  have r1240 : reg st40.data .r12 = off (oA m0) 8 := (keepReg hm39 hsv39 (r39 (.r12, .reg .r12) (by simp)) rfl).trans r1239
  -- `eq_eval` on the full instance point and the dot product on the input row.
  have r40 := check_ok40.2.2
  refine local_call hst hb40 heqSt (infix_of b40_in_code (by simp [b40]) hp) pc40
    (after_eq check_run40 ▸ check_run40) check_ok40 (check_eq_spec heq inst (stepPoint x inst)) (by native_decide) v40 ?_ ?_
  · intro mc mm hbc hk
    have hs := k40.trans hk
    have size := k40.word (by native_decide) (by native_decide) hR.instSize
    exact binary_pre hst hbc heqSt (by native_decide) (args.instAt.keep hst hs) (args.instPoint.keep hst hs)
      (arg_loc mm (r40 (.rdi, loc 368) (by simp)))
      (arg_word mm (r40 (.rsi, word 240) (by simp)) (k40.word (by native_decide) (by native_decide) hR.instPtr))
      (arg_word mm (r40 (.rdx, word 136) (by simp)) size)
      ((arg_reg mm (r40 (.rcx, .reg .r12) (by simp))).trans r1240)
      (arg_word mm (r40 (.r8, word 136) (by simp)) size)
  intro mc40 st41 pc41 hb41 hm40 hk41 hsv40 hi v41
  rw [Nat.add_assoc, b40_next] at pc41
  have k41 := k40.trans hk41
  have bx41 : reg st41.data .rbx = slotA m0 368 := keepReg hm40 hsv40 (r40 (.rbx, loc 368) (by simp)) rfl |>.trans (eval_ptr0 376)
  have r1541 : reg st41.data .r15 = slotA m0 344 := (keepReg hm40 hsv40 (r40 (.r15, .reg .r15) (by simp)) rfl).trans r1540
  have r41 := check_ok41.2.2
  refine local_call hst hb41 hdotSt (infix_of b41_in_code (by simp [b41]) hp) pc41
    (after_eq check_run41 ▸ check_run41) check_ok41 (check_dot_spec hdot (x.inputsRow inst claim) x.sl (by
      rw [NativeVm.Math.Keccak.slotRow_size, hR.out.2.1]; native_decide)) (by native_decide) v41 ?_ ?_
  · intro mc mm hbc hk
    have hs := k41.trans hk
    exact binary_pre hst hbc hdotSt (by native_decide) (args.rowI.keep hst hs) (args.slices.keep hst hs)
      (arg_loc mm (r41 (.rdi, loc 16) (by simp)))
      (arg_word mm (r41 (.rsi, word 168) (by simp)) (k41.word (by native_decide) (by native_decide) hR.inputsPtr))
      (mm.regs .rdx _ (r41 (.rdx, .lit 64) (by simp)))
      (arg_word mm (r41 (.rcx, word 216) (by simp)) (k41.word (by native_decide) (by native_decide) hR.slicesPtr))
      (mm.regs .r8 _ (r41 (.r8, .lit 64) (by simp)))
  intro mc41 st42 pc42 hb42 hm41 hk42 hsv41 hdI v42
  rw [Nat.add_assoc, b41_next] at pc42
  have k42 := k41.trans hk42
  have r1542 : reg st42.data .r15 = slotA m0 344 := (keepReg hm41 hsv41 (r41 (.r15, .reg .r15) (by simp)) rfl).trans r1541
  have r1442 : reg st42.data .r14 = slotA m0 16 := keepReg hm41 hsv41 (r41 (.r14, loc 16) (by simp)) rfl |>.trans (eval_ptr0 24)
  have bx42 : reg st42.data .rbx = slotA m0 368 := (keepReg hm41 hsv41 (r41 (.rbx, .reg .rbx) (by simp)) rfl).trans bx41
  have sl42 : reg st42.data .r12 = off (oA m0) 872 :=
    (hsv41.1 .r12 rfl).trans (arg_word hm41 (r41 (.r12, word 216) (by simp)) (k41.word (by native_decide) (by native_decide) hR.slicesPtr))
  -- Multiply on the input side, and fold gamma into the instance factor for the committed side.
  have r42 := check_ok42.2.2
  refine local_call hst hb42 hmulSt (infix_of b42_in_code (by simp [b42]) hp) pc42
    (after_eq check_run42 ▸ check_run42) check_ok42 (check_mul_spec hmul u inputDot) (by native_decide) v42 ?_ ?_
  · intro mc mm hbc hk
    exact mul_pre hst hbc (by native_decide) (by native_decide) (by native_decide)
      (arg_loc mm (r42 (.rdi, loc 296) (by simp)))
      ((arg_reg mm (r42 (.rsi, .reg .r15) (by simp))).trans r1542)
      ((arg_reg mm (r42 (.rdx, .reg .r14) (by simp))).trans r1442)
      (((hk41.trans hk42).trans hk).ew (by native_decide) (by native_decide) hu) (hk.ew (by native_decide) (by native_decide) hdI)
  intro mc42 st43 pc43 hb43 hm42 hk43 hsv42 htI v43
  rw [Nat.add_assoc, b42_next] at pc43
  have k43 := k42.trans hk43
  have bx43 : reg st43.data .rbx = slotA m0 368 := (keepReg hm42 hsv42 (r42 (.rbx, .reg .rbx) (by simp)) rfl).trans bx42
  have sl43 : reg st43.data .r12 = off (oA m0) 872 := (keepReg hm42 hsv42 (r42 (.r12, .reg .r12) (by simp)) rfl).trans sl42
  have r43 := check_ok43.2.2
  refine local_call hst hb43 hmulSt (infix_of b43_in_code (by simp [b43]) hp) pc43
    (after_eq check_run43 ▸ check_run43) check_ok43 (check_mul_spec hmul i x.gamma) (by native_decide) v43 ?_ ?_
  · intro mc mm hbc hk
    exact mul_pre hst hbc (by native_decide) (by native_decide) (by native_decide)
      (arg_loc mm (r43 (.rdi, loc 144) (by simp)))
      ((arg_reg mm (r43 (.rsi, .reg .rbx) (by simp))).trans bx43)
      (arg_loc mm (r43 (.rdx, loc 248) (by simp)))
      ((hk42.trans (hk43.trans hk)).ew (by native_decide) (by native_decide) hi)
      ((k43.trans hk).ew (by native_decide) (by native_decide) hR.gamma)
  intro mc43 st44 pc44 hb44 hm43 hk44 hsv43 hig v44
  rw [Nat.add_assoc, b43_next] at pc44
  have k44 := k43.trans hk44
  have r1444 : reg st44.data .r14 = slotA m0 144 := keepReg hm43 hsv43 (r43 (.r14, loc 144) (by simp)) rfl |>.trans (eval_ptr0 152)
  have sl44 : reg st44.data .r12 = off (oA m0) 872 := (keepReg hm43 hsv43 (r43 (.r12, .reg .r12) (by simp)) rfl).trans sl43
  -- The committed row already includes the input windows.
  have r44 := check_ok44.2.2
  refine local_call hst hb44 hdotSt (infix_of b44_in_code (by simp [b44]) hp) pc44
    (after_eq check_run44 ▸ check_run44) check_ok44 (check_dot_spec hdot (x.windowed inst first iw) x.sl (by
      rw [OpenData.windowed, NativeRustcVm.KeccakGkr.addInputWindows_size,
        NativeVm.Math.Keccak.slotRow_size, hR.out.2.1]; native_decide)) (by native_decide) v44 ?_ ?_
  · intro mc mm hbc hk
    have hs := k44.trans hk
    exact binary_pre hst hbc hdotSt (by native_decide) (args.rowC.keep hst hs) (args.slices.keep hst hs)
      (arg_loc mm (r44 (.rdi, loc 16) (by simp)))
      (arg_word mm (r44 (.rsi, word 48) (by simp)) (k44.word (by native_decide) (by native_decide) hR.committedPtr))
      (mm.regs .rdx _ (r44 (.rdx, .lit 64) (by simp)))
      ((arg_reg mm (r44 (.rcx, .reg .r12) (by simp))).trans sl44)
      (mm.regs .r8 _ (r44 (.r8, .lit 64) (by simp)))
  intro mc44 st45 pc45 hb45 hm44 hk45 hsv44 hdC v45
  rw [Nat.add_assoc, b44_next] at pc45
  have k45 := k44.trans hk45
  have bx45 : reg st45.data .rbx = slotA m0 16 := keepReg hm44 hsv44 (r44 (.rbx, loc 16) (by simp)) rfl |>.trans (eval_ptr0 24)
  have r1445 : reg st45.data .r14 = slotA m0 144 := (keepReg hm44 hsv44 (r44 (.r14, .reg .r14) (by simp)) rfl).trans r1444
  have r45 := check_ok45.2.2
  refine local_call hst hb45 hmulSt (infix_of b45_in_code (by simp [b45]) hp) pc45
    (after_eq check_run45 ▸ check_run45) check_ok45 (check_mul_spec hmul ig committedDot) (by native_decide) v45 ?_ ?_
  · intro mc mm hbc hk
    exact mul_pre hst hbc (by native_decide) (by native_decide) (by native_decide)
      (arg_loc mm (r45 (.rdi, loc 320) (by simp)))
      ((arg_reg mm (r45 (.rsi, .reg .r14) (by simp))).trans r1445)
      ((arg_reg mm (r45 (.rdx, .reg .rbx) (by simp))).trans bx45)
      ((hk45.trans hk).ew (by native_decide) (by native_decide) hig) (hk.ew (by native_decide) (by native_decide) hdC)
  intro mc45 st46 pc46 hb46 hm45 hk46 hsv45 htC v46
  rw [Nat.add_assoc, b45_next] at pc46
  have k46 := k45.trans hk46
  refine (compare_check hp hst pc46 hb46 (u := inputTerm) (v := committedTerm) ?_ htC v46 ?_).mono
    fun st' ⟨hpc', hb', hv, hd⟩ ↦ ⟨hpc', hb', hv, ?_, ?_⟩
  · exact ((hk44.trans hk45).trans hk46).ew (by native_decide) (by native_decide) htI
  · exact k46.word (by native_decide) (by native_decide) hR.value2
  · rw [hd]; exact check_ts_keep h k46 hR.ts
  · rw [hd]; exact check_out_keep h k46 hR.out

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
