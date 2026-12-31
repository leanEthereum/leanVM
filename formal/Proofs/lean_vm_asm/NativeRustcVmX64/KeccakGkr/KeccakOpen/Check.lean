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
  have hv : v.toNat % 2 ^ 8 < 2 ^ 8 := Nat.mod_lt _ (by decide)
  rw [← Nat.shiftLeft_add_eq_or_of_lt hv, Nat.shiftLeft_eq,
    Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 2 ^ 64)]
  omega

private theorem compare_check [Host] {m0 : MachineData} {k : Nat} {st : MachineState}
    (hp : Placed code k) (hst : StackOk m0 N) (hpc : st.pc = Host.addrOf (k + b48Offset))
    (hb : Body m0 st.data) {u v x : EW}
    (hu : SlotAt m0 st.data 296 u) (hv : SlotAt m0 st.data 320 v)
    (hx0 : frameWord m0 st.data 184 x.c0.toBitVec) (hx1 : frameWord m0 st.data 232 x.c1.toBitVec)
    (hx2 : frameWord m0 st.data 168 x.c2.toBitVec) :
    Eventually (step1 Host.exe) (fun d ↦ d.pc = Host.addrOf (k + b38Offset) ∧ Body m0 d.data ∧
      OkAl d.data (u + v == x) ∧ d.data.dmem = st.data.dmem) st := by
  have hwf := frame_only_wf hst hb.fr.kept (ret := 0) (vs := fun _ ↦ 0)
  refine exec_at (infix_of b48_in_code (by simp [b48]) hp) check_run48 hwf nofun hpc
    (check_match hb) fun st' hm hpc' ↦ ?_
  obtain ⟨hmid, hmem, hr⟩ := after_eq check_run48 ▸ check_ok48
  have hbody := hb.frameBlock hst hwf hm hmid (by rw [hmem]; simp)
  obtain ⟨hu0, hu1, hu2⟩ := slot_words hu
  obtain ⟨hv0, hv1, hv2⟩ := slot_words hv
  have ht : checkCond.eval (checkEnv m0 st.data [] 0) = (u + v == x) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      frame_load hu0, frame_load hu1, frame_load hu2, frame_load hv0, frame_load hv1, frame_load hv2,
      frame_load hx0, frame_load hx1, frame_load hx2]
    exact check_bits _ _ _
  refine .done _ ⟨hpc'.trans (label_of_infix hp b38_in_code rfl), hbody, ?_, hm.dmem_eq hwf hmem⟩
  unfold OkAl boolRet
  rw [show reg st'.data .rax = _ from hm.regs .rax _ hr]
  change (BinOp.merge.apply .W8 _ (if checkCond.eval (checkEnv m0 st.data [] 0) then 1#64 else 0#64)).toNat % 256 = _
  rw [merge8_toNat, ht]
  cases u + v == x <;> rfl

private theorem local_call [Host] {m0 : MachineData} {k j o : Nat} {st : MachineState}
    {R : MachineState → Prop} {ds : List Directive} {l : Label} {T : SState}
    {rs : List (Reg64 × Sym)} {P : MachineData → Prop} {S : Nat} {v : EW}
    (hst : StackOk m0 N) (hb : Body m0 st.data) (hS : F + S ≤ N)
    (hplace : ds.IsInfixAt Host.prog (k + j)) (hpc : st.pc = Host.addrOf (k + j))
    (hexec : exec ds checkS = some (T, .call l)) (hshape : CheckMiddle T ((.rdi, loc o) :: rs))
    (hspec : Spec (Labels.label l) P (ArithmeticPost S v)) (ho : o + 32 ≤ 400)
    (hpre : ∀ mc, Match (checkEnv m0 st.data [] (Host.addrOf (k + j + ds.length)).toBitVec) T mc →
      BodyAt m0 0 mc → CheckKeep m0 [] st.data mc → P mc)
    (cont : ∀ mc st', st'.pc = Host.addrOf (k + j + ds.length) → Body m0 st'.data →
      Match (checkEnv m0 st.data [] (Host.addrOf (k + j + ds.length)).toBitVec) T mc →
      CheckKeep m0 [o] st.data st'.data → Saved mc st'.data → SlotAt m0 st'.data o v →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨hm, hw, hr⟩ := hshape
  exact check_call hst hb hS hplace hpc hexec hm hw (frame_only_wf hst hb.fr.kept) (check_match hb)
    hspec ho (fun _ hm ↦ arg_loc hm (hr (.rdi, loc o) (by simp))) hpre cont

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
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b39Offset))
    (hI : CheckInput a inst first claim iw x m0 st.data) :
    Eventually (step1 Host.exe) (fun d ↦ d.pc = Host.addrOf (k + b38Offset) ∧ Body m0 d.data ∧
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
  have heqSt : F + eqEvalStack ≤ N := by decide
  have hmulSt : F + ewMulStack ≤ N := by decide
  have hdotSt : F + dotStack ≤ N := by decide
  refine check_mle_step hp h hmle hpc hI args ?_
  intro st40 pc40 hb40 hk40 hm bx40 r1240
  -- `eq_eval` on the packing coordinates, paired with the just-computed low MLE.
  have r40 := check_ok40.2.2
  refine local_call hst hb40 heqSt (infix_of b40_in_code (by simp [b40]) hp) pc40
    (after_eq check_run40 ▸ check_run40) check_ok40 (check_eq_spec heq (claimPack claim inst) (stepPack x inst))
    (by decide) ?_ ?_
  · intro mc hm hbc hk
    have hs := hk40.trans hk
    have size := hs.word (by decide) (by decide) hR.packSize
    exact binary_pre hst hbc heqSt (by decide) (args.claimHigh.keep hst hs) (args.pointHigh.keep hst hs)
      (arg_loc hm (r40 (.rdi, loc 24) (by simp)))
      (arg_word hm (r40 (.rsi, word 112) (by simp)) (hk40.word (by decide) (by decide) hR.claimPoint))
      (arg_word hm (r40 (.rdx, word 192) (by simp)) (hk40.word (by decide) (by decide) hR.packSize))
      (arg_word hm (r40 (.rcx, word 104) (by simp)) (hk40.word (by decide) (by decide) hR.packPtr))
      (arg_word hm (r40 (.r8, word 192) (by simp)) (hk40.word (by decide) (by decide) hR.packSize))
  intro mc40 st41 pc41 hb41 hm40 hk41 hsv40 he
  rw [Nat.add_assoc, b40_next] at pc41
  have k41 := hk40.trans hk41
  have bx41 : reg st41.data .rbx = slotA m0 144 := (keepReg hm40 hsv40 (r40 (.rbx, .reg .rbx) (by simp)) rfl).trans bx40
  have r1441 : reg st41.data .r14 = slotA m0 24 := keepReg hm40 hsv40 (r40 (.r14, loc 24) (by simp)) rfl |>.trans (eval_ptr0 32)
  have r1241 : reg st41.data .r12 = off (oA m0) 8 := (keepReg hm40 hsv40 (r40 (.r12, .reg .r12) (by simp)) rfl).trans r1240
  have r41 := check_ok41.2.2
  refine local_call hst hb41 hmulSt (infix_of b41_in_code (by simp [b41]) hp) pc41
    (after_eq check_run41 ▸ check_run41) check_ok41 (check_mul_spec hmul m e) (by decide) ?_ ?_
  · intro mc mm hbc hk
    exact mul_pre hst hbc (by decide) (by decide) (by decide)
      (arg_loc mm (r41 (.rdi, loc 344) (by simp)))
      ((arg_reg mm (r41 (.rsi, .reg .rbx) (by simp))).trans bx41)
      ((arg_reg mm (r41 (.rdx, .reg .r14) (by simp))).trans r1441)
      ((hk41.trans hk).ew (by decide) (by decide) hm) (hk.ew (by decide) (by decide) he)
  intro mc41 st42 pc42 hb42 hm41 hk42 hsv41 hu
  rw [Nat.add_assoc, b41_next] at pc42
  have k42 := k41.trans hk42
  have r1542 : reg st42.data .r15 = slotA m0 344 := keepReg hm41 hsv41 (r41 (.r15, loc 344) (by simp)) rfl |>.trans (eval_ptr0 352)
  have r1242 : reg st42.data .r12 = off (oA m0) 8 := (keepReg hm41 hsv41 (r41 (.r12, .reg .r12) (by simp)) rfl).trans r1241
  -- `eq_eval` on the full instance point and the dot product on the input row.
  have r42 := check_ok42.2.2
  refine local_call hst hb42 heqSt (infix_of b42_in_code (by simp [b42]) hp) pc42
    (after_eq check_run42 ▸ check_run42) check_ok42 (check_eq_spec heq inst (stepPoint x inst)) (by decide) ?_ ?_
  · intro mc mm hbc hk
    have hs := k42.trans hk
    have size := k42.word (by decide) (by decide) hR.instSize
    exact binary_pre hst hbc heqSt (by decide) (args.instAt.keep hst hs) (args.instPoint.keep hst hs)
      (arg_loc mm (r42 (.rdi, loc 368) (by simp)))
      (arg_word mm (r42 (.rsi, word 240) (by simp)) (k42.word (by decide) (by decide) hR.instPtr))
      (arg_word mm (r42 (.rdx, word 136) (by simp)) size)
      ((arg_reg mm (r42 (.rcx, .reg .r12) (by simp))).trans r1242)
      (arg_word mm (r42 (.r8, word 136) (by simp)) size)
  intro mc42 st43 pc43 hb43 hm42 hk43 hsv42 hi
  rw [Nat.add_assoc, b42_next] at pc43
  have k43 := k42.trans hk43
  have bx43 : reg st43.data .rbx = slotA m0 368 := keepReg hm42 hsv42 (r42 (.rbx, loc 368) (by simp)) rfl |>.trans (eval_ptr0 376)
  have r1543 : reg st43.data .r15 = slotA m0 344 := (keepReg hm42 hsv42 (r42 (.r15, .reg .r15) (by simp)) rfl).trans r1542
  have r43 := check_ok43.2.2
  refine local_call hst hb43 hdotSt (infix_of b43_in_code (by simp [b43]) hp) pc43
    (after_eq check_run43 ▸ check_run43) check_ok43 (check_dot_spec hdot (x.inputsRow inst claim) x.sl (by
      rw [NativeVm.Math.Keccak.slotRow_size, hR.out.2.1]; decide)) (by decide) ?_ ?_
  · intro mc mm hbc hk
    have hs := k43.trans hk
    exact binary_pre hst hbc hdotSt (by decide) (args.rowI.keep hst hs) (args.slices.keep hst hs)
      (arg_loc mm (r43 (.rdi, loc 24) (by simp)))
      (arg_word mm (r43 (.rsi, word 176) (by simp)) (k43.word (by decide) (by decide) hR.inputsPtr))
      (mm.regs .rdx _ (r43 (.rdx, .lit 64) (by simp)))
      (arg_word mm (r43 (.rcx, word 224) (by simp)) (k43.word (by decide) (by decide) hR.slicesPtr))
      (mm.regs .r8 _ (r43 (.r8, .lit 64) (by simp)))
  intro mc43 st44 pc44 hb44 hm43 hk44 hsv43 hdI
  rw [Nat.add_assoc, b43_next] at pc44
  have k44 := k43.trans hk44
  have r1544 : reg st44.data .r15 = slotA m0 344 := (keepReg hm43 hsv43 (r43 (.r15, .reg .r15) (by simp)) rfl).trans r1543
  have r1444 : reg st44.data .r14 = slotA m0 24 := keepReg hm43 hsv43 (r43 (.r14, loc 24) (by simp)) rfl |>.trans (eval_ptr0 32)
  have bx44 : reg st44.data .rbx = slotA m0 368 := (keepReg hm43 hsv43 (r43 (.rbx, .reg .rbx) (by simp)) rfl).trans bx43
  have sl44 : reg st44.data .r12 = off (oA m0) 872 :=
    (hsv43.1 .r12 rfl).trans (arg_word hm43 (r43 (.r12, word 224) (by simp)) (k43.word (by decide) (by decide) hR.slicesPtr))
  -- Multiply on the input side, and fold gamma into the instance factor for the committed side.
  have r44 := check_ok44.2.2
  refine local_call hst hb44 hmulSt (infix_of b44_in_code (by simp [b44]) hp) pc44
    (after_eq check_run44 ▸ check_run44) check_ok44 (check_mul_spec hmul u inputDot) (by decide) ?_ ?_
  · intro mc mm hbc hk
    exact mul_pre hst hbc (by decide) (by decide) (by decide)
      (arg_loc mm (r44 (.rdi, loc 296) (by simp)))
      ((arg_reg mm (r44 (.rsi, .reg .r15) (by simp))).trans r1544)
      ((arg_reg mm (r44 (.rdx, .reg .r14) (by simp))).trans r1444)
      (((hk43.trans hk44).trans hk).ew (by decide) (by decide) hu) (hk.ew (by decide) (by decide) hdI)
  intro mc44 st45 pc45 hb45 hm44 hk45 hsv44 htI
  rw [Nat.add_assoc, b44_next] at pc45
  have k45 := k44.trans hk45
  have bx45 : reg st45.data .rbx = slotA m0 368 := (keepReg hm44 hsv44 (r44 (.rbx, .reg .rbx) (by simp)) rfl).trans bx44
  have sl45 : reg st45.data .r12 = off (oA m0) 872 := (keepReg hm44 hsv44 (r44 (.r12, .reg .r12) (by simp)) rfl).trans sl44
  have r45 := check_ok45.2.2
  refine local_call hst hb45 hmulSt (infix_of b45_in_code (by simp [b45]) hp) pc45
    (after_eq check_run45 ▸ check_run45) check_ok45 (check_mul_spec hmul i x.gamma) (by decide) ?_ ?_
  · intro mc mm hbc hk
    exact mul_pre hst hbc (by decide) (by decide) (by decide)
      (arg_loc mm (r45 (.rdi, loc 144) (by simp)))
      ((arg_reg mm (r45 (.rsi, .reg .rbx) (by simp))).trans bx45)
      (arg_loc mm (r45 (.rdx, loc 248) (by simp)))
      ((hk44.trans (hk45.trans hk)).ew (by decide) (by decide) hi)
      ((k45.trans hk).ew (by decide) (by decide) hR.gamma)
  intro mc45 st46 pc46 hb46 hm45 hk46 hsv45 hig
  rw [Nat.add_assoc, b45_next] at pc46
  have k46 := k45.trans hk46
  have r1446 : reg st46.data .r14 = slotA m0 144 := keepReg hm45 hsv45 (r45 (.r14, loc 144) (by simp)) rfl |>.trans (eval_ptr0 152)
  have sl46 : reg st46.data .r12 = off (oA m0) 872 := (keepReg hm45 hsv45 (r45 (.r12, .reg .r12) (by simp)) rfl).trans sl45
  -- The committed row already includes the input windows.
  have r46 := check_ok46.2.2
  refine local_call hst hb46 hdotSt (infix_of b46_in_code (by simp [b46]) hp) pc46
    (after_eq check_run46 ▸ check_run46) check_ok46 (check_dot_spec hdot (x.windowed inst first iw) x.sl (by
      rw [OpenData.windowed, NativeRustcVm.KeccakGkr.addInputWindows_size,
        NativeVm.Math.Keccak.slotRow_size, hR.out.2.1]; decide)) (by decide) ?_ ?_
  · intro mc mm hbc hk
    have hs := k46.trans hk
    exact binary_pre hst hbc hdotSt (by decide) (args.rowC.keep hst hs) (args.slices.keep hst hs)
      (arg_loc mm (r46 (.rdi, loc 24) (by simp)))
      (arg_word mm (r46 (.rsi, word 56) (by simp)) (k46.word (by decide) (by decide) hR.committedPtr))
      (mm.regs .rdx _ (r46 (.rdx, .lit 64) (by simp)))
      ((arg_reg mm (r46 (.rcx, .reg .r12) (by simp))).trans sl46)
      (mm.regs .r8 _ (r46 (.r8, .lit 64) (by simp)))
  intro mc46 st47 pc47 hb47 hm46 hk47 hsv46 hdC
  rw [Nat.add_assoc, b46_next] at pc47
  have k47 := k46.trans hk47
  have bx47 : reg st47.data .rbx = slotA m0 24 := keepReg hm46 hsv46 (r46 (.rbx, loc 24) (by simp)) rfl |>.trans (eval_ptr0 32)
  have r1447 : reg st47.data .r14 = slotA m0 144 := (keepReg hm46 hsv46 (r46 (.r14, .reg .r14) (by simp)) rfl).trans r1446
  have r47 := check_ok47.2.2
  refine local_call hst hb47 hmulSt (infix_of b47_in_code (by simp [b47]) hp) pc47
    (after_eq check_run47 ▸ check_run47) check_ok47 (check_mul_spec hmul ig committedDot) (by decide) ?_ ?_
  · intro mc mm hbc hk
    exact mul_pre hst hbc (by decide) (by decide) (by decide)
      (arg_loc mm (r47 (.rdi, loc 320) (by simp)))
      ((arg_reg mm (r47 (.rsi, .reg .r14) (by simp))).trans r1447)
      ((arg_reg mm (r47 (.rdx, .reg .rbx) (by simp))).trans bx47)
      ((hk47.trans hk).ew (by decide) (by decide) hig) (hk.ew (by decide) (by decide) hdC)
  intro mc47 st48 pc48 hb48 hm47 hk48 hsv47 htC
  rw [Nat.add_assoc, b47_next] at pc48
  have k48 := k47.trans hk48
  refine (compare_check hp hst pc48 hb48 (u := inputTerm) (v := committedTerm) (x := x.value) ?_ htC
    (k48.word (by decide) (by decide) hR.value0) (k48.word (by decide) (by decide) hR.value1)
    (k48.word (by decide) (by decide) hR.value2)).mono
    fun st' ⟨hpc', hb', hv, hd⟩ ↦ ⟨hpc', hb', hv, ?_, ?_⟩
  · exact ((hk46.trans hk47).trans hk48).ew (by decide) (by decide) htI
  · rw [hd]; exact check_ts_keep h k48 hR.ts
  · rw [hd]; exact check_out_keep h k48 hR.out

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
