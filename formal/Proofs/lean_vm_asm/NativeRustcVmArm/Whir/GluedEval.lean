module

public import Bridge.NativeRustcVmArm.Code.Vm.EqEval.Names
public import Bridge.NativeRustcVmArm.Code.Vm.InducedWeight.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EWSquare.Names
public import NativeRustcVmArm.Whir.GluedEval.Exec
public import NativeRustcVmArm.KeccakGkr.Common

/-! `glued_eval` evaluates both terms at the same suffix, in the order equality, induced,
then the two field products. -/

namespace NativeRustcVmArm.Whir.GluedEval

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.GluedEval
open NativeRustcVm (EWAt WordAt BytesAt length_ewBytes ewsOf_congr ewsOf_of_ewsAt
  wordsOf_congr wordsOf_of_wordsAt ewOf_of_ewAt ewOf)
open NativeRustcVm.Whir NativeRustcVm.Transcript NativeVm.Model

public section


private abbrev FB (m : MachineData) := m.regs.SP.toBitVec - BitVec.ofNat 64 192
private abbrev Fr (m : MachineData) :=
  Frame m 192 gluedEvalStack slots [⟨m.regs.X0.toBitVec, 32⟩]

private theorem stack_le : 192 ≤ gluedEvalStack ∧ 192 + eqEvalStack ≤ gluedEvalStack ∧
    192 + inducedWeightStack ≤ gluedEvalStack ∧ 192 + ewMulStack ≤ gluedEvalStack ∧
    192 + ewSquareStack ≤ gluedEvalStack := by native_decide

private theorem inf [Host] {k : Nat} (hp : Placed code k) {b : List Directive} {j : Nat}
    (hb : b.IsInfixAt code j) (hn : b ≠ []) : b.IsInfixAt Host.prog (k + j) := hb.trans hp.1 hn

private theorem count_ult {n N : Nat} (h : n ≤ N) (hN : N + 1 < 2 ^ 64) :
    n.toUInt64.toBitVec.ult (BitVec.ofNat 64 (N + 1)) = true := by
  rw [toBitVec_ult_ofNat hN, natCast_toUInt64_toNat (by omega), decide_eq_true (by omega)]

private theorem call_changes {m m' : MachineData} {n N : Nat} {a : BitVec 64}
    (h : Changes m m' N a n) : ChangesIn m m' N [⟨a, n⟩] := by
  intro p hp
  exact h p fun he ↦ hp (he.elim (fun h' ↦ .inl ⟨⟨a, n⟩, List.mem_singleton_self _, h'⟩) .inr)

private theorem frameIn {m st : MachineData} (hS : StackOk m gluedEvalStack) (hf : Fr m st)
    {o n N : Nat} (hle : o + n ≤ 192) (hN : 192 + N ≤ gluedEvalStack) :
    WhirIn st (off (FB m) o) n N := by
  obtain ⟨hm, hn, he⟩ := frame_ok hS stack_le.1
  refine ⟨hf.readable (Readable.sub ⟨hm, hn⟩ hle), ?_⟩
  have hs := hS.2.1
  have hsp : m.regs.SP.toNat = m.regs.SP.toBitVec.toNat := rfl
  have hlt := m.regs.SP.toBitVec.isLt
  unfold OffStack Apart stackBelow off
  rw [hf.sp]
  right
  rw [toNat_sub_ofNat (by rw [he]; omega), toNat_add_ofNat' (by rw [he]; omega), he]
  omega

private theorem off_eq {m st : MachineData} (hS : StackOk m gluedEvalStack) (hf : Fr m st)
    {N : Nat} (hN : 192 + N ≤ gluedEvalStack)
    {a : BitVec 64} {n : Nat} (hr : WhirIn m a n gluedEvalStack) :
    WhirIn st a n N := ⟨hf.readable hr.1, hf.offStack hS hN hr.2⟩

private theorem frameEnv [Labels] {m st : MachineData} (hS : StackOk m gluedEvalStack) (hf : Fr m st) :
    (Env.ofMachine st [(FB m, 192)]).WF ∧
      Match (Env.ofMachine st [(FB m, 192)]) frameS st := by
  obtain ⟨hm, hn, -⟩ := frame_ok hS stack_le.1
  refine ⟨wf_one (fun i hi ↦ hf.kept _ (hm i hi)) hn, ?_⟩
  exact match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS stack_le.1 rfl, trivial⟩
    (by rw [hf.sp]; simp [Sym.eval]) trivial trivial trivial trivial

private theorem frameEW {m st st' : MachineData} {v : EW} {N o o' n : Nat}
    (hS : StackOk m gluedEvalStack) (hf : Fr m st) (hle : 192 + N ≤ gluedEvalStack)
    (hon : o + n ≤ 192) (hval : EWAt st.dmem (off (FB m) o') v) (hv : o' + 24 ≤ 192)
    (hA : o' + 24 ≤ o ∨ o + n ≤ o')
    (hc : ChangesIn st st' N [⟨off (FB m) o, n⟩]) : EWAt st'.dmem (off (FB m) o') v :=
  hf.bytes_call_out hS hle (by simpa only [length_ewBytes] using hv)
    (by simpa only [length_ewBytes] using hA) hon hc hval

private theorem stack_same {m st st' : MachineData} (hS : StackOk m gluedEvalStack) (hf : Fr m st)
    {N o n : Nat} (hN : 192 + N ≤ gluedEvalStack) (hon : o + n ≤ 192)
    (hc : ChangesIn st st' N [⟨off (FB m) o, n⟩]) :
    SameOutside st.dmem st'.dmem (InRange (stackBelow m gluedEvalStack) gluedEvalStack) := by
  intro p hp
  refine hc p fun he ↦ hp (he.elim ?_ (fun h ↦ inRange_stack_sub h hf.sp hN hS.2.1))
  rintro ⟨r, hr, h⟩
  obtain rfl := List.mem_singleton.mp hr
  exact inRange_frame_sub hS stack_le.1 hon h

private theorem slot_le : ∀ q ∈ slots, q.1 + 8 ≤ 192 := by native_decide

private theorem call_fr {m st st' : MachineData} {N o n : Nat}
    (hS : StackOk m gluedEvalStack) (hf : Fr m st) (hN : 192 + N ≤ gluedEvalStack)
    (hon : o + n ≤ 128) (hc : ChangesIn st st' N [⟨off (FB m) o, n⟩])
    (hs : Saved st st') : Fr m st' :=
  hf.call_out hS hN (Nat.le_trans hon (by native_decide))
    (fun q hq ↦ ⟨Nat.le_trans hon ((show ∀ q ∈ slots, 128 ≤ q.1 by native_decide) q hq), slot_le q hq⟩) hc hs

variable [Host] {k : Nat}

private theorem finish (hp : Placed code k) {m : MachineData} (hS : StackOk m gluedEvalStack)
    (hout : WhirIn m m.regs.X0.toBitVec 32 gluedEvalStack) (g : GluedClaimW)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b6Offset)) (hf : Fr m st.data)
    (h19 : st.data.regs.X19 = m.regs.X0)
    (hl : EWAt st.data.dmem (off (FB m) 80) (g.lambda * eqEval g.p (slice m m.regs.X2 m.regs.X3)))
    (hr : EWAt st.data.dmem (off (FB m) 104)
      (g.lambda.square * inducedWeight g.p.size g.queries g.lambda (slice m m.regs.X2 m.regs.X3))) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = retOf m ∧ GluedEvalPost g m s.data) st := by
  let out := m.regs.X0.toBitVec
  let env := Env.ofMachine st.data [(FB m, 192), (out, 32)]
  obtain ⟨hm, hn, -⟩ := frame_ok hS stack_le.1
  have hwf : env.WF := Env.wf_of
    ⟨⟨fun i hi ↦ hf.kept _ (hm i hi), hn⟩, hf.readable hout.1, trivial⟩
    (List.pairwise_pair.mpr (apart_frame hout.2 stack_le.1 hS.2.1).symm)
  have he : Match env retS st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS stack_le.1 rfl, rfl,
      fun h ↦ absurd h (by native_decide), trivial⟩
      (by rw [hf.sp]; simp [Sym.eval])
      ⟨by change st.data.regs.X19.toBitVec = out + 0#64; rw [BitVec.add_zero]; exact congrArg UInt64.toBitVec h19, trivial⟩
      trivial trivial trivial
  refine exec_at (inf hp b6_in_code (by simp [b6])) run_b6 hwf hpc he fun s hs hpc' ↦ ?_
  have h7 : s.pc = Host.addrOf (k + b7Offset) := by
    rw [show k + b7Offset = k + b6Offset + b6.length from by rw [Nat.add_assoc, b6_next]]
    exact hpc'
  refine exec_at (inf hp b7_in_code (by simp [b7])) (exec_after run_b6 run_b7) hwf h7 hs
    fun s' hs' hpc'' ↦ Eventually.done _ ?_
  obtain ⟨hsv, hret⟩ := hf.ret hs' hwf (by simp [slots]) (after_eq (exec_after run_b6 run_b7) ▸ b7_restores.1)
  have ho : env.regions[1]? = some (out, 32) := rfl
  refine ⟨hpc''.trans (by simp only [retOf, hret]), ⟨?_, ?_⟩, ?_, hsv⟩
  · have h := Match.wordAt_write hs' ho (o := 0) (by native_decide) (v := .lit 1) (by native_decide)
    rw [NativeRustcVm.addr_add_zero] at h
    exact h
  · obtain ⟨hl0, hl1, hl2⟩ := KeccakGkr.load_ew (env := env) (r := 0) (o := 80) hl
    obtain ⟨hr0, hr1, hr2⟩ := KeccakGkr.load_ew (env := env) (r := 0) (o := 104) hr
    have hw := KeccakGkr.Match.ewAt_write hs' (r := 1) (o := 8) ho (by native_decide)
      (v0 := .bin .eor .W64 (.load 0 104 8) (.load 0 80 8))
      (v1 := .bin .eor .W64 (.load 0 112 8) (.load 0 88 8))
      (v2 := .bin .eor .W64 (.load 0 120 8) (.load 0 96 8)) (by native_decide) (by native_decide) (by native_decide)
    sym_simp at hw
    rw [hr0, hr1, hr2, hl0, hl1, hl2] at hw
    rw [GluedClaimW.eval]
    generalize g.lambda * eqEval g.p (slice m m.regs.X2 m.regs.X3) = l at hw ⊢
    generalize g.lambda.square * inducedWeight g.p.size g.queries g.lambda (slice m m.regs.X2 m.regs.X3) = r at hw ⊢
    change EWAt s'.data.dmem (off out 8) (EW.add l r)
    simpa only [EW.add, ← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec, UInt64.xor_comm] using hw
  · intro p h
    rw [hs'.get?_mem0 hwf fun hw ↦ h (.inl ⟨⟨out, 32⟩, List.mem_singleton_self _,
      Written.inRange ho hout.1.2 (after_eq (exec_after run_b6 run_b7) ▸ b7_restores.2) hw⟩)]
    exact hf.same p h

private theorem products (hp : Placed code k)
    (hmul : Spec (label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hsquare : Spec (label NativeRustcVmArm.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost)
    {m : MachineData} (hS : StackOk m gluedEvalStack) (g : GluedClaimW)
    (hgin : WhirIn m m.regs.X1.toBitVec gluedBytes gluedEvalStack)
    (hout : WhirIn m m.regs.X0.toBitVec 32 gluedEvalStack)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b2Offset)) (hf : Fr m st.data)
    (h19 : st.data.regs.X19 = m.regs.X0) (h20 : st.data.regs.X20 = m.regs.X1)
    (hlam : EWAt st.data.dmem m.regs.X1.toBitVec g.lambda)
    (heq : EWAt st.data.dmem (FB m) (eqEval g.p (slice m m.regs.X2 m.regs.X3)))
    (hind : OptEWAt st.data.dmem (off (FB m) 24)
      (some (inducedWeight g.p.size g.queries g.lambda (slice m m.regs.X2 m.regs.X3)))) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = retOf m ∧ GluedEvalPost g m s.data) st := by
  obtain ⟨-, -, -, hmu, hsq⟩ := stack_le
  obtain ⟨hwf, hm⟩ := frameEnv hS hf
  let env := Env.ofMachine st.data [(FB m, 192)]
  have htag := load_word (env := env) (r := 0) (off := 24) hind.1
  refine exec_at (inf hp b2_in_code (by simp [b2])) run_b2 hwf hpc hm fun s2 hm2 pc2 ↦ ?_
  simp only [PcOk] at pc2
  sym_simp at pc2
  rw [htag] at pc2
  have pc3 : s2.pc = Host.addrOf (k + b3Offset) := by
    simpa only [show ((1 : UInt64).toBitVec == 0#64) = false from rfl, Bool.false_eq_true,
      ↓reduceIte, Nat.add_assoc, b2_next] using pc2
  have hd2 : s2.data.dmem = st.data.dmem := hm2.dmem_eq hwf (after_eq run_b2 ▸ b2_keeps.2)
  have hf2 := hf.of_regs hm hm2 hwf rfl (after_eq run_b2 ▸ b2_keeps.1) (after_eq run_b2 ▸ b2_keeps.2)
  have h202 : s2.data.regs.X20 = m.regs.X1 := (UInt64.toBitVec_inj.mp (hm2.regs .X20 _ rfl)).trans h20
  have h192 : s2.data.regs.X19 = m.regs.X0 := (UInt64.toBitVec_inj.mp (hm2.regs .X19 _ rfl)).trans h19
  obtain ⟨wf2, mat2⟩ := frameEnv hS hf2
  let e2 := Env.ofMachine s2.data [(FB m, 192)]
  have hbuf : EWAt s2.data.dmem (off (FB m) 32)
      (inducedWeight g.p.size g.queries g.lambda (slice m m.regs.X2 m.regs.X3)) := by
    rw [hd2]; simpa only [off, addr_add] using hind.2
  obtain ⟨hq0, hq1, hq2⟩ := KeccakGkr.load_ew (env := e2) (r := 0) (o := 32) hbuf
  refine exec_at (inf hp b3_in_code (by simp [b3])) run_b3 wf2 pc3 mat2 fun s3 mat3 pc4 ↦ ?_
  have hb3 := after_eq run_b3 ▸ b3_keeps.2
  have hf3 : Fr m s3.data := hf2.of_block mat2 mat3 wf2 rfl (after_eq run_b3 ▸ b3_keeps.1)
    (r := 0) (len := 80) rfl (by native_decide) (fun w hw ↦ ⟨(hb3 w hw).1, (hb3 w hw).2.2⟩)
    (fun _ h ↦ .inr (inRange_frame (by unfold InRange at *; omega : InRange (FB m) 192 _) stack_le.1 hS.2.1))
    (fun q hq i hi ↦ by
      simpa only [NativeRustcVm.addr_add_zero] using not_inRange_slot hS stack_le.1 (o := 0) (n := 80) (by native_decide)
        (slot_le q hq) hi (.inl ((show ∀ q ∈ slots, 80 ≤ q.1 by native_decide) q hq)))
  have hsame3 : SameOutside s2.data.dmem s3.data.dmem (InRange (FB m) 80) :=
    same_region_le mat3 wf2 (r := 0) rfl (by native_decide) (fun w hw ↦ ⟨(hb3 w hw).1, (hb3 w hw).2.2⟩)
  have hx0 : s3.data.regs.X0.toBitVec = off (FB m) 80 := mat3.regs .X0 _ rfl
  have hx1 : s3.data.regs.X1.toBitVec = m.regs.X1.toBitVec := (mat3.regs .X1 _ rfl).trans (congrArg UInt64.toBitVec h202)
  have hx2 : s3.data.regs.X2.toBitVec = FB m := (mat3.regs .X2 _ rfl).trans (BitVec.add_zero _)
  have hpre : EWMulPre s3.data := by
    refine ⟨hf3.stackOk hS rfl hmu, ?_⟩
    rw [hx0, hx1, hx2]
    have a0 := frameIn hS hf3 (o := 80) (n := 24) (by native_decide) hmu
    have a1 := off_eq hS hf3 hmu (WhirIn.sub hgin (o := 0) (n := 24) (by native_decide))
    have a2 := frameIn hS hf3 (o := 0) (n := 24) (by native_decide) hmu
    simp only [off, NativeRustcVm.addr_add_zero] at a1 a2
    exact ⟨a0.1, a0.2, a1.1, a1.2, a2.1, a2.2⟩
  have harg_l : EWAt s3.data.dmem s3.data.regs.X1.toBitVec g.lambda := by
    rw [hx1]
    have ha : EWAt s2.data.dmem m.regs.X1.toBitVec g.lambda := by rw [hd2]; exact hlam
    refine BytesAt.of_sameOutside ha hsame3 fun i hi hi80 ↦ ?_
    exact not_inRange_of_apart (apart_frame hgin.2 stack_le.1 hS.2.1) hgin.1.2 (frame_ok hS stack_le.1).2.1
      (by simp only [length_ewBytes] at hi; change i < 2576; omega)
      (by change InRange (FB m) 192 _; unfold InRange at *; omega)
  have harg_e : EWAt s3.data.dmem s3.data.regs.X2.toBitVec (eqEval g.p (slice m m.regs.X2 m.regs.X3)) := by
    rw [hx2]
    intro i hi
    refine (mat3.get?_mem0 wf2 ?_).trans ?_
    · rintro ⟨w, hw, b, sz, hb, hlo, _⟩
      obtain ⟨hr, hlow, -⟩ := hb3 w hw
      rw [hr] at hb
      simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hn := (frame_ok hS stack_le.1).2.1
      change NoWrap (FB m) 192 at hn
      simp only [length_ewBytes] at hi
      rw [toNat_add_ofNat' (by unfold NoWrap at hn; omega)] at hlo
      omega
    · change s2.data.dmem.get? _ = _
      rw [hd2]
      exact heq i hi
  have hq := KeccakGkr.Match.ewAt_write mat3 (r := 0) (o := 56) rfl (by native_decide)
    (v0 := .load 0 32 8) (v1 := .load 0 40 8) (v2 := .load 0 48 8) (by native_decide) (by native_decide) (by native_decide)
  have hcopy : EWAt s3.data.dmem (off (FB m) 56)
      (inducedWeight g.p.size g.queries g.lambda (slice m m.regs.X2 m.regs.X3)) := by
    sym_simp at hq
    rw [hq0, hq1, hq2] at hq
    exact hq
  refine call_then pc4 hmul hpre fun s4 pc4' ⟨hl, hc4, hs4⟩ ↦ ?_
  rw [hx0] at hc4
  have hc4 := call_changes hc4
  have hf4 := call_fr hS hf3 hmu (o := 80) (n := 24) (by native_decide) hc4 hs4
  have hl := hl _ _ harg_l harg_e
  rw [hx0] at hl
  obtain ⟨wf4, mat4⟩ := frameEnv hS hf4
  have h204 : s4.data.regs.X20 = m.regs.X1 :=
    (hs4.1 .X20 rfl).trans ((UInt64.toBitVec_inj.mp (mat3.regs .X20 _ rfl)).trans h202)
  have h194 : s4.data.regs.X19 = m.regs.X0 :=
    (hs4.1 .X19 rfl).trans ((UInt64.toBitVec_inj.mp (mat3.regs .X19 _ rfl)).trans h192)
  have hl4 : EWAt s4.data.dmem m.regs.X1.toBitVec g.lambda :=
    BytesAt.of_sameOutside (hx1 ▸ harg_l) (stack_same hS hf3 hmu (by native_decide) hc4)
      (fun i hi ↦ not_inRange_of_apart hgin.2 hgin.1.2 (stack_noWrap hS)
        (by simp only [length_ewBytes] at hi; change i < 2576; omega))
  refine exec_at (inf hp b4_in_code (by simp [b4])) run_b4 wf4 pc4' mat4 fun s5 mat5 pc5 ↦ ?_
  have hd5 : s5.data.dmem = s4.data.dmem := mat5.dmem_eq wf4 (after_eq run_b4 ▸ b4_keeps.2)
  have hf5 := hf4.of_regs mat4 mat5 wf4 rfl (after_eq run_b4 ▸ b4_keeps.1) (after_eq run_b4 ▸ b4_keeps.2)
  have hy0 : s5.data.regs.X0.toBitVec = off (FB m) 24 := mat5.regs .X0 _ rfl
  have hy1 : s5.data.regs.X1.toBitVec = m.regs.X1.toBitVec := (mat5.regs .X1 _ rfl).trans (congrArg UInt64.toBitVec h204)
  have hp5 : EWSquarePre s5.data := by
    refine ⟨hf5.stackOk hS rfl hsq, ?_⟩
    rw [hy0, hy1]
    have a0 := frameIn hS hf5 (o := 24) (n := 24) (by native_decide) hsq
    have a1 := off_eq hS hf5 hsq (WhirIn.sub hgin (o := 0) (n := 24) (by native_decide))
    simp only [NativeRustcVm.addr_add_zero] at a1
    exact ⟨a0.1, a0.2, a1.1, a1.2⟩
  refine call_then pc5 hsquare hp5 fun s6 pc6 ⟨hsqv, hc6, hs6⟩ ↦ ?_
  have hsqv := hsqv _ (by rw [hy1, hd5]; exact hl4)
  rw [hy0] at hsqv hc6
  have hc6 := call_changes hc6
  have hf6 := call_fr hS hf5 hsq (o := 24) (n := 24) (by native_decide) hc6 hs6
  have h196 : s6.data.regs.X19 = m.regs.X0 :=
    (hs6.1 .X19 rfl).trans ((UInt64.toBitVec_inj.mp (mat5.regs .X19 _ rfl)).trans h194)
  have hl6 := frameEW hS hf5 hsq (o := 24) (n := 24) (by native_decide) (hd5.symm ▸ hl) (by native_decide) (by native_decide) hc6
  have hcopy6 := frameEW hS hf5 hsq (o := 24) (n := 24) (by native_decide)
    (hd5.symm ▸ frameEW hS hf3 hmu (o := 80) (n := 24) (by native_decide) hcopy (by native_decide) (by native_decide) hc4)
    (by native_decide) (by native_decide) hc6
  obtain ⟨wf6, mat6⟩ := frameEnv hS hf6
  refine exec_at (inf hp b5_in_code (by simp [b5])) run_b5 wf6 pc6 mat6 fun s7 mat7 pc7 ↦ ?_
  have hd7 : s7.data.dmem = s6.data.dmem := mat7.dmem_eq wf6 (after_eq run_b5 ▸ b5_keeps.2)
  have hf7 := hf6.of_regs mat6 mat7 wf6 rfl (after_eq run_b5 ▸ b5_keeps.1) (after_eq run_b5 ▸ b5_keeps.2)
  have hz0 : s7.data.regs.X0.toBitVec = off (FB m) 104 := mat7.regs .X0 _ rfl
  have hz1 : s7.data.regs.X1.toBitVec = off (FB m) 24 := mat7.regs .X1 _ rfl
  have hz2 : s7.data.regs.X2.toBitVec = off (FB m) 56 := mat7.regs .X2 _ rfl
  have hp7 : EWMulPre s7.data := by
    refine ⟨hf7.stackOk hS rfl hmu, ?_⟩
    rw [hz0, hz1, hz2]
    have a0 := frameIn hS hf7 (o := 104) (n := 24) (by native_decide) hmu
    have a1 := frameIn hS hf7 (o := 24) (n := 24) (by native_decide) hmu
    have a2 := frameIn hS hf7 (o := 56) (n := 24) (by native_decide) hmu
    exact ⟨a0.1, a0.2, a1.1, a1.2, a2.1, a2.2⟩
  refine call_then pc7 hmul hp7 fun s8 pc8 ⟨hr, hc8, hs8⟩ ↦ ?_
  have hr := hr _ _ (by rw [hz1, hd7]; exact hsqv) (by rw [hz2, hd7]; exact hcopy6)
  rw [hz0] at hr hc8
  have hc8 := call_changes hc8
  exact finish hp hS hout g pc8 (call_fr hS hf7 hmu (o := 104) (n := 24) (by native_decide) hc8 hs8)
    ((hs8.1 .X19 rfl).trans ((UInt64.toBitVec_inj.mp (mat7.regs .X19 _ rfl)).trans h196))
    (frameEW hS hf7 hmu (o := 104) (n := 24) (by native_decide) (hd7.symm ▸ hl6) (by native_decide) (by native_decide) hc8) hr

/-- The placed cubic glued-weight evaluation, including its complete stack and output frame. -/
theorem gluedEval_spec (hp : Placed code k)
    (heq : Spec (label NativeRustcVmArm.Vm.EqEval.entryLabel) EqEvalPre EqEvalPost)
    (hind : Spec (label NativeRustcVmArm.Vm.InducedWeight.entryLabel) InducedWeightPre InducedWeightPost)
    (hmul : Spec (label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hsquare : Spec (label NativeRustcVmArm.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost)
    (g : GluedClaimW) : Spec (label NativeRustcVmArm.Vm.GluedEval.entryLabel) (GluedEvalPre g) (GluedEvalPost g) := by
  intro m ⟨hS, hg, hgin, hx, hout⟩
  obtain ⟨hF, hE, hI, -, -⟩ := stack_le
  obtain ⟨hlam, -, -, ⟨hzle, hnz, hz⟩, ⟨hqle, hnq, hq⟩⟩ := hg
  let a := m.regs.X1.toBitVec
  let env := Env.ofMachine m [(FB m, 192), (a, 2576)]
  obtain ⟨hfmap, hfnw, -⟩ := frame_ok hS hF
  have hwf : env.WF := Env.wf_of ⟨⟨hfmap, hfnw⟩, hgin.1, trivial⟩
    (List.pairwise_pair.mpr (apart_frame hgin.2 hF hS.2.1).symm)
  have hm : Match env entryS m := match_ofMachine
    ⟨rfl, fun _ ↦ frame_aligned hS hF rfl, rfl, fun h ↦ absurd h (by native_decide), trivial⟩
    (by simp [Sym.eval]) ⟨by simp [Sym.eval]; rfl, trivial⟩ trivial trivial trivial
  rw [show Labels.label NativeRustcVmArm.Vm.GluedEval.entryLabel = Host.addrOf (k + b0Offset) from hp.label entry_at]
  refine exec_then (inf hp b0_in_code (by simp [b0])) run_b0 hwf hm fun s0 mat0 pc0 ↦ ?_
  have hf0 : Fr m s0.data := Frame.of_entry hS hF hwf mat0 rfl
    (after_eq run_b0 ▸ b0_frame.1) (after_eq run_b0 ▸ b0_frame.2.2) (after_eq run_b0 ▸ b0_frame.2.1)
  have hsame0 := same_region mat0 hwf (r := 0) rfl (after_eq run_b0 ▸ b0_frame.2.1)
  have hk0 : ∀ {p : BitVec 64} {n : Nat}, WhirIn m p n gluedEvalStack → ∀ i < n,
      s0.data.dmem.get? (p + BitVec.ofNat 64 i) = m.dmem.get? (p + BitVec.ofNat 64 i) :=
    fun hin _ hi ↦ hsame0 _ (not_inRange_of_apart (apart_frame hin.2 hF hS.2.1) hin.1.2 hfnw hi)
  have hn := load_word (env := env) (r := 1) (off := 32) hnz
  have hz30 : g.p.toList.length ≤ 30 := hzle
  have hc := count_ult hz30 (by native_decide)
  have hznum : g.p.toList.length.toUInt64.toNat = g.p.size := natCast_toUInt64_toNat (by omega)
  have hx0 : s0.data.regs.X0.toBitVec = FB m := by
    refine (mat0.regs .X0 _ rfl).trans ?_; sym_simp; exact BitVec.add_zero _
  have hx1 : s0.data.regs.X1.toBitVec = off a 40 := by
    refine (mat0.regs .X1 _ rfl).trans ?_; sym_simp; rw [hn, hc]; rfl
  have hx2 : s0.data.regs.X2 = g.p.toList.length.toUInt64 := reg_eq <| by
    refine (mat0.regs .X2 _ rfl).trans ?_; sym_simp; rw [hn, hc]; rfl
  have h23 : s0.data.regs.X23 = g.p.toList.length.toUInt64 := reg_eq <| by
    refine (mat0.regs .X23 _ rfl).trans ?_; sym_simp; rw [hn, hc]; rfl
  have hx3 : s0.data.regs.X3 = m.regs.X2 := UInt64.toBitVec_inj.mp (mat0.regs .X3 _ rfl)
  have hx4 : s0.data.regs.X4 = m.regs.X3 := UInt64.toBitVec_inj.mp (mat0.regs .X4 _ rfl)
  have h20 : s0.data.regs.X20 = m.regs.X1 := UInt64.toBitVec_inj.mp <|
    (mat0.regs .X20 _ rfl).trans (BitVec.add_zero _)
  have h19 : s0.data.regs.X19 = m.regs.X0 := UInt64.toBitVec_inj.mp (mat0.regs .X19 _ rfl)
  have hpre : EqEvalPre s0.data := by
    refine ⟨hf0.stackOk hS rfl hE, ?_, ?_, ?_⟩
    · unfold SliceOk
      rw [hx1, hx2, hznum]
      exact off_eq hS hf0 hE (WhirIn.sub hgin (o := 40) (by change 40 + 24 * g.p.toList.length ≤ 2576; omega))
    · rw [hx3, hx4]; exact hf0.sliceOk hS hE hx
    · rw [hx0]
      have hh := frameIn hS hf0 (o := 0) (n := 24) (by native_decide) hE
      simpa only [off, NativeRustcVm.addr_add_zero] using And.intro hh.1 hh.2
  have hpoint : slice s0.data s0.data.regs.X1 s0.data.regs.X2 = g.p := by
    rw [slice, hx1, hx2, hznum, ewsOf_congr (d := m.dmem) fun i hi ↦ ?_]
    · have h := congrArg List.toArray (ewsOf_of_ewsAt hz)
      rw [off, addr_add, Array.toArray_toList] at h
      exact h
    · rw [off, addr_add]; exact hk0 hgin _ (by change 40 + i < 2576; change i < 24 * g.p.toList.length at hi; omega)
  have hxval : slice s0.data s0.data.regs.X3 s0.data.regs.X4 = slice m m.regs.X2 m.regs.X3 := by
    rw [hx3, hx4, slice, slice, ewsOf_congr (d := m.dmem) (hk0 hx)]
  refine call_then pc0 heq hpre fun s1 pc1 ⟨he, hce, hse⟩ ↦ ?_
  rw [hx0, hpoint, hxval] at he
  rw [hx0] at hce
  have hce := call_changes hce
  have hce : ChangesIn s0.data s1.data eqEvalStack [⟨off (FB m) 0, 24⟩] := by
    simpa only [off, NativeRustcVm.addr_add_zero] using hce
  have hf1 := call_fr hS hf0 hE (o := 0) (n := 24) (by native_decide) hce hse
  have h20' := (hse.1 .X20 rfl).trans h20
  have h19' := (hse.1 .X19 rfl).trans h19
  have h23' := (hse.1 .X23 rfl).trans h23
  have ha1 : ∀ {p : BitVec 64} {n : Nat}, WhirIn m p n gluedEvalStack → ∀ i < n,
      s1.data.dmem.get? (p + BitVec.ofNat 64 i) = m.dmem.get? (p + BitVec.ofNat 64 i) := by
    intro p n hin i hi
    have hs := stack_same hS hf0 hE (o := 0) (n := 24) (by native_decide) hce
    exact (hs _ (not_inRange_of_apart hin.2 hin.1.2 (stack_noWrap hS) hi)).trans (hk0 hin i hi)
  let e1 := Env.ofMachine s1.data [(FB m, 192), (a, 2576)]
  have wf1 : e1.WF := Env.wf_of
    ⟨⟨fun i hi ↦ hf1.kept _ (hfmap i hi), hfnw⟩, hf1.readable hgin.1, trivial⟩
    (List.pairwise_pair.mpr (apart_frame hgin.2 hF hS.2.1).symm)
  have mt1 : Match e1 claimS s1.data := match_ofMachine
    ⟨rfl, fun _ ↦ frame_aligned hS hF rfl, rfl, fun h ↦ absurd h (by native_decide), trivial⟩
    (by rw [hf1.sp]; simp [Sym.eval])
    ⟨by change s1.data.regs.X20.toBitVec = a + 0#64; rw [BitVec.add_zero]; exact congrArg UInt64.toBitVec h20', trivial⟩
    trivial trivial trivial
  have hqword : WordAt s1.data.dmem (off a 760) g.queries.toList.length.toUInt64 := by
    intro i hi
    rw [off, addr_add, ha1 hgin _ (by simp only [NativeRustcVm.length_wordBytes] at hi; change _ < 2576; omega), ← addr_add]
    exact hnq i hi
  refine exec_at (inf hp b1_in_code (by simp [b1])) run_b1 wf1 pc1 mt1 fun s2 mt2 pc2 ↦ ?_
  have hd2 : s2.data.dmem = s1.data.dmem := mt2.dmem_eq wf1 (after_eq run_b1 ▸ b1_keeps.2)
  have hf2 := hf1.of_regs mt1 mt2 wf1 rfl (after_eq run_b1 ▸ b1_keeps.1) (after_eq run_b1 ▸ b1_keeps.2)
  have hqword' := load_word (env := e1) (r := 1) (off := 760) hqword
  have hq226 : g.queries.toList.length ≤ 226 := hqle
  have hqnum : g.queries.toList.length.toUInt64.toNat = g.queries.size := natCast_toUInt64_toNat (by omega)
  have ct := count_ult hq226 (by native_decide)
  have hy0 : s2.data.regs.X0.toBitVec = off (FB m) 24 := mt2.regs .X0 _ rfl
  have hy1 : s2.data.regs.X1 = g.p.toList.length.toUInt64 := (UInt64.toBitVec_inj.mp (mt2.regs .X1 _ rfl)).trans h23'
  have hy2 : s2.data.regs.X2.toBitVec = off a 768 := by
    refine (mt2.regs .X2 _ rfl).trans ?_; sym_simp; rw [hqword', ct]; rfl
  have hy3 : s2.data.regs.X3 = g.queries.toList.length.toUInt64 := reg_eq <| by
    refine (mt2.regs .X3 _ rfl).trans ?_; sym_simp; rw [hqword', ct]; rfl
  have hy4 : s2.data.regs.X4.toBitVec = a := (mt2.regs .X4 _ rfl).trans (BitVec.add_zero _)
  have hy5 : s2.data.regs.X5 = m.regs.X2 := (UInt64.toBitVec_inj.mp (mt2.regs .X5 _ rfl)).trans
    ((hse.1 .X22 rfl).trans (UInt64.toBitVec_inj.mp (mat0.regs .X22 _ rfl)))
  have hy6 : s2.data.regs.X6 = m.regs.X3 := (UInt64.toBitVec_inj.mp (mt2.regs .X6 _ rfl)).trans
    ((hse.1 .X21 rfl).trans (UInt64.toBitVec_inj.mp (mat0.regs .X21 _ rfl)))
  have hpre2 : InducedWeightPre s2.data := by
    refine ⟨hf2.stackOk hS rfl hI, ?_⟩
    rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6, hznum, hqnum]
    have hscalar : WhirIn m a 24 gluedEvalStack := by
      simpa only [NativeRustcVm.addr_add_zero] using WhirIn.sub hgin (o := 0) (n := 24) (by native_decide)
    exact ⟨hzle, off_eq hS hf2 hI (WhirIn.sub hgin (o := 768) (by change 768 + 8 * g.queries.toList.length ≤ 2576; omega)),
      off_eq hS hf2 hI hscalar, hf2.sliceOk hS hI hx,
      frameIn hS hf2 (o := 24) (by native_decide) hI⟩
  have hqueries : wordSlice s2.data s2.data.regs.X2.toBitVec s2.data.regs.X3.toNat = g.queries := by
    rw [wordSlice, hy2, hy3, hqnum, hd2, wordsOf_congr (d := m.dmem) fun i hi ↦ ?_]
    · have h := congrArg List.toArray (wordsOf_of_wordsAt hq)
      rw [off, addr_add, Array.toArray_toList] at h
      exact h
    · rw [off, addr_add]; exact ha1 hgin _ (by change 768 + i < 2576; change i < 8 * g.queries.toList.length at hi; omega)
  have hlam1 : EWAt s1.data.dmem a g.lambda := by
    intro i hi
    rw [ha1 hgin i (by simp only [length_ewBytes] at hi; change i < 2576; omega)]
    exact hlam i hi
  have hyval : slice s2.data s2.data.regs.X5 s2.data.regs.X6 = slice m m.regs.X2 m.regs.X3 := by
    rw [hy5, hy6, slice, slice, hd2, ewsOf_congr (d := m.dmem) (ha1 hx)]
  refine call_then pc2 hind hpre2 fun s3 pc3 ⟨hw, hci, hsi⟩ ↦ ?_
  rw [hy0, hy1, hznum, hqueries, hy4, hd2, ewOf_of_ewAt hlam1, hyval] at hw
  rw [hy0] at hci
  have hf3 := call_fr hS hf2 hI (o := 24) (n := 32) (by native_decide) hci hsi
  have hl3 : EWAt s3.data.dmem a g.lambda :=
    BytesAt.of_sameOutside (hd2.symm ▸ hlam1) (stack_same hS hf2 hI (by native_decide) hci)
      (fun i hi ↦ not_inRange_of_apart hgin.2 hgin.1.2 (stack_noWrap hS)
        (by simp only [length_ewBytes] at hi; change i < 2576; omega))
  have he3 := frameEW hS hf2 hI (o := 24) (n := 32) (o' := 0) (by native_decide)
    (by simpa only [off, NativeRustcVm.addr_add_zero, hd2] using he) (by native_decide) (by native_decide) hci
  exact products hp hmul hsquare hS g hgin hout pc3 hf3
    ((hsi.1 .X19 rfl).trans ((UInt64.toBitVec_inj.mp (mt2.regs .X19 _ rfl)).trans h19'))
    ((hsi.1 .X20 rfl).trans (UInt64.toBitVec_inj.mp ((mt2.regs .X20 _ rfl).trans (BitVec.add_zero _))))
    hl3 (by simpa only [off, NativeRustcVm.addr_add_zero] using he3) hw

end
end NativeRustcVmArm.Whir.GluedEval
