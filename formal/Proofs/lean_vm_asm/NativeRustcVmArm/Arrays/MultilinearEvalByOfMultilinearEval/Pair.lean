module

public import NativeRustcVmArm.Arrays.MultilinearEvalByOfMultilinearEval.Loop
public meta import NativeRustcVmArm.Arrays.MultilinearEvalByOfMultilinearEval.Exec
public meta import NativeRustcVmArm.Arrays.MultilinearEvalByOfMultilinearEval.Loop

/-! A carry pairs the pending and current entries with `1 + r` and `r`, respectively. The
five sites differ only in address formation and the last site's unconditional return. -/

namespace NativeRustcVmArm.Arrays.MleOfMultilinearEval

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.MultilinearEvalByOfMultilinearEval
open NativeRustcVmArm.Arrays.MleFrame NativeVm.Model
open NativeRustcVm (EWAt ewOf addr_add_add)
open NativeRustcVm.Mle (cont setP)

set_option linter.concreteInstances false

local macro "levels " j:ident : tactic =>
  `(tactic| rcases finCases5 $j with h | h | h | h | h <;> subst $j)

private abbrev prepAfter (j : Fin 5) := after (prepCode j) (prepS j)
private abbrev secondAfter (j : Fin 5) := after (secondCode j) secondS
private abbrev sumAfter (j : Fin 5) := after (sumCode j) outS
private abbrev plusOne : Sym := .bin .eor .W64 (.load 1 0 8) (.lit 1)
private abbrev sumLimb (o : Nat) : Sym := .bin .eor .W64 (.load 0 (tmpB + o) 8) (.load 0 (tmpA + o) 8)

private theorem prepWrites (j : Fin 5) :
    ∀ w ∈ (prepAfter j).mem, w.r = 0 ∧
      ((w.off = flagAt j ∧ w.n = 1) ∨ (tmpB ≤ w.off ∧ w.off + w.n ≤ 1632)) := by
  levels j <;> native_decide

private theorem prepArgs (j : Fin 5) :
    (prepAfter j).sp = (prepS j).sp ∧
    (prepAfter j).reg .X0 = some (.ptr 0 tmpA) ∧
    (prepAfter j).reg .X1 = some (.ptr 0 (pendingAt j.val)) ∧
    (prepAfter j).reg .X2 = some (.ptr 0 tmpB) ∧
    (prepAfter j).reg .X20 = some (.ptr 1 (if j.val = 4 then 0 else -(24 * (j.val : Int)))) ∧
    findWrite 0 (flagAt j) (prepAfter j).mem = some (.lit 0, 0) := by
  levels j <;> native_decide

private theorem prepKeeps (j : Fin 5) :
    ((loopRegs.filter (· != .X20)).all fun r ↦ ((prepS j).reg r).isSome &&
      (prepAfter j).reg r == (prepS j).reg r) = true := by
  levels j <;> native_decide

private theorem prepEW (j : Fin 5) :
    (∀ i < 8, findWrite 0 (tmpB + i) (prepAfter j).mem = some (plusOne, i)) ∧
    (∀ i < 8, findWrite 0 (tmpB + 8 + i) (prepAfter j).mem = some (.load 1 8 8, i)) ∧
    (∀ i < 8, findWrite 0 (tmpB + 16 + i) (prepAfter j).mem = some (.load 1 16 8, i)) := by
  levels j <;> native_decide

private theorem secondArgs (j : Fin 5) :
    (secondAfter j).sp = secondS.sp ∧ (secondAfter j).mem = [] ∧
    (secondAfter j).reg .X0 = some (.ptr 0 tmpB) ∧
    (secondAfter j).reg .X1 = some (.reg .X19) ∧
    (secondAfter j).reg .X2 = some (if j.val = 0 ∨ j.val = 4 then .reg .X20
      else .bin .add .W64 (.reg .X20) (.lit (24 * j.val))) ∧
    (loopRegs.all fun r ↦ (secondS.reg r).isSome && (secondAfter j).reg r == secondS.reg r) = true := by
  levels j <;> native_decide

private theorem sumArgs (j : Fin 5) :
    (sumAfter j).sp = outS.sp ∧ (∀ w ∈ (sumAfter j).mem, w.r = 1 ∧ w.off + w.n ≤ 24) ∧
    (loopRegs.all fun r ↦ (outS.reg r).isSome && (sumAfter j).reg r == outS.reg r) = true := by
  levels j <;> native_decide

private theorem sumEW (j : Fin 5) :
    (∀ i < 8, findWrite 1 i (sumAfter j).mem = some (sumLimb 0, i)) ∧
    (∀ i < 8, findWrite 1 (8 + i) (sumAfter j).mem = some (sumLimb 8, i)) ∧
    (∀ i < 8, findWrite 1 (16 + i) (sumAfter j).mem = some (sumLimb 16, i)) := by
  levels j <;> native_decide

private theorem sumExit (j : Fin 5) : exitOf (sumCode j) outS =
    if j.val = 4 then .jump label_23 else
      .cond (.cmp .eq .W64 (.reg .X22) (.lit (j.val + 1))) label_23 := by
  levels j <;> native_decide

private theorem sumNext (j : Fin 4) :
    sumOff ⟨j, by omega⟩ + (sumCode ⟨j, by omega⟩).length = testOff j := by
  rcases finCases4 j with h | h | h | h <;> subst j <;> native_decide

private theorem loopCallee {r : XReg} (hr : r ∈ loopRegs) : calleeSaved r = true := by
  cases r <;> simp_all [loopRegs, calleeSaved]

private theorem sizePending (j : Fin 5) : pendingAt j.val + 24 ≤ F := by
  have := j.isLt
  change 24 + 24 * j.val + 24 ≤ 1728
  omega

private theorem prepFrameByte [Labels] {m s t : MachineData} {a : BitVec 64}
    (j : Fin 5) (hm : Match (Env.ofMachine s [(fb m, F), (a, 24)]) (prepAfter j) t)
    (hw : (Env.ofMachine s [(fb m, F), (a, 24)]).WF) {o : Nat}
    (ho : o < tmpB) (hne : o ≠ flagAt j) :
    t.dmem.get? (loc (fb m) o) = s.dmem.get? (loc (fb m) o) := by
  refine frameByte hm hw (Nat.lt_trans ho (by native_decide)) fun w h ↦ ?_
  obtain ⟨hr, h | h⟩ := prepWrites j w h
  · exact ⟨hr, by omega⟩
  · exact ⟨hr, Or.inl (by omega)⟩

variable [Host] {k : Nat} {m : MachineData}

public abbrev PairNext (m : MachineData) (k i : Nat) (j : Fin 5) (t : MachineState) :=
  Goal m t ∨ ∃ hj' : j.val < 4,
    j.val + 1 < dim m ∧ t.pc = Host.addrOf (k + testOff ⟨j, hj'⟩) ∧ Loop m i t.data ∧ ∃ v',
    EWAt t.data.dmem (out m) v' ∧
      cont (point m) ((entries m).drop (i + 1)) (pending m t.data) (j.val + 1) v' = target m

/-- The arithmetic and memory effects of a carry at any of the five exact call sites. -/
public theorem pair (hp : Placed code k) (h : MleOfMultilinearEvalPre m)
    (hmul : Spec (Labels.label mulLabel) EWMulPre EWMulPost)
    {st : MachineState} {i : Nat} (j : Fin 5) (hj : j.val < dim m)
    (hpc : st.pc = Host.addrOf (k + prepOff j)) (hl : Loop m i st.data)
    {v : EW} (hv : EWAt st.data.dmem (out m) v)
    (hfull : st.data.dmem.get? (loc (fb m) (flagAt j)) = some 1)
    (hcont : cont (point m) ((entries m).drop (i + 1)) (pending m st.data) j v = target m) :
    Eventually (step1 Host.exe) (PairNext m k i j) st := by
  let a := elt m.regs.X4 j.val
  let p := loc (fb m) (pendingAt j.val)
  let u := ewOf st.data.dmem p
  let r := (point m)[j.val]'(pointLength ▸ hj)
  have hS := h.1
  have hP := h.2.2.2.2.1
  have ho := h.2.2.2.2.2.1
  have hO := h.2.2.2.2.2.2.1
  have haread : Readable m a 24 := Whir.Readable.sub hP.1 (by unfold dim at hj; omega)
  have haoff : OffStack m a 24 N := Whir.OffStack.sub hP.2 hP.1.2 (by unfold dim at hj; omega)
  have hread := hl.frame.readable haread
  have hR : EWAt st.data.dmem a r := by
    have he := elem_of_apart (sameOut hl.frame) hS hP.1.2 hP.2 (h.2.2.2.2.2.2.2.2).symm ho.2 hj
    change ewOf st.data.dmem a = r at he
    rw [← he]
    exact NativeRustcVm.ewAt_of_mapped hread.1
  have hU : EWAt st.data.dmem p u := NativeRustcVm.ewAt_of_mapped (frameArg hS hl.frame (sizePending j)).1.1
  have hwf := wf2 (hl.frame.readable (frameRead hS)) hread (frameApart hS haoff)
  let env := Env.ofMachine st.data [(fb m, F), (a, 24)]
  have hm : Match env (prepS j) st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frameAlign hS, rfl, nofun, trivial⟩
      (by rw [hl.frame.sp]; simp [Sym.eval]) ⟨by
        change st.data.regs.X20.toBitVec = a + BitVec.ofInt 64 (-(24 * (j.val : Int)))
        rw [hl.pointPtr]
        dsimp [a, elt, loc]
        rw [BitVec.ofInt_neg, show BitVec.ofInt 64 (24 * (j.val : Int)) = BitVec.ofNat 64 (24 * j.val) from rfl]
        bv_omega, by
        change st.data.regs.X29.toBitVec = loc (fb m) 24
        exact hl.p0, trivial⟩ trivial trivial trivial
  refine exec_at ((prepIn j).trans hp.1 (by levels j <;> native_decide)) (runPrep j) hwf hpc hm
    fun s1 hm1 hpc1 ↦ ?_
  obtain ⟨hsp1, h0, h1, h2, h20, hflag⟩ := prepArgs j
  have hx0 : s1.data.regs.X0.toBitVec = loc (fb m) tmpA := hm1.regs _ _ h0
  have hx1 : s1.data.regs.X1.toBitVec = p := hm1.regs _ _ h1
  have hx2 : s1.data.regs.X2.toBitVec = loc (fb m) tmpB := hm1.regs _ _ h2
  have hb1 := blockFrame hS hl.frame hm hm1 hwf hsp1 (fun w hw ↦ by
    obtain ⟨hr, he | he⟩ := prepWrites j w hw
    · have hle : flagAt j ≤ 1580 := Nat.sub_le ..
      exact ⟨hr, by omega⟩
    · exact ⟨hr, he.2⟩)
  have hkeep1 : ∀ q < tmpB, q ≠ flagAt j →
      s1.data.dmem.get? (loc (fb m) q) = st.data.dmem.get? (loc (fb m) q) :=
    fun _ hq hne ↦ prepFrameByte j hm1 hwf hq hne
  have hUF : EWAt s1.data.dmem p u := by
    apply Arrays.bytesAt_congr hU
    intro q hq
    have hj' := j.isLt
    simp only [NativeRustcVm.length_ewBytes] at hq
    rw [addr_add_add]
    apply hkeep1
    · change 24 + 24 * j.val + q < 1608; omega
    · change 24 + 24 * j.val + q ≠ 1580 - 4 * j.val; omega
  obtain ⟨l0, l1, l2⟩ := loadEW (env := env) (r := 1) (o := 0) (by simpa [env] using hR)
  obtain ⟨w0, w1, w2⟩ := prepEW j
  have hR1 : EWAt s1.data.dmem (loc (fb m) tmpB) (1 + r) := by
    refine writeEW hm1 (r := 0) rfl (by native_decide) w0 w1 w2 ?_ ?_ ?_
    · change Sym.eval env plusOne = (1 + r).c0.toBitVec
      simp [Sym.eval, BinOp.apply, l0, Arrays.one_add, UInt64.toBitVec_xor]
    · change env.load 1 8 8 = (1 + r).c1.toBitVec
      simpa only [Arrays.one_add] using l1
    · change env.load 1 16 8 = (1 + r).c2.toBitVec
      simpa only [Arrays.one_add] using l2
  have hpf : s1.data.dmem.get? (loc (fb m) (flagAt j)) = some 0 :=
    byteWrite hm1 (r := 0) rfl (Nat.lt_of_le_of_lt (Nat.sub_le ..) (by native_decide)) (by native_decide) hflag
  have hflag1 : Flags m s1.data := by
    intro q hq
    by_cases hqj : q = j.val
    · exact .inl (hqj ▸ hpf)
    · rw [hkeep1 _ (Nat.lt_of_le_of_lt (Nat.sub_le ..) (by native_decide)) (by dsimp [flagAt]; omega)]
      exact hl.flags q hq
  have hpend1 : pending m s1.data = setP (pending m st.data) j.val none := by
    refine pend_clear hpf fun q hq hqj ↦ ⟨hkeep1 _ (Nat.lt_of_le_of_lt (Nat.sub_le ..) (by native_decide))
      (by have := j.isLt; dsimp [flagAt]; omega), fun z hz ↦ hkeep1 _ (by dsimp [pendingAt, tmpB]; omega)
      (by have := j.isLt; dsimp [pendingAt, flagAt]; omega)⟩
  have hr1 := regs_eq_of hm hm1 _ (prepKeeps j)
  have h20A : s1.data.regs.X20.toBitVec =
      if j.val = 4 then a else m.regs.X4.toBitVec := by
    have he := hm1.regs _ _ h20
    change (s1.data.regs.getXReg .X20).toBitVec = _
    rw [he]
    split <;> rename_i hh
    · simp [Sym.eval]
    · simp only [Sym.eval]
      change a + BitVec.ofInt 64 (-(24 * (j.val : Int))) = _
      rw [BitVec.ofInt_neg, show BitVec.ofInt 64 (24 * (j.val : Int)) = BitVec.ofNat 64 (24 * j.val) from rfl]
      dsimp [a, elt, loc]
      bv_omega
  have hc1 : EWMulPre s1.data := by
    refine ⟨hb1.stackOk hS rfl (by decide : F + ewMulStack ≤ N), ?_⟩
    rw [hx0, hx1, hx2]
    obtain ⟨ha, ha'⟩ := frameArg hS hb1 (by decide : tmpA + 24 ≤ F)
    obtain ⟨hb, hb'⟩ := frameArg hS hb1 (by decide : tmpB + 24 ≤ F)
    obtain ⟨hc, hc'⟩ := frameArg hS hb1 (sizePending j)
    exact ⟨ha, ha', hc, hc', hb, hb'⟩
  refine call_then hpc1 hmul hc1 fun s2 hpc2 hp2 ↦ ?_
  rw [Nat.add_assoc, prepNext] at hpc2
  have ha2 := hp2.1 _ _ (hx1 ▸ hUF) (hx2 ▸ hR1)
  rw [hx0] at ha2
  have hb2 := callFrame hS hb1 (by decide : tmpA + 24 ≤ 1632) hx0 hp2
  have hkeep2 : ∀ q < tmpA, s2.data.dmem.get? (loc (fb m) q) = s1.data.dmem.get? (loc (fb m) q) :=
    fun _ hq ↦ callByte hb1 (by native_decide) (Nat.lt_trans hq (by native_decide)) hx0 hp2 (.inl hq) hS
  have hreg2 := hp2.2.2.1
  have hwf2 := Arrays.wf_one (hb2.readable (frameRead hS)).1 (frameRead hS).2
  have hm2 := frame_match hS hb2
  refine exec_at ((secondIn j).trans hp.1 (by levels j <;> native_decide)) (runSecond j) hwf2 hpc2 hm2
    fun s3 hm3 hpc3 ↦ ?_
  obtain ⟨hsp3, hmem3, h30, h31, h32, hr3⟩ := secondArgs j
  have hb3 := keepFrame hb2 hm2 hm3 hwf2 rfl hsp3 hmem3
  have hd3 : s3.data.dmem = s2.data.dmem := hm3.dmem_eq hwf2 hmem3
  have hreg3 := regs_eq_of hm2 hm3 _ hr3
  have hout1 : s1.data.regs.X19.toBitVec = out m := by
    exact (congrArg UInt64.toBitVec (hr1 .X19 (List.mem_filter.mpr ⟨by simp [loopRegs], rfl⟩))).trans hl.outPtr
  have hout2 : s2.data.regs.X19.toBitVec = out m := (congrArg UInt64.toBitVec (hreg2 .X19 rfl)).trans hout1
  have hx30 : s3.data.regs.X0.toBitVec = loc (fb m) tmpB := hm3.regs _ _ h30
  have hx31 : s3.data.regs.X1.toBitVec = out m := (hm3.regs _ _ h31).trans hout2
  have hx32 : s3.data.regs.X2.toBitVec = a := by
    change (s3.data.regs.getXReg .X2).toBitVec = a
    rw [hm3.regs _ _ h32]
    have he := (congrArg UInt64.toBitVec (hreg2 .X20 rfl)).trans h20A
    by_cases hh : j.val = 4
    · simpa [hh, Sym.eval, Env.ofMachine_regs] using he
    · by_cases hz : j.val = 0
      · have : a = m.regs.X4.toBitVec := by simp [a, elt, loc, hz]
        simpa [hz, hh, Sym.eval, Env.ofMachine_regs, this] using he
      · simp [hh, hz, Sym.eval, Env.ofMachine_regs, BinOp.apply, he, a]
  have hv3 : EWAt s3.data.dmem (out m) v := by
    refine Arrays.bytesAt_congr hv fun q hq ↦ ?_
    rw [hd3]
    have hn : q < 24 := by simpa only [NativeRustcVm.length_ewBytes] using hq
    have hnS : ¬InRange (stackBelow m N) N (loc (out m) q) :=
      Arrays.not_inRange_of_apart hO ho.2 (Arrays.stack_noWrap hS) hn
    have hn1 : ¬InRange (fb m) 1632 (loc (out m) q) := fun h' ↦ hnS
      (Whir.inRange_frame_sub hS (by decide : F ≤ N) (o := 0) (by decide : 0 + 1632 ≤ F) (by simpa using h'))
    have hn2 : ¬InRange (loc (fb m) tmpA) 24 (loc (out m) q) := fun h' ↦ hnS
      (Whir.inRange_frame_sub hS (by decide : F ≤ N) (by decide : tmpA + 24 ≤ F) h')
    exact (hp2.2.1 _ (by
      rw [hx0]; exact fun hh ↦ hh.elim hn2 (fun hh ↦ hnS (Whir.inRange_stack_sub hh hb1.sp (by native_decide) hS.2.1)))).trans
      (Whir.same_region_le hm1 hwf (r := 0) rfl (by decide : 1632 ≤ F)
        (fun w hw ↦ by obtain ⟨hr, h | h⟩ := prepWrites j w hw
                       · have : flagAt j ≤ 1580 := Nat.sub_le ..; exact ⟨hr, by omega⟩
                       · exact ⟨hr, h.2⟩) _ hn1)
  have hR3 : EWAt s3.data.dmem a r := by
    have he := elem_of_apart (sameOut hb3) hS hP.1.2 hP.2 (h.2.2.2.2.2.2.2.2).symm ho.2 hj
    change ewOf s3.data.dmem a = r at he
    rw [← he]
    exact NativeRustcVm.ewAt_of_mapped (hb3.readable haread).1
  have hc3 : EWMulPre s3.data := by
    refine ⟨hb3.stackOk hS rfl (by decide : F + ewMulStack ≤ N), ?_⟩
    rw [hx30, hx31, hx32]
    obtain ⟨hb, hb'⟩ := frameArg hS hb3 (by decide : tmpB + 24 ≤ F)
    exact ⟨hb, hb', hb3.readable ho, hb3.offStack hS (by decide : F + ewMulStack ≤ N) hO,
      hb3.readable haread, hb3.offStack hS (by decide : F + ewMulStack ≤ N) haoff⟩
  refine call_then hpc3 hmul hc3 fun s4 hpc4 hp4 ↦ ?_
  rw [Nat.add_assoc, secondNext] at hpc4
  have hb4 := callFrame hS hb3 (by decide : tmpB + 24 ≤ 1632) hx30 hp4
  have hreg4 := hp4.2.2.1
  have hout4 : s4.data.regs.X19.toBitVec = out m := by
    exact (congrArg UInt64.toBitVec ((hreg4 .X19 rfl).trans (hreg3 .X19 (by simp [loopRegs])))).trans hout2
  have ha4 : EWAt s4.data.dmem (loc (fb m) tmpA) (u * (1 + r)) := by
    refine Arrays.bytesAt_congr ha2 fun q hq ↦ ?_
    simp only [NativeRustcVm.length_ewBytes] at hq
    rw [addr_add_add, callByte hb3 (by native_decide) (by dsimp [tmpA, F]; omega) hx30 hp4
      (.inl (by dsimp [tmpA, tmpB]; omega)) hS, hd3]
  have hv4 := hp4.1 _ _ (hx31 ▸ hv3) (hx32 ▸ hR3)
  rw [hx30] at hv4
  have hwf4 := outWF h hb4
  have hm4 := out_match hS hb4 hout4
  refine exec_at ((sumIn j).trans hp.1 (by levels j <;> native_decide)) (runSum j) hwf4 hpc4 hm4
    fun s5 hm5 hpc5 ↦ ?_
  obtain ⟨hsp5, hw5, hreg5⟩ := sumArgs j
  have hb5 := blockOut hS hb4 hO ho hm4 hm5 hwf4 hsp5 hw5
  let e4 := Env.ofMachine s4.data [(fb m, F), (out m, 24)]
  obtain ⟨la0, la1, la2⟩ := loadEW (env := e4) (r := 0) (o := tmpA) ha4
  obtain ⟨lb0, lb1, lb2⟩ := loadEW (env := e4) (r := 0) (o := tmpB) hv4
  obtain ⟨s0, s1w, s2w⟩ := sumEW j
  let z := u * (1 + r) + v * r
  have hz : EWAt s5.data.dmem (out m) z := by
    have he := writeEW hm5 (r := 1) (o := 0) rfl (by native_decide) (by simpa using s0)
        (by simpa using s1w) (by simpa using s2w) (x := z)
    rw [show loc (out m) 0 = out m by simp [loc]] at he
    change (Sym.eval e4 (sumLimb 0) = _ → Sym.eval e4 (sumLimb 8) = _ →
      Sym.eval e4 (sumLimb 16) = _ → _) at he
    apply he <;> simp only [Sym.eval, BinOp.apply, ext_W64, low_W64, la0, la1, la2, lb0, lb1, lb2] <;>
      exact (BitVec.xor_comm _ _).trans (UInt64.toBitVec_xor _ _).symm
  have hkeep5 : ∀ q < tmpA, s5.data.dmem.get? (loc (fb m) q) = s1.data.dmem.get? (loc (fb m) q) := by
    intro q hq
    rw [outKeepsFrame hS hO hm5 hwf4 (Nat.lt_trans hq (by native_decide)) hw5,
      callByte hb3 (by native_decide) (Nat.lt_trans hq (by native_decide)) hx30 hp4 (.inl (Nat.lt_trans hq (by native_decide))) hS, hd3]
    exact hkeep2 q hq
  have hflags5 : Flags m s5.data := flagCongr hflag1 fun q hq ↦
    hkeep5 _ (Nat.lt_of_le_of_lt (Nat.sub_le ..) (by native_decide))
  have hpend5 : pending m s5.data = pending m s1.data := by
    refine pendCongr fun q hq ↦ ⟨hkeep5 _ (Nat.lt_of_le_of_lt (Nat.sub_le ..) (by native_decide)), fun o ho ↦ ?_⟩
    exact hkeep5 _ (by dsimp [pendingAt, tmpA]; omega)
  have hcont5 : cont (point m) ((entries m).drop (i + 1)) (pending m s5.data) (j.val + 1) z = target m := by
    have he : pending m st.data j.val = some u := by rw [pending, ite_eq_left ⟨j.isLt, hfull⟩]
    rw [hpend5, hpend1, ← NativeRustcVm.Mle.cont_some _ _ (pointLength ▸ hj) he]
    exact hcont
  have hret := hp.label (j := b32Offset) label_23_at
  have hdone (ht : dim m ≤ j.val + 1) (hpc5 : s5.pc = Host.addrOf (k + b32Offset)) :
      Eventually (step1 Host.exe) (PairNext m k i j) s5 := by
    rw [NativeRustcVm.Mle.cont_top _ (pointLength ▸ ht)] at hcont5
    exact Eventually.mono (finish hp hS hpc5 hb5 (hcont5 ▸ hz)) fun _ h ↦ Or.inl h
  rw [sumExit j] at hpc5
  by_cases h4 : j.val = 4
  · rw [ite_eq_left h4] at hpc5
    exact hdone (by have := h.2.2.1; dsimp [dim] at *; omega) (hpc5.trans hret)
  · rw [ite_eq_right h4] at hpc5
    simp only [PcOk] at hpc5
    sym_simp at hpc5
    have hx22 : s4.data.regs.X22 = m.regs.X5 := by
      exact (hreg4 .X22 rfl).trans ((hreg3 .X22 (by simp [loopRegs])).trans
        ((hreg2 .X22 rfl).trans ((hr1 .X22 (List.mem_filter.mpr ⟨by simp [loopRegs], rfl⟩)).trans hl.pointLen)))
    simp only [Env.ofMachine_regs, show s4.data.regs.getXReg .X22 = m.regs.X5 from hx22] at hpc5
    have hj4 : j.val < 4 := by have := j.isLt; omega
    have heq : (m.regs.X5.toBitVec == BitVec.ofNat 64 (j.val + 1)) = true ↔ dim m = j.val + 1 := by
      rw [beq_iff_eq]
      constructor
      · intro hh
        have e := congrArg BitVec.toNat hh
        simpa [Nat.mod_eq_of_lt (show j.val + 1 < 18446744073709551616 by omega)] using e
      · intro hh
        apply BitVec.eq_of_toNat_eq
        simpa [Nat.mod_eq_of_lt (show j.val + 1 < 18446744073709551616 by omega)] using hh
    by_cases hlast : dim m = j.val + 1
    · exact hdone (by omega) (((pc_cond hpc5).1 (heq.mpr hlast)).trans hret)
    · have hs5 := (pc_cond hpc5).2 (fun h ↦ hlast (heq.mp h))
      rw [Nat.add_assoc, sumNext ⟨j, hj4⟩] at hs5
      have hr5 := regs_eq_of hm4 hm5 _ hreg5
      have hkeepRegs : ∀ r ∈ loopRegs, s5.data.regs.getXReg r = st.data.regs.getXReg r := by
        intro r hr
        rw [hr5 r hr, hreg4 r (loopCallee hr), hreg3 r hr, hreg2 r (loopCallee hr)]
        by_cases he : r = .X20
        · subst r
          apply UInt64.toBitVec_inj.mp
          change s1.data.regs.X20.toBitVec = st.data.regs.X20.toBitVec
          rw [h20A, ite_eq_right h4]
          exact hl.pointPtr.symm
        · refine hr1 r (List.mem_filter.mpr ⟨hr, ?_⟩)
          change (!(r == .X20)) = true
          cases hb : (r == .X20)
          · rfl
          · exact absurd (XReg.eq_of_beq hb) he
      exact .done _ (.inr ⟨hj4, by omega, hs5, hl.move hb5 hkeepRegs (fun q hq hq' ↦
        (hkeep5 q (by dsimp [tmpA]; omega)).trans (hkeep1 q (by dsimp [tmpB]; omega)
          (by have := j.isLt; dsimp [flagAt]; omega))) hflags5, z, hz, hcont5⟩)

end NativeRustcVmArm.Arrays.MleOfMultilinearEval
