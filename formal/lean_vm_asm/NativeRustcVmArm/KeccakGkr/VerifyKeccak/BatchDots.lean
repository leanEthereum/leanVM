module

public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.BatchWords
public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.CommitV6Base

/-! The two word-claim dot products and their transcript refinement. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.VerifyKeccak
open NativeRustcVm (Region EWsAt InAny)
open NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.KeccakGkr (scratchBytes)
open LeanVM.Protocol.Verifier (keccakOut keccakInw keccakWordBits keccakInputBase
  keccakInputWords keccakOutputWords)

public section

variable [Host] {k : Nat} {m0 m : MachineData} {a : Region} {s : TState} {inst values : Array EW}

omit [Host] in
private theorem extractAt {d : DataMem} {p : BitVec 64} {xs : Array EW} (h : EWsAt d p xs.toList)
    (i n : Nat) : EWsAt d (off p (16 * i)) (xs.extract i (i + n)).toList := by
  rw [Array.toList_extract, List.extract_eq_take_drop, show i + n - i = n by omega]
  exact (h.drop i).take n

omit [Host] in
private theorem map_getD_eq_extract {xs : Array EW} {i n : Nat} (h : i + n ≤ xs.size) :
    ((Array.range n).map fun j ↦ xs.getD (i + j) 0) = xs.extract i (i + n) := by
  have hsize : (xs.extract i (i + n)).size = n := by rw [Array.size_extract, Nat.min_eq_left h]; omega
  apply Array.ext (by simp [hsize])
  intro j hj hj'
  have hjn : j < n := by simpa using hj
  rw [Array.getElem_map, Array.getElem_range, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem (by omega), Option.getD_some, Array.getElem_extract]

private theorem stepGuard (hb : Body m0 m)
    {ds : List Directive} {i : Nat} {S : SState} {c : SBool} {l : Label} {R : MachineState → Prop}
    (hcode : ds.IsInfixAt Host.prog i) (hx : exec ds regsS = some (S, .cond c l))
    (hc : c.eval (Env.ofMachine m []) = false) (hn : S.mem = []) (hs : S.sp = regsS.sp)
    (hr : allXRegs.all (fun r ↦ (regsS.reg r).isSome && S.reg r == regsS.reg r) = true)
    (cont : ∀ m', Body m0 m' → m'.dmem = m.dmem →
      (∀ r, m'.regs.getXReg r = m.regs.getXReg r) →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (i + ds.length)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf i⟩ := by
  refine exec_then hcode hx (Env.wf_nil _) (body_regs_match m) fun st hm hpc ↦ ?_
  obtain ⟨d, pc⟩ := st
  simp only [PcOk, hc, Bool.false_eq_true, ↓reduceIte] at hpc
  subst pc
  exact cont d (hb.ofBlock (body_regs_match m) hm (Env.wf_nil _) rfl hn hs (by simp))
    (hm.dmem_eq (Env.wf_nil _) hn) (fun r ↦
      NativeRustcVmArm.Arrays.regs_eq_of (body_regs_match m) hm allXRegs hr r (mem_allXRegs r))

omit [Host] in
private theorem preserveWeights (hs : StackOk m0 verifyKeccakStack) (hb : Body m0 m) {st : MachineData}
    {N : Nat} (hn : N ≤ 3648) {p : BitVec 64} {xs : Array EW}
    (ho : NoWrap p (16 * xs.size)) (ha : Apart p (16 * xs.size) (stackBelow m0 verifyKeccakStack) verifyKeccakStack)
    (hx : EWsAt m.dmem p xs.toList)
    (hm : SameOutside m.dmem st.dmem (InRange (stackBelow m N) N)) : EWsAt st.dmem p xs.toList := by
  apply NativeRustcVm.Tables.EWsAt.of_same hx (n := 16 * xs.size) _ (by simp)
  intro i hi
  apply hm
  have han := hb.apart hs.2.1 ha (by rw [stack_eq]; omega : 2576 + N ≤ verifyKeccakStack)
  exact NativeRustcVm.Apart.not_inRange han ho (base_noWrap (body_stack hs hb hn).2.1)
    (NativeRustcVm.inRange_add hi (by change p.toNat + 16 * xs.size ≤ 2 ^ 64 at ho; omega))

private theorem callDot (hpre : VerifyKeccakPre a s inst values m0)
    (hds : Spec (Labels.label NativeRustcVmArm.Vm.Dot.entryLabel) DotPre DotPost)
    {st : MachineState} {next : Int64} (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.Dot.entryLabel ∧
      retOf st.data = next) (hb : Body m0 st.data) {xs ys : Array EW}
    (h1 : xs.size = st.data.regs.X1.toNat) (h3 : ys.size = st.data.regs.X3.toNat)
    (hx : EWsAt st.data.dmem st.data.regs.X0.toBitVec xs.toList)
    (hy : EWsAt st.data.dmem st.data.regs.X2.toBitVec ys.toList)
    (hL : SliceOk st.data st.data.regs.X0 st.data.regs.X1 dotStack)
    (hR : SliceOk st.data st.data.regs.X2 st.data.regs.X3 dotStack) {R : MachineState → Prop}
    (cont : ∀ m', Body m0 m' → ewRet m' = dot xs ys →
      SameOutside st.data.dmem m'.dmem (InRange (stackBelow st.data dotStack) dotStack) →
      Saved st.data m' → Eventually (step1 Host.exe) R ⟨m', next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hs := hpre.1
  have ha := mainAreas hpre
  refine hb.leafAt hs.2.1 (N' := dotStack) (by decide) (by simp) slots_fit
    (fun _ h ↦ body_outside hs ha h) hds hpc ⟨body_stack hs hb (by decide), hL, hR⟩ ?_ ?_
  · intro m' ⟨_, hw, hsv⟩
    exact ⟨NativeRustcVm.SameOutside.mono hw (fun _ hq ↦ .inl (hq.resolve_left (by simp [InRange]))), hsv⟩
  · intro m' hm' ⟨hx', hw, hsv⟩ _
    unfold slice at hx'
    rw [← h1, ← h3, ← Array.length_toList (xs := xs), ← Array.length_toList (xs := ys),
      NativeRustcVm.ewsOf_of_ewsAt hx, NativeRustcVm.ewsOf_of_ewsAt hy, Array.toArray_toList,
      Array.toArray_toList] at hx'
    exact cont m' hm' hx' (NativeRustcVm.SameOutside.mono hw (fun _ hq ↦ hq.resolve_left (by simp [InRange]))) hsv

private theorem batch_kept {env : Env} {A B : SState} {m' : MachineData}
    (h : BatchRegs m0 m) (hm : Match env A m) (hm' : Match env B m')
    (hk : ([.X19, .X20, .X21, .X22, .X23, .X24, .X25] : List XReg).all
      (fun r ↦ (A.reg r).isSome && B.reg r == A.reg r) = true) : BatchRegs m0 m' := by
  have f r hr := NativeRustcVmArm.Arrays.regs_eq_of hm hm' _ hk r hr
  exact ⟨(f .X19 (by simp)).trans h.x19, (f .X20 (by simp)).trans h.x20,
    (f .X21 (by simp)).trans h.x21, (f .X22 (by simp)).trans h.x22,
    (f .X23 (by simp)).trans h.x23, (f .X24 (by simp)).trans h.x24,
    (f .X25 (by simp)).trans h.x25⟩

private theorem kernel_keep (hp : VerifyKeccakPre a s inst values m0) (hb : Body m0 m)
    {z : MachineData} {ws : Array EW} (hw : ws.size = 128)
    (h : EWsAt m.dmem (V6.owAddr m0) ws.toList)
    (hs : SameOutside m.dmem z.dmem (InRange (stackBelow m dotStack) dotStack)) :
    EWsAt z.dmem (V6.owAddr m0) ws.toList := by
  have hA := mainAreas hp
  let scratch : Region := ⟨scA m0, scratchBytes⟩
  have hr : scratch ∈ outputs m0 := by simp [scratch, outputs]
  have hn := (KeccakGkr.Areas.ok (r := scratch) hA (.inl hr)).2
  have ha := KeccakGkr.Areas.apart_stack hA hr
  refine preserveWeights hp.1 hb (by decide : dotStack ≤ 3648) ?_ ?_ h hs
  · rw [hw]
    exact NativeRustcVm.NoWrap.sub hn (by decide : 142336 + 16 * 128 ≤ scratchBytes)
  · rw [hw]
    have hsub := KeccakGkr.Apart.sub ha hn (base_noWrap hp.1.2.1)
      (o := 142336) (n := 16 * 128) (o' := 0) (n' := verifyKeccakStack)
      (by decide : 142336 + 16 * 128 ≤ scratchBytes) (by omega) (by decide) (by decide)
    simpa only [NativeRustcVm.addr_add_zero] using hsub

private theorem ts_keep (hp : VerifyKeccakPre a s inst values m0) (hb : Body m0 m)
    {z : MachineData} {sj : TState} (hts : TStateAt m.dmem (tA m0) a sj)
    (hs : SameOutside m.dmem z.dmem (InRange (stackBelow m dotStack) dotStack)) (hsv : Saved m z) :
    TStateAt z.dmem (tA m0) a sj := by
  have ha := mainAreas hp
  have it : (⟨tA m0, tstateBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
  have ia : a ∈ inputs a inst values m0 := by simp [inputs]
  have hn := base_noWrap (body_stack hp.1 hb (by decide : dotStack ≤ 3648)).2.1
  have ht := hb.apart hp.1.2.1 (KeccakGkr.Areas.apart_stack ha it) (by decide : 2576 + dotStack ≤ verifyKeccakStack)
  have haf := hb.apart hp.1.2.1 (KeccakGkr.Areas.stack_rs ha ia).symm (by decide : 2576 + dotStack ≤ verifyKeccakStack)
  exact hts.frame hsv.2.2 (fun q hq ↦
    ⟨fun h ↦ NativeRustcVm.Apart.not_inRange ht hts.footprint.1.2 hn h hq,
      fun h ↦ NativeRustcVm.Apart.not_inRange haf hts.footprint.2.1.2 hn h hq⟩) hs

private theorem callBatch (hpre : VerifyKeccakPre a s inst values m0)
    (spec : Spec (Labels.label NativeRustcVmArm.Vm.Dot.entryLabel) DotPre DotPost)
    {st : MachineState} {next : Int64} (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.Dot.entryLabel ∧
      retOf st.data = next) (hb : Body m0 st.data) {ws : Array EW} {n o i : Nat}
    (hn : 0 < n) (hw : ws.size = n) (hov : o + 16 * n ≤ scratchBytes) (hiv : i + n ≤ values.size)
    (h0 : st.data.regs.X0.toBitVec = off (scA m0) o) (h1 : st.data.regs.X1.toNat = n)
    (h2 : st.data.regs.X2.toBitVec = off (valuesA m0) (16 * i)) (h3 : st.data.regs.X3.toNat = n)
    (hws : EWsAt st.data.dmem (off (scA m0) o) ws.toList) {R : MachineState → Prop}
    (cont : ∀ z, Body m0 z → ewRet z = dot ws (values.extract i (i + n)) →
      SameOutside st.data.dmem z.dmem (InRange (stackBelow st.data dotStack) dotStack) →
      Saved st.data z → Eventually (step1 Host.exe) R ⟨z, next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hpre' := hpre
  obtain ⟨hs, _, _, _, _, _, _, _, _, _, _, _, _, _, hv, _⟩ := hpre'
  have hA := mainAreas hpre
  have hr : (⟨scA m0, scratchBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
  have hvR : ewsRegion (valuesA m0) values.size ∈ inputs a inst values m0 := by simp [inputs]
  have hv' : EWsAt st.data.dmem (valuesA m0) values.toList :=
    NativeRustcVm.Tables.EWsAt.of_same hv (body_read hs hA hb hvR) (by simp [ewsRegion])
  have hn' : (values.extract i (i + n)).size = n := by
    rw [Array.size_extract, Nat.min_eq_left hiv]; omega
  refine callDot hpre spec hpc hb (hw.trans h1.symm) (hn'.trans h3.symm)
    (h0 ▸ hws) (h2 ▸ extractAt hv' i n) ?_ ?_ cont
  · unfold SliceOk
    rw [h0, h1]
    exact subSlice hpre hb (.inl hr) hov (by omega) (by decide : dotStack ≤ 3648)
  · unfold SliceOk
    rw [h2, h3]
    exact subSlice hpre hb (.inr hvR) (by change 16 * i + 16 * n ≤ 16 * values.size; omega)
      (by omega) (by decide : dotStack ≤ 3648)

/-- Batch both word ranges and resume at the zero-bit grind. -/
theorem batchDots (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m0)
    (hdot : Spec (Labels.label NativeRustcVmArm.Vm.Dot.entryLabel) DotPre DotPost)
    (hb : Body m0 m) (hr : BatchRegs m0 m) (h0 : m.regs.X0 = 1) (h27 : m.regs.X27 = 142336)
    {xs : Array EW} {sj : TState} (hsample : (sampleChallenges 7).run s = some (xs, sj))
    (hsz : xs.size = 7) (hker : EWsAt m.dmem (V6.owAddr m0) (eqKernel xs).toList)
    (hts : TStateAt m.dmem (tA m0) a sj) {R : MachineState → Prop}
    (cont : ∀ z ow iw out inp, V6.AfterDots a s inst values m0 z sj ow iw out inp →
      Eventually (step1 Host.exe) R ⟨z, Host.addrOf (k + b8Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b3Offset)⟩ := by
  have hpre' := hpre
  obtain ⟨hs, _, _, _, _, _, _, _, hl, _, _, _, hv, hfit, _, _⟩ := hpre'
  have hA := mainAreas hpre
  obtain ⟨hvo, hvi⟩ := hfit
  have hv76 : 76 ≤ values.size := hvo
  have hv97 : 97 ≤ values.size := hvi
  have hsz' : (eqKernel xs).size = 128 := by rw [NativeRustcVm.size_eqKernel, hsz]; decide
  let ow := (eqKernel xs).extract 0 keccakOutputWords
  let iw := (eqKernel xs).extract keccakInputBase (keccakInputBase + keccakInputWords)
  have how : ow.size = 35 := by simp [ow, Array.size_extract, hsz']; decide
  have hiw : iw.size = 21 := by simp [iw, Array.size_extract, hsz']; decide
  refine stepGuard hb (b3_in_code.trans hp.1 (by simp [b3])) e3 ?_ rfl rfl (by decide) fun m4 hb4 hd4 hregs4 ↦ ?_
  · simp only [SBool.eval, Sym.eval, Env.ofMachine_regs]
    rw [show m.regs.getXReg .X0 = 1 from h0]
    rfl
  rw [Nat.add_assoc, b3_next]
  have hr4 := hr.kept (fun r _ ↦ hregs4 r)
  refine stepGuard hb4 (b4_in_code.trans hp.1 (by simp [b4])) e4 ?_ rfl rfl (by decide) fun m5 hb5 hd5 hregs5 ↦ ?_
  · have hlt : 76 ≤ m4.regs.X25.toNat := by rw [hr4.x25, ← hv]; exact hv76
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs]
    change (m4.regs.X25.toBitVec.ult 76#64) = false
    rw [BitVec.ult_eq_decide, UInt64.toNat_toBitVec, show (76#64 : BitVec 64).toNat = 76 from rfl]
    exact decide_eq_false (by omega)
  rw [Nat.add_assoc, b4_next]
  have hr5 := hr4.kept (fun r _ ↦ hregs5 r)
  have hwf5 := body_wf hs hA hb5
  have hm5 := body_match hs hb5
  refine exec_then (b5_in_code.trans hp.1 (by simp [b5])) e5 hwf5 hm5 fun c5 h5 pc5 ↦ ?_
  have hb5' := body_step hs hb5 hwf5 h5 rfl rfl
  have hr5' := batch_kept hr5 hm5 h5 (by decide)
  have hd5' := (h5.dmem_eq hwf5 rfl).trans (hd5.trans hd4)
  have x27_5 : c5.data.regs.X27 = 142336 :=
    (UInt64.toBitVec_inj.mp (h5.regs .X27 _ rfl)).trans ((hregs5 .X27).trans ((hregs4 .X27).trans h27))
  have hx0 : c5.data.regs.X0.toBitVec = V6.owAddr m0 := by
    rw [show c5.data.regs.X0.toBitVec = _ from h5.regs .X0 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [show m5.regs.getXReg .X19 = _ from hr5.x19, hregs5 .X27, hregs4 .X27,
      show m.regs.getXReg .X27 = _ from h27]
    rfl
  have hx2 : c5.data.regs.X2.toBitVec = off (valuesA m0) (16 * keccakOut) := by
    rw [show c5.data.regs.X2.toBitVec = _ from h5.regs .X2 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [show m5.regs.getXReg .X24 = _ from hr5.x24]
    rfl
  have ker5 : EWsAt c5.data.dmem (V6.owAddr m0) (eqKernel xs).toList := hd5'.symm ▸ hker
  have ow5 : EWsAt c5.data.dmem (V6.owAddr m0) ow.toList := by
    simpa only [ow, off, Nat.zero_add, Nat.mul_zero, NativeRustcVm.addr_add_zero] using
      extractAt ker5 0 keccakOutputWords
  simp only [PcOk, Nat.add_assoc, b5_next] at pc5
  refine callBatch hpre hdot pc5 hb5' (n := 35) (o := 142336) (i := keccakOut)
    (by decide) how (by decide) hv76 hx0 (congrArg BitVec.toNat (h5.regs .X1 _ rfl))
    hx2 (congrArg BitVec.toNat (h5.regs .X3 _ rfl)) ow5 fun m6 hb6 ho hw6 hsv6 ↦ ?_
  have hr6 := hr5'.kept hsv6.1
  have x27_6 : m6.regs.X27 = 142336 := (hsv6.1 .X27 rfl).trans x27_5
  have ker6 := kernel_keep hpre hb5' hsz' ker5 hw6
  have ts6 := ts_keep hpre hb5' (hd5'.symm ▸ hts) hw6 hsv6
  refine stepGuard hb6 (b6_in_code.trans hp.1 (by simp [b6])) e6 ?_ rfl rfl (by decide)
    fun m7 hb7 hd7 regs7 ↦ ?_
  · have hlt : 97 ≤ m6.regs.X25.toNat := by rw [hr6.x25, ← hv]; exact hv97
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs]
    change (m6.regs.X25.toBitVec.ult 97#64) = false
    rw [BitVec.ult_eq_decide, UInt64.toNat_toBitVec, show (97#64 : BitVec 64).toNat = 97 from rfl]
    exact decide_eq_false (by omega)
  rw [Nat.add_assoc, b6_next]
  have hr7 := hr6.kept (fun r _ ↦ regs7 r)
  have wf7 := body_wf hs hA hb7
  have hm7 := body_match hs hb7
  refine exec_then (b7_in_code.trans hp.1 (by simp [b7])) e7 wf7 hm7 fun c7 h7 pc7 ↦ ?_
  have hb7' := body_step hs hb7 wf7 h7 rfl rfl
  have hr7' := batch_kept hr7 hm7 h7 (by decide)
  have hd7' := (h7.dmem_eq wf7 rfl).trans hd7
  have hx0' : c7.data.regs.X0.toBitVec = V6.iwAddr m0 := by
    rw [show c7.data.regs.X0.toBitVec = _ from h7.regs .X0 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [show m7.regs.getXReg .X19 = _ from hr7.x19]
    rfl
  have hx2' : c7.data.regs.X2.toBitVec = off (valuesA m0) (16 * keccakInw) := by
    rw [show c7.data.regs.X2.toBitVec = _ from h7.regs .X2 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [show m7.regs.getXReg .X24 = _ from hr7.x24]
    rfl
  have ker7 : EWsAt c7.data.dmem (V6.owAddr m0) (eqKernel xs).toList := hd7'.symm ▸ ker6
  have iw7 : EWsAt c7.data.dmem (V6.iwAddr m0) iw.toList := by
    have haddr : off (V6.owAddr m0) (16 * keccakInputBase) = V6.iwAddr m0 :=
      NativeRustcVm.addr_add_add ..
    exact haddr ▸ extractAt ker7 keccakInputBase keccakInputWords
  have x27_7 : c7.data.regs.X27 = 142336 :=
    (UInt64.toBitVec_inj.mp (h7.regs .X27 _ rfl)).trans ((regs7 .X27).trans x27_6)
  simp only [PcOk, Nat.add_assoc, b7_next] at pc7
  refine callBatch hpre hdot pc7 hb7' (n := 21) (o := 143104) (i := keccakInw) (by decide)
    hiw (by decide) hv97 hx0' (congrArg BitVec.toNat (h7.regs .X1 _ rfl))
    hx2' (congrArg BitVec.toNat (h7.regs .X3 _ rfl)) iw7 fun z hb8 hinput hw8 hsv8 ↦ ?_
  have regs8 := hr7'.kept hsv8.1
  have ker8 := kernel_keep hpre hb7' hsz' ker7 hw8
  have ts8 := ts_keep hpre hb7' (hd7'.symm ▸ ts6) hw8 hsv8
  have x29_8 : z.regs.X29 = (dot ow (values.extract keccakOut (keccakOut + 35))).c0 :=
    (hsv8.1 .X29 rfl).trans ((UInt64.toBitVec_inj.mp (h7.regs .X29 _ rfl)).trans
      ((regs7 .X0).trans (congrArg EW.c0 ho)))
  have x28_8 : z.regs.X28 = (dot ow (values.extract keccakOut (keccakOut + 35))).c1 :=
    (hsv8.1 .X28 rfl).trans ((UInt64.toBitVec_inj.mp (h7.regs .X28 _ rfl)).trans
      ((regs7 .X1).trans (congrArg EW.c1 ho)))
  refine cont z ow iw _ _ ⟨hb8, regs8.x19, regs8.x20, regs8.x21, regs8.x22, regs8.x23,
    (hsv8.1 .X27 rfl).trans x27_7, congrArg EW.c0 hinput, congrArg EW.c1 hinput,
    x29_8, x28_8, ts8, ?_, how, ?_, hiw, ?_⟩
  · simpa only [ow, off, Nat.zero_add, Nat.mul_zero, NativeRustcVm.addr_add_zero] using
      extractAt ker8 0 keccakOutputWords
  · have haddr : off (V6.owAddr m0) (16 * keccakInputBase) = V6.iwAddr m0 :=
      NativeRustcVm.addr_add_add ..
    exact haddr ▸ extractAt ker8 keccakInputBase keccakInputWords
  · unfold verifyKeccakWords keccakClaims
    simp only [StateT.run_bind, show keccakWordBits = 7 by decide, hsample, Option.bind_eq_bind,
      Option.bind_some, StateT.run_pure]
    rw [map_getD_eq_extract hvo, map_getD_eq_extract hvi, ← hl]
    rfl

end

end NativeRustcVmArm.KeccakGkr.VerifyKeccak
