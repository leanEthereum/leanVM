module

public import NativeRustcVmX64.Top.VerifyExecution.EvalResult
public import NativeRustcVm.Top.Walk
public import NativeRustcVmX64.Spec.Program

/-!
# `verify_execution`: the bytecode's claim (x86-64)

The program evaluation writes its cubic result to the frame at offset `48`. The verifier checks
its tag at `b20`, compares the three limbs in `b21` through `b23`, and returns the resulting
verdict (phase 8, `walkBytecode`).
-/

namespace NativeRustcVmX64.Top.VerifyExecution

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyExecution NativeRustcVmX64.Transcript
open NativeRustcVmX64.Top NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.Top (walkBytecode)
open NativeRustcVm (Region)

open NativeRustcVm.Top (workLowOff workScaledOff workBusOff)
public section

theorem walkBytecode_run (p : NativeVm.Model.Program) (bus : BusResultW) (s : TState) :
    (walkBytecode p bus).run s = (p.evaluate bus.bytecodePoint).bind
      fun c ↦ if c == bus.bytecodeValue then some ((), s) else none := by
  unfold walkBytecode
  cases p.evaluate bus.bytecodePoint with
  | none => rfl
  | some c =>
    by_cases hc : (c == bus.bytecodeValue) = true
    · simp only [liftOpt, pure_bind, require, hc, ↓reduceIte, Option.bind_some]; rfl
    · simp only [liftOpt, pure_bind, require, hc, Bool.false_eq_true, ↓reduceIte,
        Option.bind_some]; rfl

variable [Host] {k : Nat}

/-- The two fields of `BusW` read by the final bytecode check. -/
@[expose] def BytecodeClaimAt (d : DataMem) (w : BitVec 64) (bus : BusResultW) : Prop :=
  NativeRustcVm.BufEWAt d (off w bytecodePointOff) 67 bus.bytecodePoint.toList ∧
    NativeRustcVm.EWAt d (off w bytecodeValueOff) bus.bytecodeValue

omit [Host] in
theorem BytecodeClaimAt.of_bus {d : DataMem} {w : BitVec 64} {bus : BusResultW}
    (h : NativeRustcVm.Bus.BusWAt d (off w workBusOff) bus) : BytecodeClaimAt d w bus := by
  have hp := h.bytecode_point
  have hv := h.bytecode_value
  rw [off_off] at hp hv
  exact ⟨hp, hv⟩

omit [Host] in
theorem BytecodeClaimAt.of_same {d d' : DataMem} {w : BitVec 64} {bus : BusResultW}
    (h : BytecodeClaimAt d w bus) (hs : NativeRustcVm.Layout.Same d d' (off w bytecodePointOff) 1640) :
    BytecodeClaimAt d' w bus := by
  have hv := hs.sub (o := 1616) (k := 24) (by native_decide)
  have hvalue : bytecodePointOff + 1616 = bytecodeValueOff := by native_decide
  rw [show off w bytecodePointOff + 1616#64 = off w bytecodeValueOff by
    change off (off w bytecodePointOff) 1616 = off w bytecodeValueOff
    rw [off_off, hvalue]] at hv
  exact ⟨NativeRustcVm.Layout.BufEWAt.of_same h.1 hs (by native_decide),
    NativeRustcVm.Layout.EWAt.of_same h.2 hv le_rfl⟩

/-- **The bytecode's claim**, from `b19`: the function returns phase 8's result. -/
theorem callEval (hp : Placed code k)
    (hpe : Spec (Labels.label NativeRustcVmX64.Vm.ProgramEvaluate.entryLabel) ProgramEvaluatePre
      ProgramEvaluatePost)
    {a : Region} {m0 : MachineData} (g : Geo a m0) {st : MachineState} (h : At m0 st.data)
    (hpc : st.pc = Host.addrOf (k + b19Offset))
    (hn : NativeRustcVm.WordAt st.data.dmem (off (fb m0) 40) (UInt64.ofBitVec (reg m0 .rdx)))
    {s : TState} (hts : TStateAt st.data.dmem (reg m0 .rdi) a s) {bus : BusResultW}
    (hbus : BytecodeClaimAt st.data.dmem (reg m0 .r8) bus) :
    Eventually (step1 Host.exe)
      (Done a m0 ((walkBytecode (progOf m0 (reg m0 .rsi) (reg m0 .rdx)) bus).run s)) st := by
  have hF := g.F
  have h8 := g.e8
  have hwN := g.wN
  have hwS := g.wS
  have hbS := g.bS
  have hwb := g.wb
  have hbN := g.bN
  -- the bus's bytecode point and claimed value
  obtain ⟨⟨hpl', hpw', hpe2⟩, hv⟩ := hbus
  rw [show off (reg m0 .r8) bytecodePointOff + 8#64 = off (reg m0 .r8) (bytecodePointOff + 8) from off_off _ _ _] at hpe2
  refine callBlock hp g h b19_in_code (by simp [b19]) exit_b19 ok_b19.1 (by native_decide) (by native_decide) hpc
    fun st1 hm1 hC hk1 hs1 hpc1 ↦ ?_
  obtain ⟨-, hw8, hrdi, hrsi, hrdx, hrcx, hr8, hr9⟩ := ok_b19
  -- the registers and the argument word
  have hcnd : (SBool.cmp .ult .W64 (.load 1 bytecodePointOff 8) (.lit 68)).eval
      (wenv m0 st.data (Host.addrOf (k + b19Offset + b19.length)).toBitVec) = true := by
    simp only [SBool.eval, Sym.eval]
    rw [wload hpw']
    have hb : Width.W64.bits = 64 := rfl
    simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
      UInt64.toNat_toBitVec, Nat.toUInt64_eq, UInt64.toNat_ofNat', hb]
    omega
  have hite : ∀ x y : Sym, (Sym.ite (.cmp .ult .W64 (.load 1 bytecodePointOff 8) (.lit 68)) x y).eval
      (wenv m0 st.data (Host.addrOf (k + b19Offset + b19.length)).toBitVec) =
      x.eval (wenv m0 st.data (Host.addrOf (k + b19Offset + b19.length)).toBitVec) :=
    fun x y ↦ by show (if _ then _ else _) = _; simp only [hcnd, ↓reduceIte]
  have eRdi : reg st1.data .rdi = off (fb m0) 48 := (hm1.regs .rdi _ hrdi).trans (eval_ptr0 48)
  have eRsi : reg st1.data .rsi = reg m0 .rsi := (hm1.regs .rsi _ hrsi).trans h.r15
  have eRdx : reg st1.data .rdx = reg m0 .rdx := (hm1.regs .rdx _ hrdx).trans (fload hn)
  have eRcx : reg st1.data .rcx = off (reg m0 .r8) (bytecodePointOff + 8) :=
    (hm1.regs .rcx _ hrcx).trans ((hite _ _).trans (wptr (bytecodePointOff + 8)))
  have eR8 : (reg st1.data .r8).toNat = bus.bytecodePoint.size := by
    rw [show reg st1.data .r8 = _ from (hm1.regs .r8 _ hr8).trans ((hite _ _).trans (wload hpw'))]
    have := Array.length_toList (xs := bus.bytecodePoint)
    simp only [UInt64.toNat_toBitVec, Nat.toUInt64_eq, UInt64.toNat_ofNat', Array.length_toList]
    omega
  have eR9 : reg st1.data .r9 = off (reg m0 .r8) workLowOff := (hm1.regs .r9 _ hr9).trans (wptr _)
  have ea0 : stackArg st1.data 0 = off (reg m0 .r8) workScaledOff :=
    (hC.stackArg_written hm1 (by native_decide) hw8).trans (wptr workScaledOff)
  -- what the block kept
  have hsk : NativeRustcVm.SameOutside st.data.dmem st1.data.dmem (Chg m0 32 0 0) :=
    hs1.mono fun _ h ↦ h.chg
  have hpt1 : NativeRustcVm.EWsAt st1.data.dmem (off (reg m0 .r8) (bytecodePointOff + 8))
      bus.bytecodePoint.toList :=
    NativeRustcVm.Tables.EWsAt.of_same hpe2 (g.keep hsk (n := 1608) (by native_decide) (by native_decide)
      (Or.inr (Nat.zero_le _))) (by omega)
  have hTb := g.tb
  have hprog : NativeRustcVm.WordsAt st1.data.dmem (reg m0 .rsi)
      (NativeRustcVm.wordsOf m0.dmem (reg m0 .rsi) (reg m0 .rdx).toNat) :=
    g.keepRO hC.same (by simp only [NativeRustcVm.length_wordsOf]; omega)
      (NativeRustcVm.wordsAt_of_mapped g.mB)
  have hprogE : progOf st1.data (reg m0 .rsi) (reg m0 .rdx) = progOf m0 (reg m0 .rsi) (reg m0 .rdx) := by
    unfold progOf
    have := NativeRustcVm.wordsOf_of_wordsAt hprog
    rw [NativeRustcVm.length_wordsOf] at this
    rw [this]
  have hslice : slice st1.data (off (reg m0 .r8) (bytecodePointOff + 8)) (reg st1.data .r8) = bus.bytecodePoint := by
    unfold slice
    rw [eR8, ← Array.length_toList, NativeRustcVm.ewsOf_of_ewsAt hpt1, Array.toArray_toList]
  -- the precondition
  have hstackDepth : programEvaluateStack ≤ 17552 := by native_decide
  have hsb : (stackBelow st1.data programEvaluateStack).toNat = vsb m0 + (17552 - programEvaluateStack) := by
    rw [← Nat.add_sub_assoc hstackDepth]
    exact hC.sb g (N := programEvaluateStack) (by native_decide)
  have hfo : ∀ o, o < 136 → (off (fb m0) o).toNat = vsb m0 + 17536 + o := fun o ho ↦ g.fo ho
  have hwo : ∀ o, o < 801568 → (off (reg m0 .r8) o).toNat = (reg m0 .r8).toNat + o :=
    fun o ho ↦ g.wo ho
  have hfm : NativeRustcVm.Mapped st1.data.dmem (fb m0) (128 + 8) :=
    Mapped.keeps g.fmapped hC.frame.kept
  have hsz : bus.bytecodePoint.size ≤ 67 := by
    have := Array.length_toList (xs := bus.bytecodePoint); omega
  have h8n : (rspOf st1.data + 8#64).toNat = vsb m0 + 17560 := by
    rw [hC.sp, off_add (fb m0) 16 8]
    exact hfo 24 (by native_decide)
  have hpre : ProgramEvaluatePre st1.data := by
    as_aux_lemma =>
      unfold ProgramEvaluatePre
      have hstack : StackOk st1.data programEvaluateStack :=
        hC.stackOk g (N := programEvaluateStack) (by native_decide)
      refine ⟨hstack, hC.argsOk g (by native_decide), ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        simp only [AreaOk, SliceOk, Readable, OffStack, eRdi, eRsi, eRdx, eRcx, eR8,
          eR9, ea0, lowCount, show NativeRustcVm.Field.scaledBytes = 50688 from rfl,
          show NativeVm.Model.blockLog = 13 from rfl, show programHeader = 5 from rfl,
          show (2 : Nat) ^ 13 = 8192 from rfl, show 24 * (8192 : Nat) = 196608 from rfl]
      · exact g.hdr
      · as_aux_lemma =>
          refine ⟨⟨Mapped.keeps g.mB hC.frame.kept, ?_⟩, ?_⟩ <;>
            simp only [NativeRustcX64.Apart, NativeRustcX64.NoWrap, hsb] <;> omega
      · have hsize : (bytecodePointOff + 8) + 24 * bus.bytecodePoint.size ≤ 801568 := by
          rw [show bytecodePointOff + 8 = 149936 by native_decide]
          omega
        exact ⟨hC.readable g (by native_decide) hsize, hC.offStack g (by native_decide) hsize (by native_decide)⟩
      · exact ⟨hC.readable g (o := workLowOff) (n := 196608) (by native_decide) (by native_decide),
          hC.offStack g (o := workLowOff) (n := 196608) (N := programEvaluateStack) (by native_decide) (by native_decide) (by native_decide)⟩
      · exact ⟨hC.readable g (o := workScaledOff) (n := 50688) (by native_decide) (by native_decide),
          hC.offStack g (o := workScaledOff) (n := 50688) (N := programEvaluateStack) (by native_decide) (by native_decide) (by native_decide)⟩
      · as_aux_lemma =>
          refine ⟨⟨mapped_off hfm (by native_decide), ?_⟩, ?_⟩ <;>
            simp only [NativeRustcX64.Apart, NativeRustcX64.NoWrap, hsb, hfo 48 (by native_decide)] <;> omega
      all_goals
        as_aux_lemma =>
          simp only [NativeRustcX64.Apart, h8n, hfo 48 (by native_decide),
            show bytecodePointOff + 8 = 149936 by native_decide,
            hwo 149936 (by native_decide), workLowOff, workScaledOff,
            hwo 538880 (by native_decide), hwo 735488 (by native_decide)]
          clear * - hwN hwS hbS hwb hbN hF h8 hsz
          omega
  refine call_then hpc1 hpe hpre fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨hout, hch, hsv⟩ := hpost
  rw [eRdi, eRsi, eRdx, eRcx, hprogE, hslice] at hout
  rw [eRdi, eR9, ea0] at hch
  have hR2 : ∀ q, (NativeRustcVm.InRange (off (fb m0) 48) 32 q ∨
      NativeRustcVm.InRange (off (reg m0 .r8) workLowOff) (24 * lowCount) q ∨
      NativeRustcVm.InRange (off (reg m0 .r8) workScaledOff) NativeRustcVm.Field.scaledBytes q ∨
      NativeRustcVm.InRange (stackBelow st1.data programEvaluateStack) programEvaluateStack q) → ChgS m0 80 workLowOff 801568 q := by
    rintro q (hq | hq | hq | hq)
    · exact Or.inl (by have := g.inF (by native_decide) (by native_decide) hq; omega)
    · have hq' := g.inW (o := workLowOff) (n := 196608) (by native_decide) (by native_decide) hq
      have : workLowOff + 196608 ≤ 801568 := by native_decide
      exact Or.inr (by omega)
    · have hq' := g.inW (o := workScaledOff) (n := 50688) (by native_decide) (by native_decide) hq
      have : workLowOff ≤ workScaledOff := by native_decide
      have : workScaledOff + 50688 ≤ 801568 := by native_decide
      exact Or.inr (by omega)
    · exact Or.inl (by have := hC.inS g (by native_decide) hq; omega)
  have hch' : NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem _ := hch
  have h2 : At m0 st2.data 24 := hC.ret g hsv hrsp2 hch' (L := 80) (lo := workLowOff) (hi := 801568)
    (by native_decide) (by native_decide) fun q hq ↦ (hR2 q hq).chg
  have hs2 : NativeRustcVm.SameOutside st.data.dmem st2.data.dmem (ChgS m0 80 workLowOff 801568) :=
    (hs1.trans (hch'.mono hR2)).mono fun _ h ↦ chgS_join (by native_decide) (by native_decide) h
  have hsk2 : NativeRustcVm.SameOutside st.data.dmem st2.data.dmem (Chg m0 80 workLowOff 801568) :=
    hs2.mono fun _ h ↦ h.chg
  have hts2 : TStateAt st2.data.dmem (reg m0 .rdi) a s :=
    g.keepT hts (fun p hp ↦ hsv.2 p (hk1 p hp)) hs2 (by native_decide) (by native_decide)
  have hv' : NativeRustcVm.EWAt st2.data.dmem (off (reg m0 .r8) bytecodeValueOff) bus.bytecodeValue :=
    NativeRustcVm.Layout.EWAt.of_same hv (g.keep hsk2 (n := 24) (by native_decide) (by native_decide)
      (by native_decide)) le_rfl
  rw [walkBytecode_run]
  exact evalResult hp g h2 (hpc2.trans (by rw [Nat.add_assoc, b19_next])) hts2 _ _ hout hv'

end

end NativeRustcVmX64.Top.VerifyExecution
