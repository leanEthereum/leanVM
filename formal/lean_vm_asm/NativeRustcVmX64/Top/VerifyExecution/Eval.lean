module

public import NativeRustcVmX64.Top.VerifyExecution.Flow
public import NativeRustcVmX64.Spec.Program
public import NativeRustcVmX64.Bus.Common

/-!
# `verify_execution`: the bytecode's claim (x86-64)

`b20` calls `Program::evaluate` on the program (R15, the count at the frame's offset `32`), the
bus's bytecode point (its count below `68`, `ptSym`), `Work.low` and `Work.scaled` (the stack
argument), into the frame's offset `40`; `b21` returns `0` when it returned `None`; `b22` compares
the value with the bus's claimed one (`sete`), and the epilogue returns it (`callEval`): the
walk's phase 8 (`walkBytecode`).
-/

namespace NativeRustcVmX64.Top.VerifyExecution

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyExecution NativeRustcVmX64.Transcript
open NativeRustcVmX64.Top NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.Top (walkBytecode)
open NativeRustcVm (Region)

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

/-- `b22`'s AL: `1` exactly when the value is the claimed one. -/
theorem sete_value (old : BitVec 64) (c v : EW) :
    (BinOp.merge.apply .W8 old
      (if CmpOp.eq.apply .W64 (BinOp.or.apply .W64 (BinOp.xor.apply .W64 v.c1.toBitVec
          c.c1.toBitVec) (BinOp.xor.apply .W64 c.c0.toBitVec v.c0.toBitVec))
          (BitVec.ofNat 64 0) = true then BitVec.ofNat 64 1
        else BitVec.ofNat 64 0)).toNat % 256 = (okWord (c == v)).toNat := by
  rw [NativeRustcVmX64.Bus.merge8_toNat]
  have key : CmpOp.eq.apply .W64 (BinOp.or.apply .W64 (BinOp.xor.apply .W64 v.c1.toBitVec
      c.c1.toBitVec) (BinOp.xor.apply .W64 c.c0.toBitVec v.c0.toBitVec)) (BitVec.ofNat 64 0) =
      (c == v) := by
    obtain ⟨c0, c1⟩ := c
    obtain ⟨v0, v1⟩ := v
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64]
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff, EW.mk.injEq,
      UInt64.toBitVec_inj, UInt64.toBitVec_inj]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  rw [key]
  cases c == v
  · show (BitVec.ofNat 64 0).toNat % 256 = (okWord false).toNat
    simp [okWord]
  · show (BitVec.ofNat 64 1).toNat % 256 = (okWord true).toNat
    simp [okWord]

variable [Host] {k : Nat}

private theorem compareValue (hp : Placed code k) {a : Region} {m0 : MachineData} (g : Geo a m0)
    {st : MachineState} (h : At m0 st.data) (hpc : st.pc = Host.addrOf (k + b22Offset))
    {s : TState} (hts : TStateAt st.data.dmem (reg m0 .rdi) a s) (c v : EW)
    (hv0 : NativeRustcVm.WordAt st.data.dmem (off (reg m0 .r8) 113272) v.c0)
    (hv1 : NativeRustcVm.WordAt st.data.dmem (off (reg m0 .r8) 113280) v.c1)
    (hc0 : NativeRustcVm.WordAt st.data.dmem (off (fb m0) 48) c.c0)
    (hc1 : NativeRustcVm.WordAt st.data.dmem (off (fb m0) 56) c.c1) :
    Eventually (step1 Host.exe) (Done a m0 (if c == v then some ((), s) else none)) st := by
  obtain ⟨hwf, hm⟩ := h.envW g (ret := 0)
  refine exec_at (infix_of b22_in_code (by simp [b22]) hp) exit_b22 hwf nofun hpc hm
    fun st' hm' hpc' ↦ ?_
  obtain ⟨hmid, hmem, hrax⟩ := ok_b22
  have hf : Frame m0 112 slots 8 st'.data := Frame.of_block h.frame hwf hm' hmid slots_le
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
  simp only [PcOk] at hpc'
  refine Eventually.mono (exit24 hp g (hpc'.trans (lbl_13 hp)) hf)
    fun u ⟨e1, e2, e3, e4, e5⟩ ↦ ⟨e1, e2, ?_, ?_, by rw [e4, hd]; exact h.same, e5⟩
  · unfold OkAl boolRet
    rw [e3, show reg st'.data .rax = _ from hm'.regs .rax _ hrax]
    have l0 := wload (ret := 0) hv0
    have l1 := wload (ret := 0) hv1
    have l2 := fload (rest := [(reg m0 .r8, 801568)]) (ret := 0) hc0
    have l3 := fload (rest := [(reg m0 .r8, 801568)]) (ret := 0) hc1
    simp only [raxSym, diffSym, Sym.eval, SBool.eval, l0, l1, l2, l3]
    rw [sete_value]
    cases c == v <;> rfl
  · intro x s' hx
    split at hx
    · cases hx
      rw [e4, hd]
      exact hts
    · cases hx

private theorem evalResult (hp : Placed code k) {a : Region} {m0 : MachineData} (g : Geo a m0)
    {st : MachineState} (h : At m0 st.data) (hpc : st.pc = Host.addrOf (k + b21Offset))
    {s : TState} (hts : TStateAt st.data.dmem (reg m0 .rdi) a s) (v : EW) (ev : Option EW)
    (hout : OptEWAt st.data.dmem (off (fb m0) 40) ev)
    (hv0 : NativeRustcVm.WordAt st.data.dmem (off (reg m0 .r8) 113272) v.c0)
    (hv1 : NativeRustcVm.WordAt st.data.dmem (off (reg m0 .r8) 113280) v.c1) :
    Eventually (step1 Host.exe) (Done a m0 (ev.bind fun c ↦ if c == v then some ((), s) else none))
      st := by
  obtain ⟨hwf, hm⟩ := h.env g (ret := 0)
  refine exec_at (infix_of b21_in_code (by simp [b21]) hp) exit_b21 hwf nofun hpc hm
    fun st' hm' hpc' ↦ ?_
  obtain ⟨h', hd, -⟩ := h.block g hm' ok_b21
  simp only [PcOk] at hpc'
  have htag : ∀ w : UInt64, (w = 0 ∨ w = 1) →
      NativeRustcVm.WordAt st.data.dmem (off (fb m0) 40) w →
      (SBool.cmp .eq .W32 (.load 0 40 4) (.lit 1)).not.eval
        (frameEnv m0 st.data 112 [] (fun _ ↦ 0) 0) = !(w == 1) := fun w hw hwa ↦ by
    simp only [SBool.eval, Sym.eval]
    rw [load4_of_tag hw hwa]
    rcases hw with rfl | rfl <;> simp [CmpOp.apply, low]
  cases ev with
  | none =>
    rw [htag 0 (Or.inl rfl) hout] at hpc'
    exact fail hp g h' (hpc'.trans (lbl_12 hp))
  | some c =>
    obtain ⟨ht1, hc⟩ := hout
    rw [htag 1 (Or.inr rfl) ht1] at hpc'
    rw [off_off, ewAt_iff, off_off] at hc
    obtain ⟨hc0, hc1⟩ := hc
    have hnext : st'.pc = Host.addrOf (k + b22Offset) := by
      simpa only [show (!(1 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        Nat.add_assoc, b21_next] using hpc'
    exact compareValue hp g h' hnext
      (by rw [hd]; exact hts) c v (by rw [hd]; exact hv0) (by rw [hd]; exact hv1)
      (by rw [hd]; exact hc0) (by rw [hd]; exact hc1)

/-- The two fields of `BusW` read by the final bytecode check. -/
@[expose] def BytecodeClaimAt (d : DataMem) (w : BitVec 64) (bus : BusResultW) : Prop :=
  NativeRustcVm.BufEWAt d (off w 112192) 67 bus.bytecodePoint.toList ∧
    NativeRustcVm.EWAt d (off w 113272) bus.bytecodeValue

omit [Host] in
theorem BytecodeClaimAt.of_bus {d : DataMem} {w : BitVec 64} {bus : BusResultW}
    (h : NativeRustcVm.Bus.BusWAt d (off w 4424) bus) : BytecodeClaimAt d w bus := by
  have hp := h.bytecode_point
  have hv := h.bytecode_value
  rw [off_off] at hp hv
  exact ⟨hp, hv⟩

omit [Host] in
theorem BytecodeClaimAt.of_same {d d' : DataMem} {w : BitVec 64} {bus : BusResultW}
    (h : BytecodeClaimAt d w bus) (hs : NativeRustcVm.Layout.Same d d' (off w 112192) 1096) :
    BytecodeClaimAt d' w bus := by
  have hv := hs.sub (o := 1080) (k := 16) (by decide)
  rw [show off w 112192 + 1080#64 = off w 113272 from off_off _ _ _] at hv
  exact ⟨NativeRustcVm.Layout.BufEWAt.of_same h.1 hs (by decide),
    NativeRustcVm.Layout.EWAt.of_same h.2 hv le_rfl⟩

/-- **The bytecode's claim**, from `b20`: the function returns phase 8's result. -/
theorem callEval (hp : Placed code k)
    (hpe : Spec (Labels.label NativeRustcVmX64.Vm.ProgramEvaluate.entryLabel) ProgramEvaluatePre
      ProgramEvaluatePost)
    {a : Region} {m0 : MachineData} (g : Geo a m0) {st : MachineState} (h : At m0 st.data)
    (hpc : st.pc = Host.addrOf (k + b20Offset))
    (hn : NativeRustcVm.WordAt st.data.dmem (off (fb m0) 32) (UInt64.ofBitVec (reg m0 .rdx)))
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
  have hN : programEvaluateStack = 496 := rfl
  -- the bus's bytecode point and claimed value
  obtain ⟨⟨hpl', hpw', hpe2⟩, hv⟩ := hbus
  rw [show off (reg m0 .r8) 112192 + 8#64 = off (reg m0 .r8) 112200 from off_off _ _ _] at hpe2
  rw [ewAt_iff, off_off] at hv
  obtain ⟨hv0, hv1⟩ := hv
  refine callBlock hp g h b20_in_code (by simp [b20]) exit_b20 ok_b20.1 (by decide) hpc
    fun st1 hm1 hC hk1 hs1 hpc1 ↦ ?_
  obtain ⟨-, hw8, hrdi, hrsi, hrdx, hrcx, hr8, hr9⟩ := ok_b20
  have hsp : rspOf st1.data = fb m0 := hC.sp
  -- the registers and the argument word
  have hcnd : (SBool.cmp .ult .W64 (.load 1 112192 8) (.lit 68)).eval
      (wenv m0 st.data (Host.addrOf (k + b20Offset + b20.length)).toBitVec) = true := by
    simp only [SBool.eval, Sym.eval]
    rw [wload hpw']
    have hb : Width.W64.bits = 64 := rfl
    simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
      UInt64.toNat_toBitVec, Nat.toUInt64_eq, UInt64.toNat_ofNat', hb]
    omega
  have hite : ∀ x y : Sym, (Sym.ite (.cmp .ult .W64 (.load 1 112192 8) (.lit 68)) x y).eval
      (wenv m0 st.data (Host.addrOf (k + b20Offset + b20.length)).toBitVec) =
      x.eval (wenv m0 st.data (Host.addrOf (k + b20Offset + b20.length)).toBitVec) :=
    fun x y ↦ by show (if _ then _ else _) = _; simp only [hcnd, ↓reduceIte]
  have eRdi : reg st1.data .rdi = off (fb m0) 40 := (hm1.regs .rdi _ hrdi).trans (eval_ptr0 40)
  have eRsi : reg st1.data .rsi = reg m0 .rsi := (hm1.regs .rsi _ hrsi).trans h.r15
  have eRdx : reg st1.data .rdx = reg m0 .rdx := (hm1.regs .rdx _ hrdx).trans (fload hn)
  have eRcx : reg st1.data .rcx = off (reg m0 .r8) 112200 :=
    (hm1.regs .rcx _ hrcx).trans ((hite _ _).trans (wptr 112200))
  have eR8 : (reg st1.data .r8).toNat = bus.bytecodePoint.size := by
    rw [show reg st1.data .r8 = _ from (hm1.regs .r8 _ hr8).trans ((hite _ _).trans (wload hpw'))]
    have := Array.length_toList (xs := bus.bytecodePoint)
    simp only [UInt64.toNat_toBitVec, Nat.toUInt64_eq, UInt64.toNat_ofNat', Array.length_toList]
    omega
  have eR9 : reg st1.data .r9 = off (reg m0 .r8) 516896 := (hm1.regs .r9 _ hr9).trans (wptr _)
  have ea0 : stackArg st1.data 0 = off (reg m0 .r8) 779040 :=
    (hC.stackArg_written hm1 (by decide) hw8).trans (wptr 779040)
  -- what the block kept
  have hsk : NativeRustcVm.SameOutside st.data.dmem st1.data.dmem (Chg m0 16 0 0) :=
    hs1.mono fun _ h ↦ h.chg
  have hpt1 : NativeRustcVm.EWsAt st1.data.dmem (off (reg m0 .r8) 112200)
      bus.bytecodePoint.toList :=
    NativeRustcVm.Tables.EWsAt.of_same hpe2 (g.keep hsk (n := 1072) (by omega) (by omega)
      (by omega)) (by omega)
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
  have hslice : slice st1.data (off (reg m0 .r8) 112200) (reg st1.data .r8) = bus.bytecodePoint := by
    unfold slice
    rw [eR8, ← Array.length_toList, NativeRustcVm.ewsOf_of_ewsAt hpt1, Array.toArray_toList]
  -- the precondition
  have hsb : (stackBelow st1.data 496).toNat = vsb m0 + 17328 := by
    have := hC.sb g (N := 496) (by decide); omega
  have hfo : ∀ o, o < 120 → (off (fb m0) o).toNat = vsb m0 + 17824 + o := fun o ho ↦ g.fo ho
  have hwo : ∀ o, o < 801568 → (off (reg m0 .r8) o).toNat = (reg m0 .r8).toNat + o :=
    fun o ho ↦ g.wo ho
  have hfm : NativeRustcVm.Mapped st1.data.dmem (fb m0) (112 + 8) :=
    Mapped.keeps g.fmapped hC.frame.kept
  have hsz : bus.bytecodePoint.size ≤ 67 := by
    have := Array.length_toList (xs := bus.bytecodePoint); omega
  have h8n : (fb m0 + 8#64).toNat = vsb m0 + 17832 := hfo 8 (by decide)
  have hpre : ProgramEvaluatePre st1.data := by
    as_aux_lemma =>
      unfold ProgramEvaluatePre
      have hstack : StackOk st1.data programEvaluateStack := by
        rw [hN]
        exact hC.stackOk g (N := 496) (by decide)
      refine ⟨hstack, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        simp only [AreaOk, SliceOk, Readable, OffStack, ArgsOk, eRdi, eRsi, eRdx, eRcx, eR8,
          eR9, ea0, hN, hsp, lowCount, show NativeRustcVm.Field.scaledBytes = 22528 from rfl,
          show NativeVm.Model.blockLog = 14 from rfl, show programHeader = 5 from rfl,
          show (2 : Nat) ^ 14 = 16384 from rfl, show 16 * (16384 : Nat) = 262144 from rfl]
      · as_aux_lemma =>
          refine ⟨mapped_off hfm (by decide), ?_⟩
          rw [hF]
          clear * - h8
          omega
      · exact g.hdr
      · as_aux_lemma =>
          refine ⟨⟨Mapped.keeps g.mB hC.frame.kept, ?_⟩, ?_⟩ <;>
            simp only [NativeRustcX64.Apart, NativeRustcX64.NoWrap, hsb] <;> omega
      · have hsize : 112200 + 16 * bus.bytecodePoint.size ≤ 801568 := by
          clear * - hsz
          omega
        exact ⟨hC.readable g (by decide) hsize, hC.offStack g (by decide) hsize (by decide)⟩
      · exact ⟨hC.readable g (o := 516896) (n := 262144) (by decide) (by decide),
          hC.offStack g (o := 516896) (n := 262144) (N := 496) (by decide) (by decide) (by decide)⟩
      · exact ⟨hC.readable g (o := 779040) (n := 22528) (by decide) (by decide),
          hC.offStack g (o := 779040) (n := 22528) (N := 496) (by decide) (by decide) (by decide)⟩
      · as_aux_lemma =>
          refine ⟨⟨mapped_off hfm (by decide), ?_⟩, ?_⟩ <;>
            simp only [NativeRustcX64.Apart, NativeRustcX64.NoWrap, hsb, hfo 40 (by decide)] <;> omega
      all_goals
        as_aux_lemma =>
          simp only [NativeRustcX64.Apart, h8n, hfo 40 (by decide),
            hwo 112200 (by decide), hwo 516896 (by decide), hwo 779040 (by decide)]
          clear * - hwN hwS hbS hwb hbN hF h8 hsz
          omega
  refine call_then hpc1 hpe hpre fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨hout, hch, hsv⟩ := hpost
  rw [eRdi, eRsi, eRdx, eRcx, hprogE, hslice] at hout
  rw [eRdi, eR9, ea0, hN] at hch
  have hR2 : ∀ q, (NativeRustcVm.InRange (off (fb m0) 40) 24 q ∨
      NativeRustcVm.InRange (off (reg m0 .r8) 516896) (16 * lowCount) q ∨
      NativeRustcVm.InRange (off (reg m0 .r8) 779040) NativeRustcVm.Field.scaledBytes q ∨
      NativeRustcVm.InRange (stackBelow st1.data 496) 496 q) → ChgS m0 64 516896 801568 q := by
    rintro q (hq | hq | hq | hq)
    · exact Or.inl (by have := g.inF (by decide) (by decide) hq; omega)
    · exact Or.inr (by have := g.inW (o := 516896) (n := 262144) (hq := hq); omega)
    · exact Or.inr (by have := g.inW (o := 779040) (n := 22528) (hq := hq); omega)
    · exact Or.inl (by have := hC.inS g (by decide) hq; omega)
  have hch' : NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem _ := hch
  have h2 : At m0 st2.data := hC.ret g hsv hrsp2 hch' (L := 64) (lo := 516896) (hi := 801568)
    (by decide) (by decide) fun q hq ↦ (hR2 q hq).chg
  have hs2 : NativeRustcVm.SameOutside st.data.dmem st2.data.dmem (ChgS m0 64 516896 801568) :=
    (hs1.trans (hch'.mono hR2)).mono fun _ h ↦ chgS_join (by decide) (by decide) h
  have hsk2 : NativeRustcVm.SameOutside st.data.dmem st2.data.dmem (Chg m0 64 516896 801568) :=
    hs2.mono fun _ h ↦ h.chg
  have hts2 : TStateAt st2.data.dmem (reg m0 .rdi) a s :=
    g.keepT hts (fun p hp ↦ hsv.2 p (hk1 p hp)) hs2 (by decide) (by decide)
  have hv0' : NativeRustcVm.WordAt st2.data.dmem (off (reg m0 .r8) 113272) bus.bytecodeValue.c0 :=
    NativeRustcVm.Layout.WordAt.of_same hv0 (g.keep hsk2 (n := 8) (by decide) (by decide)
      (by decide)) le_rfl
  have hv1' : NativeRustcVm.WordAt st2.data.dmem (off (reg m0 .r8) 113280) bus.bytecodeValue.c1 :=
    NativeRustcVm.Layout.WordAt.of_same hv1 (g.keep hsk2 (n := 8) (by decide) (by decide)
      (by decide)) le_rfl
  rw [walkBytecode_run]
  exact evalResult hp g h2 (hpc2.trans (by rw [Nat.add_assoc, b20_next])) hts2 _ _ hout hv0' hv1'

end

end NativeRustcVmX64.Top.VerifyExecution
