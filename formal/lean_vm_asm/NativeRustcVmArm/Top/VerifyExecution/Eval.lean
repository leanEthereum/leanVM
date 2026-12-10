module

public import NativeRustcVmArm.Top.VerifyExecution.Keep
public import NativeRustcVmArm.Top.VerifyExecution.EvalBlocks
public import NativeRustcVm.Bus.Rep

/-!
# `verify_execution`: the bytecode's claim

`b20` calls `Program::evaluate` on the bus's bytecode point, with `Work.low` and `Work.scaled` as
scratch and its result at SP + 8. `b21` rejects `None`; `b22` compares both limbs with the
bus's claimed value. This last phase leaves the transcript unchanged.
-/

namespace NativeRustcVmArm.Top.VerifyExecution

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyExecution
open NativeRustcVm (Region WordAt WordsAt EWAt BufEWAt)
open NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.Top (walkBytecode)
open NativeRustcVm.Field (scaledBytes)

public section

/-- The two fields of `BusW` read by the final bytecode check. -/
@[expose] def BytecodeClaimAt (d : DataMem) (w : BitVec 64) (bus : BusResultW) : Prop :=
  BufEWAt d (off w 112192) 67 bus.bytecodePoint.toList ∧ EWAt d (off w 113272) bus.bytecodeValue

/-- The bus result supplies the bytecode point and value. -/
theorem BytecodeClaimAt.of_bus {d : DataMem} {w : BitVec 64} {bus : BusResultW}
    (h : NativeRustcVm.Bus.BusWAt d (off w 4424) bus) : BytecodeClaimAt d w bus := by
  have hp := h.bytecode_point
  have hv := h.bytecode_value
  rw [off_off] at hp hv
  exact ⟨hp, hv⟩

/-- Keeping the point and value's bytes keeps the bytecode claim. -/
theorem BytecodeClaimAt.of_same {d d' : DataMem} {w : BitVec 64} {bus : BusResultW}
    (h : BytecodeClaimAt d w bus) (hs : NativeRustcVm.Layout.Same d d' (off w 112192) 1096) :
    BytecodeClaimAt d' w bus := by
  have hv := hs.sub (o := 1080) (k := 16) (by decide)
  rw [show off w 112192 + 1080#64 = off w 113272 from off_off w 112192 1080] at hv
  exact ⟨NativeRustcVm.Layout.BufEWAt.of_same h.1 hs (by decide),
    NativeRustcVm.Layout.EWAt.of_same h.2 hv le_rfl⟩

private theorem walkBytecode_run (p : NativeVm.Model.Program) (bus : BusResultW) (s : TState) :
    (walkBytecode p bus).run s = (p.evaluate bus.bytecodePoint).bind
      fun c ↦ if c == bus.bytecodeValue then some ((), s) else none := by
  unfold walkBytecode
  cases p.evaluate bus.bytecodePoint with
  | none => rfl
  | some c =>
    cases hc : c == bus.bytecodeValue <;>
      simp only [liftOpt, pure_bind, require, hc, Bool.false_eq_true, ↓reduceIte, Option.bind_some] <;> rfl

private abbrev evalFrame (m0 : MachineData) : BitVec 64 := stackBelow m0 112

private def evalEnv (m0 st : MachineData) : Env :=
  Env.ofMachine st [(evalFrame m0, 112), (m0.regs.X4.toBitVec, 113288)]

variable [Host] {k : Nat} {a : Region} {m0 : MachineData}

private theorem evalFrame_toNat (g : Geo a m0) :
    (evalFrame m0).toNat = m0.regs.SP.toBitVec.toNat - 112 := frame_toNat g

private theorem evalEnv_ok {st : MachineData} (h : At m0 st) (g : Geo a m0) :
    (evalEnv m0 st).WF := by
  have hF := evalFrame_toNat g
  have hs := g.s
  have hsl := m0.regs.SP.toBitVec.isLt
  have hwN := g.wN
  have hwS := g.wS
  refine Env.wf_of ⟨⟨h.frameMapped g, show (evalFrame m0).toNat + 112 ≤ 2 ^ 64 by rw [hF]; omega⟩,
    ⟨h.mapped (Mapped.within (a' := m0.regs.X4.toBitVec) (n' := 113288) g.mW (by omega)
      le_rfl (by omega)), show m0.regs.X4.toBitVec.toNat + 113288 ≤ 2 ^ 64 by omega⟩,
    trivial⟩ (List.pairwise_pair.mpr (show (evalFrame m0).toNat + 112 ≤ m0.regs.X4.toBitVec.toNat ∨
      m0.regs.X4.toBitVec.toNat + 113288 ≤ (evalFrame m0).toNat by rw [hF]; omega))

private theorem evalEnv_match {st : MachineData} (h : At m0 st) (g : Geo a m0)
    {known : List (XReg × Sym)} (hk : AllOf (fun p ↦
      (st.regs.getXReg p.1).toBitVec = p.2.eval (evalEnv m0 st)) known) :
    Match (evalEnv m0 st) (init [(112, true), (113288, false)] (.ptr 0 0) known) st := by
  have hal := g.al
  have hF := evalFrame_toNat g
  exact match_ofMachine ⟨rfl, fun _ ↦ show (evalFrame m0).toNat % 16 = 0 by rw [hF]; omega,
    rfl, fun he ↦ absurd he (by decide), trivial⟩
    (show st.regs.SP.toBitVec = evalFrame m0 + 0#64 by rw [BitVec.add_zero]; exact h.body.sp)
    hk trivial trivial trivial

private theorem evalBlock {st st' : MachineData} (h : At m0 st) (g : Geo a m0) {S S' : SState}
    (hm : Match (evalEnv m0 st) S st) (hm' : Match (evalEnv m0 st) S' st')
    (hk : keepsRegs S S' kept = true) (hmem : S'.mem = []) :
    At m0 st' ∧ st'.dmem = st.dmem := by
  have hwf := evalEnv_ok h g
  have hbody := h.body.block' slotsIn (by have := g.s; omega) hm hm' hwf rfl hk (by
    intro r hr hn
    cases r <;> simp_all [calleeSaved, slots, kept]) (by
    rintro q ⟨w, hw, -⟩
    rw [hmem] at hw
    cases hw)
  simp only [keepsRegs, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hk
  have hreg : ∀ r ∈ kept, st'.regs.getXReg r = st.regs.getXReg r := by
    intro r hr
    obtain ⟨hs, he⟩ := hk.1 r hr
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    exact Match.reg_eq hm hm' hv (he.trans hv)
  exact ⟨⟨hbody, (hreg .X19 (by simp [kept])).trans h.x19, (hreg .X20 (by simp [kept])).trans h.x20,
    (hreg .X21 (by simp [kept])).trans h.x21⟩, hm'.dmem_eq hwf hmem⟩

private theorem cmpEnv_match {st : MachineData} (h : At m0 st) (g : Geo a m0)
    (hx : st.regs.X22.toBitVec = off m0.regs.X4.toBitVec 110592) : Match (evalEnv m0 st) cmpS st :=
  evalEnv_match h g ⟨hx, trivial⟩

private def cmpValue : Sym :=
  .ite ((SBool.cmp .eq .W64 (.load 0 16 8) (.load 1 113272 8)).ite
    (.cmp .eq .W64 (.load 0 24 8) (.load 1 113280 8)) (.lit false)).not (.lit 0) (.lit 1)

private theorem cmpValue_eval {env : Env} (c v : EW)
    (hc0 : env.load 0 16 8 = c.c0.toBitVec) (hc1 : env.load 0 24 8 = c.c1.toBitVec)
    (hv0 : env.load 1 113272 8 = v.c0.toBitVec) (hv1 : env.load 1 113280 8 = v.c1.toBitVec) :
    cmpValue.eval env = (okWord (c == v)).toBitVec := by
  have hcmp : (if c.c0.toBitVec == v.c0.toBitVec then c.c1.toBitVec == v.c1.toBitVec else false) =
      (c == v) := by
    obtain ⟨c0, c1⟩ := c
    obtain ⟨v0, v1⟩ := v
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, UInt64.toBitVec_inj, EW.mk.injEq]
    split <;> simp_all [UInt64.toBitVec_inj]
  simp only [cmpValue, Sym.eval, SBool.eval, CmpOp.apply, low_W64, hc0, hc1, hv0, hv1, hcmp]
  cases c == v <;> rfl

private theorem compareValue (hp : Placed code k) (g : Geo a m0) {st : MachineState}
    (h : At m0 st.data) (hpc : st.pc = Host.addrOf (k + b22Offset))
    (hx : st.data.regs.X22.toBitVec = off m0.regs.X4.toBitVec 110592)
    {s : TState} (hts : TStateAt st.data.dmem m0.regs.X0.toBitVec a s) (c v : EW)
    (hc : EWAt st.data.dmem (off (evalFrame m0) 16) c)
    (hv : EWAt st.data.dmem (off m0.regs.X4.toBitVec 113272) v) :
    Eventually (step1 Host.exe) (Done a m0 (if c == v then some ((), s) else none)) st := by
  have hm := cmpEnv_match h g hx
  refine exec_at (hb22 hp) run_evalCmp (evalEnv_ok h g) hpc hm fun st' hm' hpc' ↦ ?_
  obtain ⟨h', hd⟩ := evalBlock h g hm hm' (by decide) rfl
  obtain ⟨hc0, hc1⟩ := NativeRustcVm.ewAt_iff.mp hc
  obtain ⟨hv0, hv1⟩ := NativeRustcVm.ewAt_iff.mp hv
  rw [show off (evalFrame m0) 16 + 8#64 = off (evalFrame m0) 24 from off_off _ 16 8] at hc1
  rw [show off m0.regs.X4.toBitVec 113272 + 8#64 = off m0.regs.X4.toBitVec 113280
    from off_off _ 113272 8] at hv1
  have hv' : st'.data.regs.X0 = okWord (c == v) := UInt64.toBitVec_inj.mp
    ((hm'.regs .X0 cmpValue rfl).trans (cmpValue_eval c v (load_wordAt hc0) (load_wordAt hc1)
      (load_wordAt hv0) (load_wordAt hv1)))
  refine Eventually.mono (exitRet hp g h' (hpc'.trans (lbl_13 hp)))
    fun u ⟨e1, e2, e3, es⟩ ↦ ⟨e1, ?_, ?_, by rw [e3, hd]; exact h.body.same, es⟩
  · rw [e2, hv']
    cases c == v <;> rfl
  · intro x s' hs'
    split at hs'
    · cases hs'
      rw [e3, hd]
      exact hts
    · cases hs'

private theorem evalResult (hp : Placed code k) (g : Geo a m0) {st : MachineState}
    (h : At m0 st.data) (hpc : st.pc = Host.addrOf (k + b21Offset))
    (hx : st.data.regs.X22.toBitVec = off m0.regs.X4.toBitVec 110592)
    {s : TState} (hts : TStateAt st.data.dmem m0.regs.X0.toBitVec a s) (v : EW) (ev : Option EW)
    (hout : OptEWAt st.data.dmem (off (evalFrame m0) 8) ev)
    (hv : EWAt st.data.dmem (off m0.regs.X4.toBitVec 113272) v) :
    Eventually (step1 Host.exe) (Done a m0 (ev.bind fun c ↦ if c == v then some ((), s) else none)) st := by
  have hm := cmpEnv_match h g hx
  refine exec_at (hb21 hp) run_evalTag (evalEnv_ok h g) hpc hm fun st' hm' hpc' ↦ ?_
  obtain ⟨h', hd⟩ := evalBlock h g hm hm' (by decide) rfl
  have hx' : st'.data.regs.X22.toBitVec = off m0.regs.X4.toBitVec 110592 := hm'.regs .X22 (.ptr 1 110592) rfl
  have htag {w : UInt64} (hw : WordAt st.data.dmem (off (evalFrame m0) 8) w) :
      (SBool.cmp .eq .W64 (.load 0 8 8) (.lit 0)).eval (evalEnv m0 st.data) = (w == 0) := by
    have hl : (evalEnv m0 st.data).load 0 8 8 = w.toBitVec := load_wordAt hw
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hl]
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, ← UInt64.toBitVec_zero, UInt64.toBitVec_inj])
  simp only [PcOk] at hpc'
  cases ev with
  | none =>
    simp only [htag hout, show ((0 : UInt64) == 0) = true from rfl, ↓reduceIte] at hpc'
    exact fail hp g h' (hpc'.trans (lbl_12 hp))
  | some c =>
    obtain ⟨ht, hc⟩ := hout
    simp only [htag ht, show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      Nat.add_assoc, b21_next] at hpc'
    rw [off_off] at hc
    exact compareValue hp g h' hpc' hx' (hd ▸ hts) c v (hd ▸ hc) (hd ▸ hv)

private theorem evalPre (g : Geo a m0) {st : MachineData} (h : At m0 st)
    (e0 : st.regs.X0.toBitVec = off (evalFrame m0) 8)
    (e1 : st.regs.X1 = m0.regs.X1) (e2 : st.regs.X2 = m0.regs.X2)
    (e3 : st.regs.X3.toBitVec = off m0.regs.X4.toBitVec 112200)
    (e4 : st.regs.X4.toNat ≤ 67) (e5 : st.regs.X5.toBitVec = off m0.regs.X4.toBitVec 516896)
    (e6 : st.regs.X6.toBitVec = off m0.regs.X4.toBitVec 779040) : ProgramEvaluatePre st := by
  have hN : programEvaluateStack ≤ 18304 := by decide
  have hp : 112200 + 16 * st.regs.X4.toNat ≤ 113272 := by omega
  have hF := evalFrame_toNat g
  have ho : (off (evalFrame m0) 8).toNat = m0.regs.SP.toBitVec.toNat - 112 + 8 := by
    rw [toNat_addr (by rw [hF]; have := m0.regs.SP.toBitVec.isLt; omega), hF]
  have hap : ∀ {o n : Nat}, o < 801568 → o + n ≤ 801568 →
      NativeRustcVm.Apart (off (evalFrame m0) 8) 24 (off m0.regs.X4.toBitVec o) n := by
    intro o n ho' hn'
    show _ ∨ _
    rw [ho, g.wAddr ho']
    have := g.wS
    have := g.s
    omega
  have hbp : ∀ {o n : Nat}, o < 801568 → o + n ≤ 801568 →
      NativeRustcVm.Apart (off m0.regs.X4.toBitVec o) n m0.regs.X1.toBitVec (8 * m0.regs.X2.toNat) := by
    intro o n ho' hn'
    show _ ∨ _
    rw [g.wAddr ho']
    have := g.bw
    omega
  have hs := g.s
  have hbS := g.bS
  have hsb := h.sb g hN
  unfold ProgramEvaluatePre
  simp only [SliceOk, e0, e1, e2, e3, e5, e6]
  have hsl := m0.regs.SP.toBitVec.isLt
  have hfr : AreaOk st (off (evalFrame m0) 8) 24 programEvaluateStack := by
    refine ⟨⟨Mapped.within (a := evalFrame m0) (h.frameMapped g) ?_ ?_ ?_, ?_⟩, ?_⟩
    · rw [hF]; omega
    · rw [hF, ho]; omega
    · rw [hF, ho]; omega
    · show _ ≤ _; rw [ho]; omega
    · show _ ∨ _; rw [ho, hsb]; omega
  refine ⟨h.stackOk g hN, g.hdr, ⟨⟨h.mapped g.mB, g.bN⟩, ?_⟩,
    ⟨h.readable g (by decide) (by omega), h.offStack g (by decide) (by omega) hN⟩,
    ⟨h.readable g (by decide) (by decide), h.offStack g (by decide) (by decide) hN⟩,
    ⟨h.readable g (by decide) (by decide), h.offStack g (by decide) (by decide) hN⟩,
    hfr, ?_,
    hap (by decide) (by omega), hap (by decide) (by decide), hap (by decide) (by decide),
    hbp (by decide) (by decide), g.apartW (by decide) (by decide) (Or.inr (by omega)),
    g.apartW (by decide) (by decide) (by decide), hbp (by decide) (by decide),
    g.apartW (by decide) (by decide) (Or.inr (by omega))⟩
  · show _ ∨ _; rw [hsb]; omega
  · show _ ∨ _; rw [ho]; omega

private def EvalWrites (m0 st : MachineData) (q : BitVec 64) : Prop :=
  InRange (off (evalFrame m0) 8) 24 q ∨
  InRange (off m0.regs.X4.toBitVec 516896) (16 * lowCount) q ∨
  InRange (off m0.regs.X4.toBitVec 779040) scaledBytes q ∨
  InRange (stackBelow st programEvaluateStack) programEvaluateStack q

private theorem evalWrites_where (g : Geo a m0) {st : MachineData} (h : At m0 st) {q : BitVec 64}
    (hq : EvalWrites m0 st q) :
    (m0.regs.SP.toBitVec.toNat - 18416 ≤ q.toNat ∧ q.toNat < m0.regs.SP.toBitVec.toNat - 112 + 32) ∨
      InRange (off m0.regs.X4.toBitVec 516896) 284672 q := by
  have hs := g.s
  have hF := evalFrame_toNat g
  have hsl := m0.regs.SP.toBitVec.isLt
  have hN : programEvaluateStack ≤ 18304 := by decide
  have hl : 16 * lowCount = 262144 := rfl
  have hc : scaledBytes = 22528 := rfl
  have ha := g.wAddr (o := 516896) (by decide)
  have hn : (off m0.regs.X4.toBitVec 516896).toNat + 284672 ≤ 2 ^ 64 := by
    rw [ha, Nat.add_assoc, show (516896 + 284672 : Nat) = 801568 from rfl]
    exact g.wN
  have hwide := (inRange_nat (p := q) hn).mpr
  rcases hq with hq | hq | hq | hq
  · have ho : (off (evalFrame m0) 8).toNat = m0.regs.SP.toBitVec.toNat - 112 + 8 := by
      rw [toNat_addr (by rw [hF]; omega), hF]
    have hr := (inRange_nat (by rw [ho]; omega)).mp hq
    rw [ho] at hr
    exact Or.inl (by clear * - hs hr; omega)
  · have hr := g.inW (by decide) (by decide) hq
    rw [hl] at hr
    exact Or.inr (hwide (by rw [ha]; clear * - hr; omega))
  · have hr := g.inW (by decide) (by decide) hq
    rw [hc] at hr
    exact Or.inr (hwide (by rw [ha]; clear * - hr; omega))
  · have hr := h.inStk g hN hq
    exact Or.inl (by clear * - hs hN hr; omega)

/-- From `b20`, evaluate the bytecode at the bus's point and return its claim's verdict. -/
theorem callEval (hp : Placed code k)
    (hpe : Spec (Labels.label NativeRustcVmArm.Vm.ProgramEvaluate.entryLabel) ProgramEvaluatePre
      ProgramEvaluatePost)
    (g : Geo a m0) {st : MachineState} (h : At m0 st.data)
    (hpc : st.pc = Host.addrOf (k + b20Offset)) (h24 : st.data.regs.X24 = 779040)
    {s : TState} (hts : TStateAt st.data.dmem m0.regs.X0.toBitVec a s)
    {bus : BusResultW} (hbus : BytecodeClaimAt st.data.dmem m0.regs.X4.toBitVec bus) :
    Eventually (step1 Host.exe)
      (Done a m0 ((walkBytecode (progOf m0 m0.regs.X1 m0.regs.X2) bus).run s)) st := by
  obtain ⟨⟨hbound, hlen, hpt⟩, hv⟩ := hbus
  rw [show off m0.regs.X4.toBitVec 112192 + 8#64 = off m0.regs.X4.toBitVec 112200
    from off_off _ 112192 8] at hpt
  have hm : Match (evalEnv m0 st.data) evalS st.data :=
    evalEnv_match h g ⟨by
      show st.data.regs.X20.toBitVec = m0.regs.X4.toBitVec + 0#64
      rw [h.x20, BitVec.add_zero], trivial⟩
  refine exec_at (hb20 hp) run_evalCall (evalEnv_ok h g) hpc hm fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨h1, hd1⟩ := evalBlock h g hm hm1 (by decide) rfl
  have hsz : bus.bytecodePoint.size ≤ 67 := by simpa only [Array.length_toList] using hbound
  have hdCount : bus.bytecodePoint.toList.length.toUInt64.toNat = bus.bytecodePoint.size := by
    simp only [Array.length_toList, Nat.toUInt64_eq, UInt64.toNat_ofNat']
    omega
  have hld : (evalEnv m0 st.data).load 1 112192 8 = bus.bytecodePoint.toList.length.toUInt64.toBitVec :=
    load_wordAt hlen
  let valid := SBool.cmp .ult .W64 (.load 1 112192 8) (.lit 68)
  have hvalid : valid.eval (evalEnv m0 st.data) = true := by
    simp only [valid, SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq,
      hld, UInt64.toNat_toBitVec, hdCount]
    exact Nat.lt_of_le_of_lt hsz (by decide)
  have hi {x y : Sym} : (Sym.ite valid x y).eval (evalEnv m0 st.data) = x.eval (evalEnv m0 st.data) := by
    simp only [Sym.eval, hvalid, ↓reduceIte]
  have e0 : st1.data.regs.X0.toBitVec = off (evalFrame m0) 8 := hm1.regs .X0 (.ptr 0 8) rfl
  have e1 : st1.data.regs.X1 = m0.regs.X1 :=
    (UInt64.toBitVec_inj.mp (hm1.regs .X1 (.reg .X21) rfl)).trans h.x21
  have e2 : st1.data.regs.X2 = m0.regs.X2 :=
    (UInt64.toBitVec_inj.mp (hm1.regs .X2 (.reg .X19) rfl)).trans h.x19
  have e3 : st1.data.regs.X3.toBitVec = off m0.regs.X4.toBitVec 112200 :=
    (hm1.regs .X3 (.ite valid (.ptr 1 112200) (.lit 8)) rfl).trans (hi.trans rfl)
  have e4 : st1.data.regs.X4.toNat = bus.bytecodePoint.size := by
    have hr : st1.data.regs.X4.toBitVec = bus.bytecodePoint.toList.length.toUInt64.toBitVec :=
      (hm1.regs .X4 (.ite valid (.load 1 112192 8) (.lit 0)) rfl).trans (hi.trans hld)
    rw [← UInt64.toNat_toBitVec, hr, UInt64.toNat_toBitVec, hdCount]
  have e5 : st1.data.regs.X5.toBitVec = off m0.regs.X4.toBitVec 516896 := hm1.regs .X5 (.ptr 1 516896) rfl
  have e6 : st1.data.regs.X6.toBitVec = off m0.regs.X4.toBitVec 779040 := by
    have hr : st1.data.regs.X6.toBitVec =
        (Sym.bin .add .W64 (.ptr 1 0) (.reg .X24)).eval (evalEnv m0 st.data) :=
      hm1.regs .X6 (.bin .add .W64 (.ptr 1 0) (.reg .X24)) rfl
    rw [hr]
    simp only [Sym.eval, BinOp.apply, ext_W64, low_W64]
    show (m0.regs.X4.toBitVec + 0#64) + st.data.regs.X24.toBitVec = _
    rw [h24, BitVec.add_zero]; rfl
  have e22 : st1.data.regs.X22.toBitVec = off m0.regs.X4.toBitVec 110592 := hm1.regs .X22 (.ptr 1 110592) rfl
  have hprog : progOf st1.data m0.regs.X1 m0.regs.X2 = progOf m0 m0.regs.X1 m0.regs.X2 := by
    have hw := h1.bc g (NativeRustcVm.length_wordsOf ..) (wordsAt_wordsOf g.mB)
    have he := NativeRustcVm.wordsOf_of_wordsAt hw
    rw [NativeRustcVm.length_wordsOf] at he
    unfold progOf
    rw [he]
  have hslice : slice st1.data st1.data.regs.X3 st1.data.regs.X4 = bus.bytecodePoint := by
    unfold slice
    rw [hd1, e3, e4, ← Array.length_toList, NativeRustcVm.ewsOf_of_ewsAt hpt, Array.toArray_toList]
  rw [walkBytecode_run]
  refine call_then hpc1 hpe (evalPre g h1 e0 e1 e2 e3 (e4.trans_le hsz) e5 e6) fun st2 hpc2 hpost ↦ ?_
  obtain ⟨hout, hch, hsv⟩ := hpost
  rw [e0, e1, e2, hprog, hslice] at hout
  have hch' : SameOutside st1.data.dmem st2.data.dmem (EvalWrites m0 st1.data) := by
    change SameOutside st1.data.dmem st2.data.dmem (fun q ↦ EvalWrites m0 st1.data q)
    simpa only [EvalWrites, e0, e5, e6] using hch
  have hwhere := fun q (hq : EvalWrites m0 st1.data q) ↦ evalWrites_where g h1 hq
  have h2 : At m0 st2.data := h1.call g hch' hsv fun q hq ↦ by
    rcases hwhere q hq with hs | hw
    · have hS := g.s
      refine ⟨⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩, Or.inl hs.2⟩
      show InRange (stackBelow m0 verifyExecutionStack) verifyExecutionStack q
      rw [verifyExecutionStack_eq, stackBelow, inRange_below hS]
      exact ⟨hs.1, by omega⟩
    · exact wr_w g (by decide) (by decide) hw
  have hts2 := (hd1 ▸ hts : TStateAt st1.data.dmem m0.regs.X0.toBitVec a s).frame hsv.2.2 (fun q hq ↦ by
    rcases hwhere q hq with hs | hw
    · have hS := g.s
      have htS := g.tS
      have haS := g.aS
      refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
      · have := (inRange_nat g.tN).mp hi; omega
      · have := (inRange_nat g.aN).mp hi; omega
    · exact g.notTA_w (by decide) (by decide) hw) hch'
  have hv2 := NativeRustcVm.Layout.EWAt.of_same (hd1 ▸ hv) (g.sameW hch' (by decide) (by decide) (fun q hq ↦ by
    rcases hwhere q hq with hs | hw
    · have := g.wS
      have := g.s
      omega
    · have := g.inW (by decide) (by decide) hw
      omega)) (n := 16) le_rfl
  have hpc2' : st2.pc = Host.addrOf (k + b21Offset) := hpc2.trans (by rw [Nat.add_assoc, b20_next])
  have h22 : st2.data.regs.X22.toBitVec = off m0.regs.X4.toBitVec 110592 := by
    rw [show st2.data.regs.X22 = st1.data.regs.X22 from hsv.1 .X22 rfl]
    exact e22
  exact evalResult hp g h2 hpc2' h22 hts2 bus.bytecodeValue _ hout hv2

end
end NativeRustcVmArm.Top.VerifyExecution
