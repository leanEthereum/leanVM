module

public import NativeRustcVmArm.Top.VerifyExecution.Keep
public import NativeRustcVmArm.Top.VerifyExecution.EvalBlocks
public import NativeRustcVm.Bus.Rep
import NativeRustcVm.Top.Work

/-!
# `verify_execution`: the bytecode's claim

`b17` calls `Program::evaluate` on the bus's bytecode point, with `Work.low` and `Work.scaled` as
scratch and its result at SP + 16. The following blocks reject `None` and compare the three limbs
with the bus's claimed value. This last phase leaves the transcript unchanged.
-/

namespace NativeRustcVmArm.Top.VerifyExecution

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyExecution
open NativeRustcVm (Region WordAt WordsAt EWAt BufEWAt)
open NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.Top (walkBytecode workAreaBytes workBusOff workLowOff workScaledOff)
open NativeRustcVm.Field (scaledBytes)
open NativeRustcVm.Bus (busBytecodePointOff busBytecodeValueOff)

public section

/-- The two fields of `BusW` read by the final bytecode check. -/
@[expose] def BytecodeClaimAt (d : DataMem) (w : BitVec 64) (bus : BusResultW) : Prop :=
  BufEWAt d (off w lit% (workBusOff + busBytecodePointOff)) 67 bus.bytecodePoint.toList ∧ EWAt d (off w lit% (workBusOff + busBytecodeValueOff)) bus.bytecodeValue

/-- The bus result supplies the bytecode point and value. -/
theorem BytecodeClaimAt.of_bus {d : DataMem} {w : BitVec 64} {bus : BusResultW}
    (h : NativeRustcVm.Bus.BusWAt d (off w lit% workBusOff) bus) : BytecodeClaimAt d w bus := by
  have hp := h.bytecode_point
  have hv := h.bytecode_value
  rw [NativeRustcVm.Bus.busBytecodePointOff_eq, off_off] at hp
  rw [NativeRustcVm.Bus.busBytecodeValueOff_eq, off_off] at hv
  exact ⟨hp, hv⟩

/-- Keeping the point and value's bytes keeps the bytecode claim. -/
theorem BytecodeClaimAt.of_same {d d' : DataMem} {w : BitVec 64} {bus : BusResultW}
    (h : BytecodeClaimAt d w bus) (hs : NativeRustcVm.Layout.Same d d' (off w lit% (workBusOff + busBytecodePointOff)) 1640) :
    BytecodeClaimAt d' w bus := by
  have hv := hs.sub (o := 1616) (k := 24) (by decide)
  rw [show off w lit% (workBusOff + busBytecodePointOff) + 1616#64 = off w lit% (workBusOff + busBytecodeValueOff) from off_off w lit% (workBusOff + busBytecodePointOff) 1616] at hv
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

private abbrev evalFrame (m0 : MachineData) : BitVec 64 := stackBelow m0 144

private def evalEnv (m0 st : MachineData) : Env :=
  Env.ofMachine st [(evalFrame m0, 144), (m0.regs.X4.toBitVec, 400544)]

variable [Host] {k : Nat} {a : Region} {m0 : MachineData}

private theorem evalFrame_toNat (g : Geo a m0) :
    (evalFrame m0).toNat = m0.regs.SP.toBitVec.toNat - 144 := frame_toNat g

private theorem evalEnv_ok {st : MachineData} (h : At m0 st) (g : Geo a m0) :
    (evalEnv m0 st).WF := by
  have hF := evalFrame_toNat g
  have hs := g.s
  have hsl := m0.regs.SP.toBitVec.isLt
  have hwN := g.wN
  have hwS := g.wS
  refine Env.wf_of ⟨⟨h.frameMapped g, show (evalFrame m0).toNat + 144 ≤ 2 ^ 64 by rw [hF]; omega⟩,
    ⟨h.mapped (Mapped.within (a' := m0.regs.X4.toBitVec) (n' := 400544) g.mW (by omega)
      le_rfl (by omega)), show m0.regs.X4.toBitVec.toNat + 400544 ≤ 2 ^ 64 by omega⟩,
    trivial⟩ (List.pairwise_pair.mpr (show (evalFrame m0).toNat + 144 ≤ m0.regs.X4.toBitVec.toNat ∨
      m0.regs.X4.toBitVec.toNat + 400544 ≤ (evalFrame m0).toNat by rw [hF]; omega))

private theorem evalEnv_match {st : MachineData} (h : At m0 st) (g : Geo a m0)
    {known : List (XReg × Sym)} (hk : AllOf (fun p ↦
      (st.regs.getXReg p.1).toBitVec = p.2.eval (evalEnv m0 st)) known) :
    Match (evalEnv m0 st) (init [(144, true), (400544, false)] (.ptr 0 0) known) st := by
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
    (hx : st.regs.X22.toBitVec = off m0.regs.X4.toBitVec 397312) : Match (evalEnv m0 st) cmpS st :=
  evalEnv_match h g ⟨hx, trivial⟩

private def limbEq (i j : Nat) : SBool :=
  .cmp .eq .W64 (.load 0 i 8) (.load 1 j 8)

private theorem limbEq_eval {st : MachineData} {i j : Nat} {u v : UInt64}
    (hu : WordAt st.dmem (off (evalFrame m0) i) u)
    (hv : WordAt st.dmem (off m0.regs.X4.toBitVec j) v) :
    (limbEq i j).eval (evalEnv m0 st) = (u == v) := by
  have hl : (evalEnv m0 st).load 0 i 8 = u.toBitVec := load_wordAt hu
  have hr : (evalEnv m0 st).load 1 j 8 = v.toBitVec := load_wordAt hv
  simp only [limbEq, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hl, hr]
  exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, UInt64.toBitVec_inj])

omit [Host] in
private theorem ew_beq (c v : EW) :
    (c == v) = ((c.c0 == v.c0) && (c.c1 == v.c1) && (c.c2 == v.c2)) := by
  cases c
  cases v
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, beq_iff_eq, EW.mk.injEq, and_assoc]

private theorem compareValue (hp : Placed code k) (g : Geo a m0) {st : MachineState}
    (h : At m0 st.data) (hpc : st.pc = Host.addrOf (k + b19Offset))
    (hx : st.data.regs.X22.toBitVec = off m0.regs.X4.toBitVec 397312)
    {s : TState} (hts : TStateAt st.data.dmem m0.regs.X0.toBitVec a s) (c v : EW)
    (hc : EWAt st.data.dmem (off (evalFrame m0) 24) c)
    (hv : EWAt st.data.dmem (off m0.regs.X4.toBitVec lit% (workBusOff + busBytecodeValueOff)) v) :
    Eventually (step1 Host.exe) (Done a m0 (if c == v then some ((), s) else none)) st := by
  obtain ⟨hc0, hc1, hc2⟩ := NativeRustcVm.ewAt_iff.mp hc
  obtain ⟨hv0, hv1, hv2⟩ := NativeRustcVm.ewAt_iff.mp hv
  rw [show off (evalFrame m0) 24 + 8#64 = off (evalFrame m0) 32 from off_off _ 24 8] at hc1
  rw [show off (evalFrame m0) 24 + 16#64 = off (evalFrame m0) 40 from off_off _ 24 16] at hc2
  rw [show off m0.regs.X4.toBitVec lit% (workBusOff + busBytecodeValueOff) + 8#64 = off m0.regs.X4.toBitVec 400528
    from off_off _ lit% (workBusOff + busBytecodeValueOff) 8] at hv1
  rw [show off m0.regs.X4.toBitVec lit% (workBusOff + busBytecodeValueOff) + 16#64 = off m0.regs.X4.toBitVec 400536
    from off_off _ lit% (workBusOff + busBytecodeValueOff) 16] at hv2
  rw [ew_beq]
  have hm := cmpEnv_match h g hx
  refine exec_at (hb19 hp) run_cmp0 (evalEnv_ok h g) hpc hm fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨h1, hd1⟩ := evalBlock h g hm hm1 (by decide) rfl
  have hz1 : st1.data.regs.X0 = 0 := UInt64.toBitVec_inj.mp (hm1.regs .X0 (.lit 0) rfl)
  have hx1 : st1.data.regs.X22.toBitVec = off m0.regs.X4.toBitVec 397312 :=
    hm1.regs .X22 (.ptr 1 397312) rfl
  change st1.pc = (if (limbEq 24 lit% (workBusOff + busBytecodeValueOff)).not.eval (evalEnv m0 st.data) then
    Labels.label label_13 else Host.addrOf (k + b19Offset + b19.length)) at hpc1
  rw [show (limbEq 24 lit% (workBusOff + busBytecodeValueOff)).not.eval (evalEnv m0 st.data) = !(c.c0 == v.c0) from
    congrArg Bool.not (limbEq_eval hc0 hv0)] at hpc1
  cases h0 : c.c0 == v.c0 with
  | false =>
    simp only [h0, Bool.not_false, ↓reduceIte] at hpc1
    exact exitNone hp g h1 (hpc1.trans (lbl_13 hp)) hz1
  | true =>
    simp only [h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b19_next] at hpc1
    have hm := cmpEnv_match h1 g hx1
    refine exec_at (hb20 hp) run_cmp1 (evalEnv_ok h1 g) hpc1 hm fun st2 hm2 hpc2 ↦ ?_
    obtain ⟨h2, hd2⟩ := evalBlock h1 g hm hm2 (by decide) rfl
    have hx2 : st2.data.regs.X22.toBitVec = off m0.regs.X4.toBitVec 397312 :=
      hm2.regs .X22 (.ptr 1 397312) rfl
    change st2.pc = (if (limbEq 32 400528).not.eval (evalEnv m0 st1.data) then
      Labels.label label_13 else Host.addrOf (k + b20Offset + b20.length)) at hpc2
    rw [show (limbEq 32 400528).not.eval (evalEnv m0 st1.data) = !(c.c1 == v.c1) from
      congrArg Bool.not (limbEq_eval (hd1 ▸ hc1) (hd1 ▸ hv1))] at hpc2
    cases h1eq : c.c1 == v.c1 with
    | false =>
      simp only [h1eq, Bool.not_false, ↓reduceIte] at hpc2
      have hz2 : st2.data.regs.X0 = 0 :=
        (UInt64.toBitVec_inj.mp (hm2.regs .X0 (.reg .X0) rfl)).trans hz1
      exact exitNone hp g h2 (hpc2.trans (lbl_13 hp)) hz2
    | true =>
      simp only [h1eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b20_next] at hpc2
      have hm := cmpEnv_match h2 g hx2
      refine exec_at (hb21 hp) run_cmp2 (evalEnv_ok h2 g) hpc2 hm fun st3 hm3 hpc3 ↦ ?_
      obtain ⟨h3, hd3⟩ := evalBlock h2 g hm hm3 (by decide) rfl
      have he := limbEq_eval (st := st2.data) (i := 40) (j := 400536)
        (hd2 ▸ hd1 ▸ hc2) (hd2 ▸ hd1 ▸ hv2)
      have hv' : st3.data.regs.X0 = okWord (c.c2 == v.c2) := by
        have hr := hm3.regs .X0 (.ite (limbEq 40 400536).not (.lit 0) (.lit 1)) rfl
        apply UInt64.toBitVec_inj.mp
        refine hr.trans ?_
        simp only [Sym.eval, SBool.eval, he]
        cases c.c2 == v.c2 <;> rfl
      refine Eventually.mono (exitRet hp g h3 (hpc3.trans (lbl_13 hp)))
        fun u ⟨e1, e2, e3, es⟩ ↦ ⟨e1, ?_, ?_, by rw [e3]; exact h3.body.same, es⟩
      · rw [e2, hv']
        cases c.c2 == v.c2 <;> rfl
      · intro x s' hs'
        split at hs'
        · cases hs'
          rw [e3, hd3, hd2, hd1]
          exact hts
        · cases hs'

private theorem evalResult (hp : Placed code k) (g : Geo a m0) {st : MachineState}
    (h : At m0 st.data) (hpc : st.pc = Host.addrOf (k + b18Offset))
    (hx : st.data.regs.X22.toBitVec = off m0.regs.X4.toBitVec 397312)
    {s : TState} (hts : TStateAt st.data.dmem m0.regs.X0.toBitVec a s) (v : EW) (ev : Option EW)
    (hout : OptEWAt st.data.dmem (off (evalFrame m0) 16) ev)
    (hv : EWAt st.data.dmem (off m0.regs.X4.toBitVec lit% (workBusOff + busBytecodeValueOff)) v) :
    Eventually (step1 Host.exe) (Done a m0 (ev.bind fun c ↦ if c == v then some ((), s) else none)) st := by
  have hm := cmpEnv_match h g hx
  refine exec_at (hb18 hp) run_evalTag (evalEnv_ok h g) hpc hm fun st' hm' hpc' ↦ ?_
  obtain ⟨h', hd⟩ := evalBlock h g hm hm' (by decide) rfl
  have hx' : st'.data.regs.X22.toBitVec = off m0.regs.X4.toBitVec 397312 :=
    hm'.regs .X22 (.ptr 1 397312) rfl
  have htag {w : UInt64} (hw : WordAt st.data.dmem (off (evalFrame m0) 16) w) :
      (SBool.cmp .eq .W64 (.load 0 16 8) (.lit 0)).eval (evalEnv m0 st.data) = (w == 0) := by
    have hl : (evalEnv m0 st.data).load 0 16 8 = w.toBitVec := load_wordAt hw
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
      Nat.add_assoc, b18_next] at hpc'
    rw [off_off] at hc
    exact compareValue hp g h' hpc' hx' (hd ▸ hts) c v (hd ▸ hc) (hd ▸ hv)

private theorem evalPre (g : Geo a m0) {st : MachineData} (h : At m0 st)
    (e0 : st.regs.X0.toBitVec = off (evalFrame m0) 16)
    (e1 : st.regs.X1 = m0.regs.X1) (e2 : st.regs.X2 = m0.regs.X2)
    (e3 : st.regs.X3.toBitVec = off m0.regs.X4.toBitVec 398912)
    (e4 : st.regs.X4.toNat ≤ 67) (e5 : st.regs.X5.toBitVec = off m0.regs.X4.toBitVec lit% workLowOff)
    (e6 : st.regs.X6.toBitVec = off m0.regs.X4.toBitVec lit% workScaledOff) : ProgramEvaluatePre st := by
  have hN : programEvaluateStack ≤ 17984 := by decide
  have hp : 398912 + 24 * st.regs.X4.toNat ≤ lit% (workBusOff + busBytecodeValueOff) := by omega
  have hF := evalFrame_toNat g
  have ho : (off (evalFrame m0) 16).toNat = m0.regs.SP.toBitVec.toNat - 144 + 16 := by
    rw [toNat_addr (by rw [hF]; have := m0.regs.SP.toBitVec.isLt; omega), hF]
  have hap : ∀ {o n : Nat}, o < lit% workAreaBytes → o + n ≤ lit% workAreaBytes →
      NativeRustcVm.Apart (off (evalFrame m0) 16) 32 (off m0.regs.X4.toBitVec o) n := by
    intro o n ho' hn'
    show _ ∨ _
    rw [ho, g.wAddr ho']
    have := g.wS
    have := g.s
    omega
  have hbp : ∀ {o n : Nat}, o < lit% workAreaBytes → o + n ≤ lit% workAreaBytes →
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
  have hfr : AreaOk st (off (evalFrame m0) 16) 32 programEvaluateStack := by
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
  InRange (off (evalFrame m0) 16) 32 q ∨
  InRange (off m0.regs.X4.toBitVec lit% workLowOff) (24 * lowCount) q ∨
  InRange (off m0.regs.X4.toBitVec lit% workScaledOff) scaledBytes q ∨
  InRange (stackBelow st programEvaluateStack) programEvaluateStack q

private theorem evalWrites_where (g : Geo a m0) {st : MachineData} (h : At m0 st) {q : BitVec 64}
    (hq : EvalWrites m0 st q) :
    (m0.regs.SP.toBitVec.toNat - 18128 ≤ q.toNat ∧ q.toNat < m0.regs.SP.toBitVec.toNat - 144 + 48) ∨
      InRange (off m0.regs.X4.toBitVec lit% workLowOff) 247296 q := by
  have hs := g.s
  have hF := evalFrame_toNat g
  have hsl := m0.regs.SP.toBitVec.isLt
  have hN : programEvaluateStack ≤ 17984 := by decide
  have hl : 24 * lowCount = 196608 := rfl
  have hc : scaledBytes = 50688 := rfl
  have ha := g.wAddr (o := lit% workLowOff) (by decide)
  have hn : (off (evalFrame m0) 16).toNat + 32 ≤ 2 ^ 64 := by
    rw [toNat_addr (by rw [hF]; omega), hF]
    omega
  have hwide := (inRange_nat (p := q) (show (off m0.regs.X4.toBitVec lit% workLowOff).toNat + 247296 ≤ 2 ^ 64 by rw [ha]; have := g.wN; omega)).mpr
  have ho : (off (evalFrame m0) 16).toNat = m0.regs.SP.toBitVec.toNat - 144 + 16 := by rw [toNat_addr (by rw [hF]; omega), hF]
  rcases hq with hq | hq | hq | hq
  · have hr := (inRange_nat hn).mp hq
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

/-- From `b17`, evaluate the bytecode at the bus's point and return its claim's verdict. -/
theorem callEval (hp : Placed code k)
    (hpe : Spec (Labels.label NativeRustcVmArm.Vm.ProgramEvaluate.entryLabel) ProgramEvaluatePre
      ProgramEvaluatePost)
    (g : Geo a m0) {st : MachineState} (h : At m0 st.data)
    (hpc : st.pc = Host.addrOf (k + b17Offset))
    {s : TState} (hts : TStateAt st.data.dmem m0.regs.X0.toBitVec a s)
    {bus : BusResultW} (hbus : BytecodeClaimAt st.data.dmem m0.regs.X4.toBitVec bus) :
    Eventually (step1 Host.exe)
      (Done a m0 ((walkBytecode (progOf m0 m0.regs.X1 m0.regs.X2) bus).run s)) st := by
  obtain ⟨⟨hbound, hlen, hpt⟩, hv⟩ := hbus
  rw [show off m0.regs.X4.toBitVec lit% (workBusOff + busBytecodePointOff) + 8#64 = off m0.regs.X4.toBitVec 398912
    from off_off _ lit% (workBusOff + busBytecodePointOff) 8] at hpt
  have hm : Match (evalEnv m0 st.data) evalS st.data :=
    evalEnv_match h g ⟨by
      show st.data.regs.X21.toBitVec = m0.regs.X4.toBitVec + 0#64
      rw [h.x21, BitVec.add_zero], trivial⟩
  refine exec_at (hb17 hp) run_evalCall (evalEnv_ok h g) hpc hm fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨h1, hd1⟩ := evalBlock h g hm hm1 (by decide) rfl
  have hsz : bus.bytecodePoint.size ≤ 67 := by simpa only [Array.length_toList] using hbound
  have hdCount : bus.bytecodePoint.toList.length.toUInt64.toNat = bus.bytecodePoint.size := by
    simp only [Array.length_toList, Nat.toUInt64_eq, UInt64.toNat_ofNat']
    omega
  have hld : (evalEnv m0 st.data).load 1 lit% (workBusOff + busBytecodePointOff) 8 = bus.bytecodePoint.toList.length.toUInt64.toBitVec :=
    load_wordAt hlen
  let valid := SBool.cmp .ult .W64 (.load 1 lit% (workBusOff + busBytecodePointOff) 8) (.lit 68)
  have hvalid : valid.eval (evalEnv m0 st.data) = true := by
    simp only [valid, SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq,
      hld, UInt64.toNat_toBitVec, hdCount]
    exact Nat.lt_of_le_of_lt hsz (by decide)
  have hi {x y : Sym} : (Sym.ite valid x y).eval (evalEnv m0 st.data) = x.eval (evalEnv m0 st.data) := by
    simp only [Sym.eval, hvalid, ↓reduceIte]
  have e0 : st1.data.regs.X0.toBitVec = off (evalFrame m0) 16 := hm1.regs .X0 (.ptr 0 16) rfl
  have e1 : st1.data.regs.X1 = m0.regs.X1 :=
    (UInt64.toBitVec_inj.mp (hm1.regs .X1 (.reg .X20) rfl)).trans h.x20
  have e2 : st1.data.regs.X2 = m0.regs.X2 :=
    (UInt64.toBitVec_inj.mp (hm1.regs .X2 (.reg .X19) rfl)).trans h.x19
  have e3 : st1.data.regs.X3.toBitVec = off m0.regs.X4.toBitVec 398912 :=
    (hm1.regs .X3 (.ite valid (.ptr 1 398912) (.lit 8)) rfl).trans (hi.trans rfl)
  have e4 : st1.data.regs.X4.toNat = bus.bytecodePoint.size := by
    have hr : st1.data.regs.X4.toBitVec = bus.bytecodePoint.toList.length.toUInt64.toBitVec :=
      (hm1.regs .X4 (.ite valid (.load 1 lit% (workBusOff + busBytecodePointOff) 8) (.lit 0)) rfl).trans (hi.trans hld)
    rw [← UInt64.toNat_toBitVec, hr, UInt64.toNat_toBitVec, hdCount]
  have e5 : st1.data.regs.X5.toBitVec = off m0.regs.X4.toBitVec lit% workLowOff := hm1.regs .X5 (.ptr 1 lit% workLowOff) rfl
  have e6 : st1.data.regs.X6.toBitVec = off m0.regs.X4.toBitVec lit% workScaledOff := hm1.regs .X6 (.ptr 1 lit% workScaledOff) rfl
  have e22 : st1.data.regs.X22.toBitVec = off m0.regs.X4.toBitVec 397312 := hm1.regs .X22 (.ptr 1 397312) rfl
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
      omega)) (n := 24) le_rfl
  have hpc2' : st2.pc = Host.addrOf (k + b18Offset) := hpc2.trans (by rw [Nat.add_assoc, b17_next])
  have h22 : st2.data.regs.X22.toBitVec = off m0.regs.X4.toBitVec 397312 := by
    rw [show st2.data.regs.X22 = st1.data.regs.X22 from hsv.1 .X22 rfl]
    exact e22
  exact evalResult hp g h2 hpc2' h22 hts2 bus.bytecodeValue _ hout hv2

end
end NativeRustcVmArm.Top.VerifyExecution
