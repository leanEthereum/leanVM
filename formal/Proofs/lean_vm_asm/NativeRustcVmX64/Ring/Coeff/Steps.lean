module

public import NativeRustcVmX64.Ring.Coeff.Basic

namespace NativeRustcVmX64.Ring.Coeff

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript LeafFrame
open NativeRustcVm.Transcript (off off_add off_zero toNat_off inRange_off_iff inRange_off_self)
open NativeRustcVm (EWAt EWsAt ewOf ewsOf WordAt ewOf_of_ewAt)
open NativeVm.Model NativeRustcVm.Ring NativeRustcVmX64.Vm.RingCoefficients

set_option Elab.async false

@[expose] public section

abbrev MulSpec [Host] := Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost
abbrev SqSpec [Host] := Spec (Labels.label NativeRustcVmX64.Vm.EWSqIter.entryLabel) EWSqIterPre EWSqIterPost

structure Product (m : MachineData) (p j : Nat) (d : MachineData) : Prop where
  ctx : Ctx m 8 d
  bases : Bases m p d
  g : WorkG m p 0 d
  rows : Rows m p j d
  tmp : EWAt d.dmem (loc m 8) (F m p * G m p j)
  r14 : reg d .r14 = fp m p
  r13 : 0 < j → reg d .r13 = loc m 88
  r15 : 1 < j → reg d .r15 = loc m 112

structure Frob (m : MachineData) (p j : Nat) (d : MachineData) : Prop where
  ctx : Ctx m 8 d
  bases : Bases m p d
  g : WorkG m p j d
  rows : Rows m p 8 d
  sq : EWAt d.dmem (loc m 32) (EW.sqIter 8 (G m p j))
  r14 : reg d .r14 = loc m 32
  r13 : reg d .r13 = loc m 88
  r15 : reg d .r15 = slotG m (max 2 j)

end

public section

variable [Host] {m : MachineData} {k : Nat}

theorem runMulCall (h : RingCoefficientsPre m) (hmul : MulSpec)
    {env : Env} {st : MachineState} {next : Int64} {R : MachineState → Prop} {p j : Nat}
    (hp : PcOk env (.call NativeRustcVmX64.Vm.EWMul.entryLabel) next st) (hc : Ctx m 0 st.data)
    (hp' : p < 8) (hj : j < 8) (hb : Bases m p st.data) (hg : WorkG m p 0 st.data)
    (hr : Rows m p j st.data) (hdi : reg st.data .rdi = loc m 8) (hsi : reg st.data .rsi = fp m p)
    (hdx : reg st.data .rdx = slotG m j) (h14 : reg st.data .r14 = fp m p)
    (h13 : 0 < j → reg st.data .r13 = loc m 88) (h15 : 1 < j → reg st.data .r15 = loc m 112)
    (cont : ∀ fin, fin.pc = next → Product m p j fin.data → Eventually (step1 Host.exe) R fin) :
    Eventually (step1 Host.exe) R st := by
  have sp := hc.frame.sp.trans (off_zero _)
  have hpre : EWMulPre st.data := by
    unfold EWMulPre
    rw [hdi, hsi, hdx]
    refine ⟨stackOk_callee h.1 hc.frame.kept sp mulLe,
      argEW (localArg h.1 mulLe hc.frame (by native_decide) (by native_decide)),
      argEW (exteriorArg h.1 mulLe hc.frame h.2.1.1.1 h.2.1.1.2 h.2.1.2 (by native_decide)
        (by unfold ringWidth; omega)), argEW (localArg h.1 mulLe hc.frame ?_ ?_)⟩
    all_goals unfold gOff; omega
  refine call_then hp hmul hpre fun fin hpc hsp ⟨hw, hso, hsv⟩ ↦ ?_
  have hgw : EWAt st.data.dmem (slotG m j) (G m p j) := by simpa using hg j hj
  rw [hdi, hsi, hdx, fRead h hc hp', ewOf_of_ewAt hgw] at hw
  rw [hdi] at hso
  have hR : CallArea m 304 N 256 (W m) _ :=
    (localArea h.1 frameLe (by native_decide) (by decide : 8 + 24 ≤ 256)).union (calleeArea h.1 mulLe sp)
  have hmiss : ∀ i, 32 ≤ i → i < 312 → ¬ (FrameRange m 8 24 (loc m i) ∨ StackWrites st.data ewMulStack (loc m i)) := by
    intro i hi hi'
    rintro (ha | hs)
    · exact missLow h (by decide : 8 + 24 ≤ 312) hi' (.inr hi) ha
    · exact callMissFrame h mulLe hc hi' hs
  refine cont fin hpc ⟨hc.call hR (by native_decide) hsv hsp hso slotBounds,
    callBases hb hso hsv (fun _ hi hi' ↦ hmiss _ (by omega) (by omega)),
    preserveG hg hso (fun i hi b hbi ↦ hmiss _ (by unfold gOff; omega) (by unfold gOff; omega)),
    keepRows h hp' (by omega) hr hso (fun i hi ↦ ?_), hw,
    (hsv.1 .r14 rfl).trans h14, fun hi ↦ (hsv.1 .r13 rfl).trans (h13 hi),
    fun hi ↦ (hsv.1 .r15 rfl).trans (h15 hi)⟩
  rintro (hf | hs)
  · exact frameMissOutput h (by decide : 8 + 24 ≤ 312) (by native_decide) (by omega) hf
  · exact outStack h (by omega) (inRange_callee sp h.1.2.1 h.1.1 mulLe hs).1

theorem runSqCall (h : RingCoefficientsPre m) (hsq : SqSpec)
    {env : Env} {st : MachineState} {next : Int64} {R : MachineState → Prop} {p j : Nat}
    (hp : PcOk env (.call NativeRustcVmX64.Vm.EWSqIter.entryLabel) next st) (hc : Ctx m 0 st.data)
    (hp' : p < 8) (_hj : j < 8) (hb : Bases m p st.data) (hg : WorkG m p j st.data)
    (hr : Rows m p 8 st.data) (hx : EWAt st.data.dmem (loc m 8) (G m p j))
    (hdi : reg st.data .rdi = loc m 32) (hsi : reg st.data .rsi = 8#64)
    (hdx : reg st.data .rdx = loc m 8) (h14 : reg st.data .r14 = loc m 32)
    (h13 : reg st.data .r13 = loc m 88) (h15 : reg st.data .r15 = slotG m (max 2 j))
    (cont : ∀ fin, fin.pc = next → Frob m p j fin.data → Eventually (step1 Host.exe) R fin) :
    Eventually (step1 Host.exe) R st := by
  have sp := hc.frame.sp.trans (off_zero _)
  have hpre : EWSqIterPre st.data := by
    unfold EWSqIterPre
    rw [hdi, hdx]
    have hb : (B m).toNat + 312 ≤ 2 ^ 64 := frame_noWrap h.1 frameLe
    refine ⟨stackOk_callee h.1 hc.frame.kept sp sqLe,
      argEW (localArg h.1 sqLe hc.frame (by native_decide) (by native_decide)),
      argEW (localArg h.1 sqLe hc.frame (by native_decide) (by native_decide)), .inr ?_⟩
    rw [toNat_off (by omega : (B m).toNat + 8 < 2 ^ 64), toNat_off (by omega : (B m).toNat + 32 < 2 ^ 64)]
  refine call_then hp hsq hpre fun fin hpc hsp ⟨hw, _, hso, hsv⟩ ↦ ?_
  rw [hdi, hdx, hsi, ewOf_of_ewAt hx] at hw
  rw [hdi, hdx] at hso
  have hR : CallArea m 304 N 256 (W m) _ :=
    (localArea h.1 frameLe (by native_decide) (by decide : 32 + 24 ≤ 256)).union
      ((localArea h.1 frameLe (by native_decide) (by decide : 8 + 24 ≤ 256)).union (calleeArea h.1 sqLe sp))
  have hmiss : ∀ i, 56 ≤ i → i < 312 → ¬ (FrameRange m 32 24 (loc m i) ∨
      FrameRange m 8 24 (loc m i) ∨ StackWrites st.data ewSqIterStack (loc m i)) := by
    intro i hi hi'
    rintro (ha | ha | hs)
    · exact missLow h (by decide : 32 + 24 ≤ 312) hi' (.inr hi) ha
    · exact missLow h (by decide : 8 + 24 ≤ 312) hi' (.inr (by omega)) ha
    · exact callMissFrame h sqLe hc hi' hs
  refine cont fin hpc ⟨hc.call hR (by native_decide) hsv hsp hso slotBounds,
    callBases hb hso hsv (fun _ hi hi' ↦ hmiss _ hi (by omega)),
    preserveG hg hso (fun i hi b hbi ↦ hmiss _ (by unfold gOff; omega) (by unfold gOff; omega)),
    keepRows h hp' (by native_decide) hr hso (fun i hi ↦ ?_), hw,
    (hsv.1 .r14 rfl).trans h14, (hsv.1 .r13 rfl).trans h13, (hsv.1 .r15 rfl).trans h15⟩
  rintro (ha | ha | hs)
  · exact frameMissOutput h (by decide : 32 + 24 ≤ 312) (by native_decide) (by omega) ha
  · exact frameMissOutput h (by decide : 8 + 24 ≤ 312) (by native_decide) (by omega) ha
  · exact outStack h (by omega) (inRange_callee sp h.1.2.1 h.1.1 sqLe hs).1

theorem runProd (h : RingCoefficientsPre m) (hp : Placed code k) (hmul : MulSpec)
    {p : Nat} (hp' : p < 8) (j : Fin 7) {st : MachineState} {R : MachineState → Prop}
    (hpc : st.pc = Host.addrOf (k + prodOff j)) (hs : Product m p j st.data)
    (cont : ∀ fin, fin.pc = Host.addrOf (k + prodNext j) → Product m p (j.val + 1) fin.data →
      Eventually (step1 Host.exe) R fin) : Eventually (step1 Host.exe) R st := by
  let c := productBlocks j
  let ret := (Host.addrOf (k + prodOff j + (prodB j).length)).toBitVec
  have hwf := rowWF (ret := ret) h hp' hs.ctx.frame.kept
  have hin : Match (frameEnv m st.data 304 [(row m p, 192)] (fun _ ↦ 0) ret) products st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hs.ctx.frame.rsp_eval, hs.bases.tmp.trans (eval_ptr0 8).symm, trivial⟩
      trivial trivial ⟨(rowAlias hs.bases).trans (BitVec.add_zero _).symm, trivial⟩
  refine exec_at (infix_of c.place c.nonempty hp) c.run hwf (fun _ _ ↦ rfl) hpc hin fun cs hm hcp ↦ ?_
  have hchg := prodChange hwf hm (by omega : j.val < 8) (by native_decide) (by native_decide) c.writes
  have hc := afterProd h hs.ctx hp' (by omega) hwf hm c.frame hchg (by native_decide)
  have miss : ∀ i, 32 ≤ i → i < 312 → ¬ (FrameRange m 0 8 (loc m i) ∨ InRange (cell m p j) 24 (loc m i)) := by
    intro i hi hi'
    rintro (ha | hb)
    · exact missLow h (by decide : 0 + 8 ≤ 312) hi' (.inr (by omega)) ha
    · exact cellMissFrame h hp' (by omega) hi' hb
  have hb := keepBases hs.bases hchg (hm.regs _ _ c.rbx) (hm.regs _ _ c.r12)
    ((hm.regs _ _ c.rbp).trans ((eval_ptr0 8).trans hs.bases.tmp.symm))
    (fun i hi hi' ↦ miss i (by omega) (by omega))
  have hg := preserveG hs.g hchg (fun i hi b hbi ↦ miss (gOff i + b) (by unfold gOff; omega) (by unfold gOff; omega))
  have hcell := frameCopy hm (r := 1) (a := row m p) (sz := 192) rfl (by omega) c.copy hs.tmp
  have hr := addRowCell h hp' (by omega : j.val < 8) hs.rows hchg hcell (fun i hi ↦ by
    rintro (ha | hb)
    · exact frameMissOutput h (by decide : 0 + 8 ≤ 312) (by native_decide) (by omega) ha
    · exact rowPrefixMiss h hp' (by omega) hi hb)
  refine runMulCall h hmul hcp hc hp' (by omega) hb hg hr ((hm.regs _ _ c.di).trans (eval_ptr0 8))
    ((hm.regs _ _ c.si).trans hs.r14) ((hm.regs _ _ c.dx).trans (eval_ptr0 _))
    ((hm.regs _ _ c.r14).trans hs.r14) ?_ ?_ fun fin hf hp ↦ cont fin (hf.trans (by rw [Nat.add_assoc, c.next])) hp
  · intro _
    rw [show reg cs.data .r13 = _ from hm.regs _ _ c.r13]
    by_cases hj : j.val = 0
    · simp only [hj, beq_self_eq_true, ite_true]; exact eval_ptr0 88
    · simp only [beq_eq_false_iff_ne.mpr hj]; exact hs.r13 (by omega)
  · intro hi
    rw [show reg cs.data .r15 = _ from hm.regs _ _ c.r15]
    by_cases hj : j.val = 1
    · simp only [hj, beq_self_eq_true, ite_true]; exact eval_ptr0 112
    · simp only [beq_eq_false_iff_ne.mpr hj]; exact hs.r15 (by omega)

end
end NativeRustcVmX64.Ring.Coeff
