module

public import NativeRustcVmArm.Tables.TableWeights.Body
public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names

/-! Calling the cubic multiplication with three frame pointers. Its output changes only the
24-byte product slot; the prepared weights, the frame's other words and the saved registers stay. -/

namespace NativeRustcVmArm.Tables.TableWeights

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript NativeRustcVm.Transcript
open NativeVm.Model
open NativeRustcVm (EWAt)

public section

abbrev MulSpec [Host] := Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost

variable [Host] {m0 : MachineData}

omit [Host] in
private theorem weightFit (j : Fin 6) : weightOff j + 24 ≤ productOff := by
  change 80 + 24 * j.val + 24 ≤ 224
  have := j.isLt
  omega

/-- The selected factor and the indicated weight are multiplied, with the result in `productOff`. -/
theorem callMul (hmul : MulSpec) (hst : StackOk m0 tableWeightsStack)
    {c : Nat} (hc : c < n m0) (j : Fin 6) {st : MachineState} {env : Env} {next : Int64}
    (hpc : PcOk env (.call NativeRustcVmArm.Vm.EWMul.entryLabel) next st)
    (f : Live m0 st.data) (cfg : Cfg m0 st.data) (cur : Cursor m0 c (c + 1) st.data)
    (facr : Factors m0 c st.data) (hw : Weights m0 c j st.data)
    (hx0 : rg st.data .X0 = off (fb m0) productOff)
    (hx1 : rg st.data .X1 = off (fb m0) (weightOff j)) (hx2 : rg st.data .X2 = off (fb m0) factorOff)
    (hfac : EWAt st.data.dmem (off (fb m0) factorOff)
      (if c < (H m0).getD j 0 then fac m0 c else ch m0 c))
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = next → Turn m0 c j st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hfn := frame_nw hst
  have hmap := fmap hst f.frame.kept
  have hstack : StackOk st.data ewMulStack :=
    stackOk_callee hst f.frame.kept f.frame.sp frame_le (by native_decide) (by native_decide)
  have calleeIn {q : BitVec 64} (h : InRange (stackBelow st.data ewMulStack) ewMulStack q) :=
    inRange_callee f.frame.sp hst.2.1 frame_le (n' := ewMulStack) (by native_decide) h
  have hread (o : Nat) (ho : o + 24 ≤ F) :
      Readable st.data (off (fb m0) o) 24 ∧ OffStack st.data (off (fb m0) o) 24 ewMulStack := by
    have hb : (off (fb m0) o).toNat = (fb m0).toNat + o := toNat_off (by
      change (fb m0).toNat + F ≤ 2 ^ 64 at hfn; omega)
    refine ⟨⟨mapped_off hmap ho, NativeRustcVm.NoWrap.sub hfn ho⟩, ?_⟩
    have he : st.data.regs.SP.toNat = (fb m0).toNat := by rw [← UInt64.toNat_toBitVec, f.frame.sp]
    unfold OffStack Apart
    rw [hb, toNat_stackBelow hstack.2.1, he]
    have hl := hstack.2.1
    rw [he] at hl
    omega
  have hj := weightFit j
  have hp := hread productOff (by native_decide)
  have ha := hread (weightOff j) (hj.trans (by native_decide))
  have hb := hread factorOff (by native_decide)
  have hpre : EWMulPre st.data := by
    unfold EWMulPre
    rw [show st.data.regs.X0.toBitVec = _ from hx0, show st.data.regs.X1.toBitVec = _ from hx1,
      show st.data.regs.X2.toBitVec = _ from hx2]
    exact ⟨hstack, hp.1, hp.2, ha.1, ha.2, hb.1, hb.2⟩
  refine call_then hpc hmul hpre fun st' hpc' ⟨hprod, hso, hsv⟩ ↦ ?_
  rw [show st.data.regs.X0.toBitVec = _ from hx0] at hprod hso
  rw [show st.data.regs.X1.toBitVec = _ from hx1, show st.data.regs.X2.toBitVec = _ from hx2] at hprod
  have hprod' : NativeRustcVm.EWAt st'.data.dmem (off (fb m0) productOff) ((W m0 (c + 1)).getD j 0) := by
    rw [W_succ hc j]
    exact hprod _ _ (by simpa only [Nat.lt_irrefl, ite_false] using hw j) hfac
  have noProd {o : Nat} (ho : o < F) (ho' : o < productOff ∨ productOff + 24 ≤ o) :
      ¬ InRange (off (fb m0) productOff) 24 (off (fb m0) o) := by
    change ¬ NativeRustcVm.InRange (off (fb m0) 224) 24 (off (fb m0) o)
    rw [inRange_off_iff (by have : F = 368 := rfl; omega) (by native_decide)]
    change o < 224 ∨ 248 ≤ o at ho'
    omega
  have notChanged {o : Nat} (ho : o < F) (ho' : o < productOff ∨ productOff + 24 ≤ o) :
      ¬ (InRange (off (fb m0) productOff) 24 (off (fb m0) o) ∨
        InRange (stackBelow st.data ewMulStack) ewMulStack (off (fb m0) o)) := by
    rintro (hp | hp)
    · exact noProd ho ho' hp
    · exact (calleeIn hp).2 (inRange_off_self ho (by native_decide))
  have frame' := f.frame.call_slots hsv hso fun p hm i hi ↦ by
    have hp : 272 ≤ p.1 ∧ p.1 + 8 ≤ F := by
      have hg : ∀ p ∈ slots, 272 ≤ p.1 := by native_decide
      exact ⟨hg p hm, slots_le p hm⟩
    exact notChanged (by omega) (Or.inr (by change 248 ≤ p.1 + i; omega))
  have same' := NativeRustcVm.SameOutside.trans' f.same
    (NativeRustcVm.SameOutside.mono hso fun _ hr ↦ hr.elim
      (fun hi ↦ frame_stack hst (inRange_of_off hfn (by native_decide) hi)) (fun hi ↦ (calleeIn hi).1))
  have keepWord' {o : Nat} (ho : o + 8 ≤ 224) : fw m0 st'.data o = fw m0 st.data o := by
    apply congrArg UInt64.toBitVec
    refine NativeRustcVm.wordOf_congr (fun i hi ↦ ?_)
    rw [off_add]
    exact hso _ (notChanged (by change o + i < 368; omega) (Or.inl (by change o + i < 224; omega)))
  have keepReg (r : XReg) (hr : calleeSaved r = true) : rg st'.data r = rg st.data r :=
    congrArg UInt64.toBitVec (hsv.1 r hr)
  refine cont st' hpc' ⟨⟨frame', same', fun p hp' ↦ ?_⟩,
    ⟨fun p hp' ↦ ?_, (keepReg .X19 rfl).trans cfg.x19, (keepReg .X29 rfl).trans cfg.x29⟩,
    ⟨(keepReg .X20 rfl).trans cur.x20, (keepReg .X21 rfl).trans cur.x21, (keepReg .X22 rfl).trans cur.x22⟩,
    ⟨(keepReg .X27 rfl).trans facr.x27, (keepReg .X24 rfl).trans facr.x24, (keepReg .X23 rfl).trans facr.x23,
      (keepReg .X28 rfl).trans facr.x28, (keepReg .X25 rfl).trans facr.x25, (keepReg .X26 rfl).trans facr.x26⟩,
    ?_, hprod'⟩
  · have hh : p.1 + 8 ≤ 224 := by
      simp only [fixed, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl <;> omega
    exact (keepWord' hh).trans (f.fields p hp')
  · have hh : p.1 + 8 ≤ 224 := by
      simp only [setup, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact (keepWord' hh).trans (cfg.fields p hp')
  · intro i
    refine bytesAt_congr (hw i) (fun u hu ↦ ?_)
    rw [NativeRustcVm.length_ewBytes] at hu
    rw [off_add]
    have hi := weightFit i
    exact hso _ (notChanged (by change weightOff i + u < 368; change weightOff i + 24 ≤ 224 at hi; omega)
      (Or.inl (by omega)))

end
end NativeRustcVmArm.Tables.TableWeights
