module

public import NativeRustcVmX64.Ring.Coeff.Steps

namespace NativeRustcVmX64.Ring.Coeff

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript LeafFrame
open NativeRustcVm.Transcript (off off_add off_zero)
open NativeRustcVm (EWAt EWsAt WordAt)
open NativeVm.Model NativeRustcVmX64.Vm.RingCoefficients

set_option Elab.async false

public section

variable [Host] {m : MachineData} {k : Nat}

theorem startMul (h : RingCoefficientsPre m) (hp : Placed code k) (hmul : MulSpec)
    {p : Nat} (hp' : p < 8) {st : MachineState} {R : MachineState → Prop}
    (hpc : st.pc = Host.addrOf (k + b2Offset)) (hc : Ctx m 8 st.data) (hb : Bases m p st.data)
    (hg : WorkG m p 0 st.data) (hr : Rows m p 0 st.data)
    (cont : ∀ fin, fin.pc = Host.addrOf (k + b3Offset) → Product m p 0 fin.data →
      Eventually (step1 Host.exe) R fin) : Eventually (step1 Host.exe) R st := by
  let ret := (Host.addrOf (k + b2Offset + b2.length)).toBitVec
  have hwf := bareWF (ret := ret) h hc.frame.kept
  have hin : Match (frameEnv m st.data 304 [] (fun _ ↦ 0) ret) firstMul st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hc.frame.rsp_eval, hb.tmp.trans (eval_ptr0 8).symm, trivial⟩
      trivial trivial trivial
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) run_b2 hwf (fun _ _ ↦ rfl) hpc hin fun cs hm hcp ↦ ?_
  have hs := lowFrame hwf hm (by decide : 8 ≤ 312) (by native_decide)
  have hc' := hc.block (o' := 0) hwf hm (by native_decide) (fun p hp ↦ (slotBounds p hp).2)
    (NativeRustcVm.SameOutside.mono hs fun _ hq ↦ localOwn h (by decide : 0 + 8 ≤ 304)
      (by simpa only [FrameRange, off_zero] using hq))
  have miss : ∀ i, 8 ≤ i → i < 312 → ¬ InRange (B m) 8 (loc m i) := by
    intro i hi hi'
    simpa only [FrameRange, off_zero] using missLow h (by decide : 0 + 8 ≤ 312) hi' (.inr hi)
  have hb' := keepBases hb hs (hm.regs _ (.reg .rbx) rfl) (hm.regs _ (.reg .r12) rfl)
    ((hm.regs _ (.ptr 0 8) rfl).trans ((eval_ptr0 8).trans hb.tmp.symm))
    (fun i hi hi' ↦ miss i (by omega) (by omega))
  have hg' := preserveG hg hs (fun i hi b hbi ↦ miss (gOff i + b) (by unfold gOff; omega) (by unfold gOff; omega))
  have hr' := keepRows h hp' (by native_decide) hr hs (fun i hi hq ↦
    frameMissOutput (i := i) h (by decide : 0 + 8 ≤ 312) (by native_decide) (by omega)
      (by simpa only [FrameRange, off_zero] using hq))
  have hload : (frameEnv m st.data 304 [] (fun _ ↦ 0) ret).load 0 56 8 = f m := load_ofMachine (o := 56) rfl hb.f
  have hsymbol : (Sym.bin .add .W64 (.load 0 56 8) (.reg .r12)).eval
      (frameEnv m st.data 304 [] (fun _ ↦ 0) ret) = fp m p := by
    rw [Arrays.eval_add]
    exact congrArg₂ (· + ·) hload hb.idx
  refine runMulCall h hmul hcp hc' hp' (j := 0) (by native_decide) hb' hg' hr'
    ((hm.regs _ (.ptr 0 8) rfl).trans (eval_ptr0 8)) ((hm.regs _ _ rfl).trans hsymbol)
    ((hm.regs _ (.ptr 0 64) rfl).trans (eval_ptr0 64)) ((hm.regs _ _ rfl).trans hsymbol)
    (fun h ↦ False.elim (by omega)) (fun h ↦ False.elim (by omega))
    fun fin hpc' hprod ↦ cont fin (hpc'.trans (by rw [Nat.add_assoc]; rfl)) hprod

theorem startFrob (h : RingCoefficientsPre m) (hp : Placed code k) (hsq : SqSpec)
    {p : Nat} (hp' : p < 8) {st : MachineState} {R : MachineState → Prop}
    (hpc : st.pc = Host.addrOf (k + b10Offset)) (hs : Product m p 7 st.data)
    (cont : ∀ fin, fin.pc = Host.addrOf (k + b11Offset) → Frob m p 0 fin.data →
      Eventually (step1 Host.exe) R fin) : Eventually (step1 Host.exe) R st := by
  let ret := (Host.addrOf (k + b10Offset + b10.length)).toBitVec
  have hwf := rowWF (ret := ret) h hp' hs.ctx.frame.kept
  have hin : Match (frameEnv m st.data 304 [(row m p, 192)] (fun _ ↦ 0) ret) firstFrob st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hs.ctx.frame.rsp_eval, hs.bases.tmp.trans (eval_ptr0 8).symm, trivial⟩
      trivial trivial ⟨(rowAlias hs.bases).trans (BitVec.add_zero _).symm, trivial⟩
  refine exec_at (infix_of b10_in_code (by simp [b10]) hp) run_b10 hwf (fun _ _ ↦ rfl) hpc hin fun cs hm hcp ↦ ?_
  have hchg := prodChange hwf hm (by decide : 7 < 8) (by decide : 0 < 32) (by native_decide) (by native_decide)
  have hc := afterProd (o' := 0) h hs.ctx hp' (by decide : 7 < 8) hwf hm (by native_decide) hchg (by native_decide)
  have miss : ∀ i, 32 ≤ i → i < 312 → ¬ (FrameRange m 0 32 (loc m i) ∨ InRange (cell m p 7) 24 (loc m i)) := by
    intro i hi hi'
    rintro (ha | hb)
    · exact missLow h (by decide : 0 + 32 ≤ 312) hi' (.inr (by omega)) ha
    · exact cellMissFrame h hp' (by decide : 7 < 8) hi' hb
  have hb := keepBases hs.bases hchg (hm.regs _ (.reg .rbx) rfl) (hm.regs _ (.reg .r12) rfl)
    ((hm.regs _ (.ptr 0 8) rfl).trans ((eval_ptr0 8).trans hs.bases.tmp.symm))
    (fun i hi hi' ↦ miss i (by omega) (by omega))
  have hg := preserveG hs.g hchg (fun i hi b hbi ↦ miss (gOff i + b) (by unfold gOff; omega) (by unfold gOff; omega))
  have hcell := frameCopy hm (r := 1) (a := row m p) (sz := 192) (o := 168) rfl (by native_decide)
    (show Copy24 _ 1 168 8 from by unfold Copy24; native_decide) hs.tmp
  have hr := addRowCell h hp' (by decide : 7 < 8) hs.rows hchg hcell (fun i hi ↦ by
    rintro (ha | hb)
    · exact frameMissOutput h (by decide : 0 + 32 ≤ 312) (by native_decide) (by omega) ha
    · exact rowPrefixMiss h hp' (by decide : 7 < 8) hi hb)
  have hwork : EWAt st.data.dmem (loc m 64) (G m p 0) := by simpa using hs.g 0 (by native_decide)
  have htmp := frameCopy hm (r := 0) (a := B m) (sz := 312) (o := 8) rfl (by native_decide)
    (show Copy24 _ 0 8 64 from by unfold Copy24; native_decide) hwork
  refine runSqCall h hsq hcp hc hp' (j := 0) (by native_decide) hb hg hr htmp
    ((hm.regs _ (.ptr 0 32) rfl).trans (eval_ptr0 32)) (hm.regs _ (.lit 8) rfl)
    ((hm.regs _ (.ptr 0 8) rfl).trans (eval_ptr0 8)) ((hm.regs _ (.ptr 0 32) rfl).trans (eval_ptr0 32))
    ((hm.regs _ (.reg .r13) rfl).trans (hs.r13 (by native_decide))) ((hm.regs _ (.reg .r15) rfl).trans (hs.r15 (by native_decide)))
    fun fin hf hp ↦ cont fin (hf.trans (by rw [Nat.add_assoc]; rfl)) hp

theorem runFrob (h : RingCoefficientsPre m) (hp : Placed code k) (hsq : SqSpec)
    {p : Nat} (hp' : p < 8) (j : Fin 7) {st : MachineState} {R : MachineState → Prop}
    (hpc : st.pc = Host.addrOf (k + frobOff j)) (hs : Frob m p j st.data)
    (cont : ∀ fin, fin.pc = Host.addrOf (k + frobNext j) → Frob m p (j.val + 1) fin.data →
      Eventually (step1 Host.exe) R fin) : Eventually (step1 Host.exe) R st := by
  let c := frobeniusBlocks j
  let ret := (Host.addrOf (k + frobOff j + (frobB j).length)).toBitVec
  have hwf := bareWF (ret := ret) h hs.ctx.frame.kept
  have hin : Match (frameEnv m st.data 304 [] (fun _ ↦ 0) ret) (frob (j.val + 1)) st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨hs.ctx.frame.rsp_eval, hs.bases.tmp.trans (eval_ptr0 8).symm,
      hs.r14.trans (eval_ptr0 32).symm, hs.r13.trans (eval_ptr0 88).symm, ?_, trivial⟩ trivial trivial trivial
    have eq : j.val + 1 - 1 = j.val := by omega
    change reg st.data .r15 = (Sym.ptr 0 (Int.ofNat (gOff (max 2 (j.val + 1 - 1))))).eval _
    rw [eq]
    exact hs.r15.trans (eval_ptr0 (gOff (max 2 j.val))).symm
  refine exec_at (infix_of c.place c.nonempty hp) c.run hwf (fun _ _ ↦ rfl) hpc hin fun cs hm hcp ↦ ?_
  have hchg := frobChange hwf hm (by omega : j.val < 8) c.writes
  have hc := hs.ctx.block hwf hm c.frame (fun p hp ↦ (slotBounds p hp).2)
    (NativeRustcVm.SameOutside.mono hchg fun q hq ↦ hq.elim (localOwn h (by decide : 0 + 32 ≤ 304))
      (localOwn h (by unfold gOff; omega : gOff j.val + 24 ≤ 304)))
  have hb := keepBases hs.bases hchg (hm.regs _ _ c.rbx) (hm.regs _ _ c.r12)
    ((hm.regs _ _ c.rbp).trans ((eval_ptr0 8).trans hs.bases.tmp.symm)) (fun i hi hi' ↦ by
      rintro (ha | hb)
      · exact missLow h (by decide : 0 + 32 ≤ 312) (by omega) (.inr (by omega)) ha
      · exact missLow h (by unfold gOff; omega : gOff j.val + 24 ≤ 312) (by omega)
          (.inl (by unfold gOff; omega)) hb)
  have hupdate := frameCopy hm (r := 0) (a := B m) (sz := 312) rfl (by unfold gOff; omega) c.update hs.sq
  have hg := updateG (by omega : j.val < 8) hs.g hchg hupdate (fun i hi hne b hbi ↦ by
    have hbnd : gOff i + b < 312 := by unfold gOff; omega
    rintro (ha | hb)
    · exact missLow h (by decide : 0 + 32 ≤ 312) hbnd (.inr (by unfold gOff; omega)) ha
    · exact missLow h (by unfold gOff; omega : gOff j.val + 24 ≤ 312) hbnd (by unfold gOff; omega) hb)
  have hr := keepRows h hp' (by native_decide) hs.rows hchg (fun i hi ↦ by
    rintro (ha | hb)
    · exact frameMissOutput h (by decide : 0 + 32 ≤ 312) (by native_decide) (by omega) ha
    · exact frameMissOutput h (by unfold gOff; omega : gOff j.val + 24 ≤ 312) (by native_decide) (by omega) hb)
  have hwork : EWAt st.data.dmem (slotG m (j.val + 1)) (G m p (j.val + 1)) := by
    have hh := hs.g (j.val + 1) (by omega)
    rwa [ite_eq_right (by omega)] at hh
  have htmp := frameCopy hm (r := 0) (a := B m) (sz := 312) rfl (by native_decide) c.copy hwork
  refine runSqCall h hsq hcp hc hp' (by omega) hb hg hr htmp
    ((hm.regs _ _ c.di).trans (eval_ptr0 32)) (hm.regs _ _ c.si)
    ((hm.regs _ _ c.dx).trans (eval_ptr0 8)) ((hm.regs _ _ c.r14).trans (eval_ptr0 32))
    ((hm.regs _ _ c.r13).trans (eval_ptr0 88)) ((hm.regs _ _ c.r15).trans (eval_ptr0 _))
    fun fin hf hp ↦ cont fin (hf.trans (by rw [Nat.add_assoc, c.next])) hp

omit [Host] in
private theorem loopTest : ∀ p : Fin 8, (24#64 + BitVec.ofNat 64 (24 * p.val) != 192#64) = decide (p.val < 7) := by
  native_decide

theorem endTurn (h : RingCoefficientsPre m) (hp : Placed code k) {p : Nat} (hp' : p < 8)
    {st : MachineState} {R : MachineState → Prop} (hpc : st.pc = Host.addrOf (k + b18Offset)) (hs : Frob m p 7 st.data)
    (cont : ∀ fin, fin.pc = (if p < 7 then Host.addrOf (k + b2Offset) else Host.addrOf (k + b19Offset)) →
      Ctx m 8 fin.data → Bases m (p + 1) fin.data → WorkG m (p + 1) 0 fin.data → Rows m (p + 1) 0 fin.data →
      Eventually (step1 Host.exe) R fin) : Eventually (step1 Host.exe) R st := by
  have hwf := bareWF (ret := 0) h hs.ctx.frame.kept
  have hin : Match (frameEnv m st.data 304 [] (fun _ ↦ 0) 0) last st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hs.ctx.frame.rsp_eval, hs.r15.trans (eval_ptr0 232).symm, trivial⟩
      trivial trivial trivial
  refine exec_at (infix_of b18_in_code (by simp [b18]) hp) run_b18 hwf nofun hpc hin fun fin hm hf ↦ ?_
  have hchg := frobChange hwf hm (by decide : 7 < 8) (by native_decide)
  have hc := hs.ctx.block (o' := 8) hwf hm (by native_decide) (fun p hp ↦ (slotBounds p hp).2)
    (NativeRustcVm.SameOutside.mono hchg fun q hq ↦ hq.elim (localOwn h (by decide : 0 + 32 ≤ 304))
      (localOwn h (by decide : gOff 7 + 24 ≤ 304)))
  have hupdate := frameCopy hm (r := 0) (a := B m) (sz := 312) (o := 232) rfl (by native_decide)
    (show Copy24 _ 0 232 32 from by unfold Copy24; native_decide) hs.sq
  have hg := updateG (by decide : 7 < 8) hs.g hchg hupdate (fun i hi hne b hbi ↦ by
    have hbnd : gOff i + b < 312 := by unfold gOff; omega
    rintro (ha | hb)
    · exact missLow h (by decide : 0 + 32 ≤ 312) hbnd (.inr (by unfold gOff; omega)) ha
    · exact missLow h (by decide : gOff 7 + 24 ≤ 312) hbnd (by unfold gOff; omega) hb)
  have hr := keepRows h hp' (by native_decide) hs.rows hchg (fun i hi ↦ by
    rintro (ha | hb)
    · exact frameMissOutput h (by decide : 0 + 32 ≤ 312) (by native_decide) (by omega) ha
    · exact frameMissOutput h (by decide : gOff 7 + 24 ≤ 312) (by native_decide) (by omega) hb)
  have hspill := wordKeep hs.bases.f hchg fun i hi ↦ by
    change ¬ (FrameRange m 0 32 (loc m 56 + BitVec.ofNat 64 i) ∨ FrameRange m 232 24 (loc m 56 + BitVec.ofNat 64 i))
    rw [off_add]
    rintro (ha | hb)
    · exact missLow h (by decide : 0 + 32 ≤ 312) (by omega) (.inr (by omega)) ha
    · exact missLow h (by decide : 232 + 24 ≤ 312) (by omega) (.inl (by omega)) hb
  have hidx : reg fin.data .r12 = BitVec.ofNat 64 (24 * (p + 1)) := by
    rw [show reg fin.data .r12 = _ from hm.regs _ (.bin .add .W64 (.lit 24) (.reg .r12)) rfl, Arrays.eval_add]
    change 24#64 + reg st.data .r12 = _
    rw [hs.bases.idx, ← BitVec.ofNat_add, show 24 + 24 * p = 24 * (p + 1) by omega]
  have hpc' : fin.pc = if p < 7 then Host.addrOf (k + b2Offset) else Host.addrOf (k + b19Offset) := by
    change fin.pc = if (24#64 + reg st.data .r12 != 192#64) then
      Labels.label NativeRustcVmX64.Vm.RingCoefficients.label_1 else Host.addrOf (k + b18Offset + b18.length) at hf
    rw [hf, hs.bases.idx, loopTest ⟨p, hp'⟩, hp.label NativeRustcVmX64.Vm.RingCoefficients.label_1_at]
    rw [Nat.add_assoc, show label_1Offset = b2Offset from rfl, show b18Offset + b18.length = b19Offset from rfl]
    simp only [decide_eq_true_eq]
  refine cont fin hpc' hc ⟨(hm.regs _ (.reg .rbx) rfl).trans hs.bases.out, hidx,
    (hm.regs _ (.reg .rbp) rfl).trans hs.bases.tmp, hspill⟩ ?_ ⟨packRow hp' hr, fun _ hi ↦ by omega⟩
  intro i hi
  have he := hg i hi
  simpa only [ite_eq_left hi, ite_eq_right (Nat.not_lt_zero i), gNext hp' hi] using he

theorem turn (h : RingCoefficientsPre m) (hp : Placed code k) (hmul : MulSpec) (hsq : SqSpec)
    {p : Nat} (hp' : p < 8) {st : MachineState} {R : MachineState → Prop}
    (hpc : st.pc = Host.addrOf (k + b2Offset)) (hc : Ctx m 8 st.data) (hb : Bases m p st.data)
    (hg : WorkG m p 0 st.data) (hr : Rows m p 0 st.data)
    (cont : ∀ fin, fin.pc = (if p < 7 then Host.addrOf (k + b2Offset) else Host.addrOf (k + b19Offset)) →
      Ctx m 8 fin.data → Bases m (p + 1) fin.data → WorkG m (p + 1) 0 fin.data → Rows m (p + 1) 0 fin.data →
      Eventually (step1 Host.exe) R fin) : Eventually (step1 Host.exe) R st := by
  refine startMul h hp hmul hp' hpc hc hb hg hr fun _ hpc hs ↦ ?_
  refine runProd h hp hmul hp' 0 hpc hs fun _ hpc hs ↦ ?_
  refine runProd h hp hmul hp' 1 hpc hs fun _ hpc hs ↦ ?_
  refine runProd h hp hmul hp' 2 hpc hs fun _ hpc hs ↦ ?_
  refine runProd h hp hmul hp' 3 hpc hs fun _ hpc hs ↦ ?_
  refine runProd h hp hmul hp' 4 hpc hs fun _ hpc hs ↦ ?_
  refine runProd h hp hmul hp' 5 hpc hs fun _ hpc hs ↦ ?_
  refine runProd h hp hmul hp' 6 hpc hs fun _ hpc hs ↦ ?_
  refine startFrob h hp hsq hp' hpc hs fun _ hpc hs ↦ ?_
  refine runFrob h hp hsq hp' 0 hpc hs fun _ hpc hs ↦ ?_
  refine runFrob h hp hsq hp' 1 hpc hs fun _ hpc hs ↦ ?_
  refine runFrob h hp hsq hp' 2 hpc hs fun _ hpc hs ↦ ?_
  refine runFrob h hp hsq hp' 3 hpc hs fun _ hpc hs ↦ ?_
  refine runFrob h hp hsq hp' 4 hpc hs fun _ hpc hs ↦ ?_
  refine runFrob h hp hsq hp' 5 hpc hs fun _ hpc hs ↦ ?_
  refine runFrob h hp hsq hp' 6 hpc hs fun _ hpc hs ↦ ?_
  exact endTurn h hp hp' hpc hs cont

end
end NativeRustcVmX64.Ring.Coeff
