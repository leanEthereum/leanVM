module

public import NativeRustcVmX64.Top.VerifyExecution.Flow

/-! Read the evaluator’s tag and compare the computed bytecode value on x86-64. -/

namespace NativeRustcVmX64.Top.VerifyExecution

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyExecution NativeRustcVmX64.Transcript
open NativeRustcVmX64.Top NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region)
open NativeRustcVm.Top (workAreaBytes workBytecodeValueOff)

public section

private theorem wordCmp (c v : UInt64) : (c.toBitVec == v.toBitVec) = (c == v) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, UInt64.toBitVec_inj]

private theorem limbsAt {d : DataMem} {b : BitVec 64} {o : Nat} {x : EW}
    (h : NativeRustcVm.EWAt d (off b o) x) :
    NativeRustcVm.WordAt d (off b o) x.c0 ∧
      NativeRustcVm.WordAt d (off b (o + 8)) x.c1 ∧ NativeRustcVm.WordAt d (off b (o + 16)) x.c2 := by
  rw [← off_off, ← off_off b o 16]
  exact NativeRustcVm.ewAt_iff.mp h

variable [Host] {k : Nat}

private theorem guardLimb (hp : Placed code k) {a : Region} {m0 : MachineData} (g : Geo a m0)
    {b : List Directive} {j f w : Nat} (hin : b.IsInfixAt code j) (hne : b ≠ [])
    (hx : exec b workS = some (after b workS,
      .cond (SBool.cmp .eq .W64 (.load 0 f 8) (.load 1 w 8)).not label_13))
    (hok : WorkTestOk (after b workS) = true) {st : MachineState} (h : At m0 st.data)
    (hpc : st.pc = Host.addrOf (k + j)) {c v : UInt64}
    (hc : NativeRustcVm.WordAt st.data.dmem (off (fb m0) f) c)
    (hv : NativeRustcVm.WordAt st.data.dmem (off (reg m0 .r8) w) v)
    {R : Option (Unit × TState)} (hneR : c ≠ v → R = none)
    (hzero : ∀ st' : MachineState, Match (wenv m0 st.data 0) (after b workS) st'.data → OkAl st'.data false)
    (cont : ∀ st' : MachineState, c = v → At m0 st'.data → st'.data.dmem = st.data.dmem →
      OkAl st'.data false → st'.pc = Host.addrOf (k + j + b.length) →
      Eventually (step1 Host.exe) (Done a m0 R) st') :
    Eventually (step1 Host.exe) (Done a m0 R) st := by
  obtain ⟨hwf, hm⟩ := h.envW g (ret := 0)
  refine exec_at (infix_of hin hne hp) hx hwf nofun hpc hm fun st' hm' hpc' ↦ ?_
  simp only [WorkTestOk, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hok
  obtain ⟨⟨⟨hmid, hmem⟩, hbx⟩, hkr⟩ := hok
  have hd := hm'.dmem_eq hwf hmem
  have hf := Frame.of_block h.frame hwf hm' hmid slots_le
  have keep (r : Reg64) (hr : r ∈ [.r12, .r13, .r14, .r15, .rbp]) :
      reg st'.data r = reg st.data r :=
    hm'.regs r (.reg r) (by simpa using List.all_eq_true.mp hkr r hr)
  have h' : At m0 st'.data := ⟨hf, by rw [hd]; exact h.same,
    (hm'.regs .rbx _ hbx).trans ((wptr 0).trans (off_zero _)), (keep .r12 (by simp)).trans h.r12,
    (keep .r15 (by simp)).trans h.r15⟩
  have hflag : (SBool.cmp .eq .W64 (.load 0 f 8) (.load 1 w 8)).not.eval (wenv m0 st.data 0) =
      !(c == v) := by
    simp only [SBool.eval, Sym.eval, fload (rest := [(reg m0 .r8, lit% workAreaBytes)]) (ret := 0) hc,
      wload (ret := 0) hv, CmpOp.apply, low_W64, wordCmp]
  simp only [PcOk, hflag] at hpc'
  have hrax := hzero _ hm'
  by_cases he : c = v
  · simp [he] at hpc'
    exact cont _ he h' hd hrax hpc'
  · simp [show (c == v) = false by simpa using he] at hpc'
    rw [hneR he]
    refine Eventually.mono (exit25 hp g (hpc'.trans (lbl_13 hp)) hf) fun out ⟨h1,h2,h3,h4,h5⟩ ↦
      ⟨h1, h2, ?_, by simp [NextAt], by rw [h4, hd]; exact h.same, h5⟩
    unfold OkAl boolRet at hrax ⊢
    rwa [h3]

private theorem compareValue (hp : Placed code k) {a : Region} {m0 : MachineData} (g : Geo a m0)
    {st : MachineState} (h : At m0 st.data) (hpc : st.pc = Host.addrOf (k + b19Offset))
    {s : TState} (hts : TStateAt st.data.dmem (reg m0 .rdi) a s) (c v : EW)
    (hv : NativeRustcVm.EWAt st.data.dmem (off (reg m0 .r8) workBytecodeValueOff) v)
    (hc : NativeRustcVm.EWAt st.data.dmem (off (fb m0) 56) c) :
    Eventually (step1 Host.exe) (Done a m0 (if c == v then some ((), s) else none)) st := by
  obtain ⟨hv0, hv1, hv2⟩ := limbsAt hv
  obtain ⟨hc0, hc1, hc2⟩ := limbsAt hc
  refine guardLimb hp g b19_in_code (by simp [b19]) exit_b19 ok_b19.1 h hpc hc0 hv0
    (fun hne ↦ by have e : c ≠ v := fun e ↦ hne (congrArg EW.c0 e); simp [e]) ?_ ?_
  · intro st' hm'
    unfold OkAl boolRet
    rw [show reg st'.data .rax = _ from hm'.regs .rax _ ok_b19.2]
    rfl
  intro st1 e0 h1 hd1 hz1 hpc1
  refine guardLimb hp g b20_in_code (by simp [b20]) exit_b20 ok_b20.1 h1
    (hpc1.trans (by rw [Nat.add_assoc, b19_next])) (by rw [hd1]; exact hc1) (by rw [hd1]; exact hv1)
    (fun hne ↦ by have e : c ≠ v := fun e ↦ hne (congrArg EW.c1 e); simp [e]) ?_ ?_
  · intro st2 hm2
    unfold OkAl boolRet at hz1 ⊢
    rwa [show reg st2.data .rax = reg st1.data .rax from hm2.regs .rax _ ok_b20.2]
  intro st2 e1 h2 hd2 _ hpc2
  obtain ⟨hwf, hm⟩ := h2.envW g (ret := 0)
  refine exec_at (infix_of b21_in_code (by simp [b21]) hp) exit_b21 hwf nofun
    (hpc2.trans (by rw [Nat.add_assoc, b20_next])) hm fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hmid, hmem, hrax⟩ := ok_b21
  have hf := Frame.of_block h2.frame hwf hm3 hmid slots_le
  have hd := (hm3.dmem_eq hwf hmem).trans (hd2.trans hd1)
  have e : c = v ↔ c.c2 = v.c2 := by
    constructor
    · exact congrArg EW.c2
    · cases c; cases v; simp_all
  simp only [PcOk] at hpc3
  refine Eventually.mono (exit25 hp g (hpc3.trans (lbl_13 hp)) hf)
    fun out ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, ?_, ?_, by rw [h4, hd]; exact h.same, h5⟩
  · unfold OkAl boolRet
    rw [h3, show reg st3.data .rax = _ from hm3.regs .rax _ hrax]
    have lc := fload (rest := [(reg m0 .r8, lit% workAreaBytes)]) (ret := 0) (d := st2.data)
      (show NativeRustcVm.WordAt st2.data.dmem (off (fb m0) 72) c.c2 by rw [hd2, hd1]; exact hc2)
    have lv := wload (ret := 0) (d := st2.data)
      (show NativeRustcVm.WordAt st2.data.dmem (off (reg m0 .r8) (workBytecodeValueOff + 16)) v.c2 by
        rw [hd2, hd1]; exact hv2)
    simp only [raxSym, Sym.eval, SBool.eval, lc, lv, CmpOp.apply, low_W64, wordCmp]
    rw [sete_okAl]
    have hcmp : (c.c2 == v.c2) = (c == v) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, e]
    rw [hcmp]
    cases c == v <;> rfl
  · intro x s' hx
    split at hx
    · cases hx
      rw [h4, hd]
      exact hts
    · cases hx

/-- Unpack the evaluator’s optional result and compare all three limbs. -/
theorem evalResult (hp : Placed code k) {a : Region} {m0 : MachineData} (g : Geo a m0)
    {st : MachineState} (h : At m0 st.data 24) (hpc : st.pc = Host.addrOf (k + b18Offset))
    {s : TState} (hts : TStateAt st.data.dmem (reg m0 .rdi) a s) (v : EW) (ev : Option EW)
    (hout : OptEWAt st.data.dmem (off (fb m0) 48) ev)
    (hv : NativeRustcVm.EWAt st.data.dmem (off (reg m0 .r8) workBytecodeValueOff) v) :
    Eventually (step1 Host.exe) (Done a m0 (ev.bind fun c ↦ if c == v then some ((), s) else none))
      st := by
  obtain ⟨hwf, hm⟩ := h.env g (ret := 0)
  refine exec_at (infix_of b18_in_code (by simp [b18]) hp) exit_b18 hwf nofun hpc hm
    fun st' hm' hpc' ↦ ?_
  obtain ⟨h', hd, -⟩ := h.block g hm' ok_b18
  simp only [PcOk] at hpc'
  have htag : ∀ w : UInt64, (w = 0 ∨ w = 1) →
      NativeRustcVm.WordAt st.data.dmem (off (fb m0) 48) w →
      (SBool.cmp .eq .W32 (.load 0 48 4) (.lit 1)).not.eval
        (frameEnv m0 st.data 128 [] (fun _ ↦ 0) 0) = !(w == 1) := fun w hw hwa ↦ by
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
    rw [off_off] at hc
    have hnext : st'.pc = Host.addrOf (k + b19Offset) := by
      simpa only [show (!(1 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        Nat.add_assoc, b18_next] using hpc'
    exact compareValue hp g h' hnext (by rw [hd]; exact hts) c v (by rw [hd]; exact hv)
      (by rw [hd]; exact hc)

end

end NativeRustcVmX64.Top.VerifyExecution
