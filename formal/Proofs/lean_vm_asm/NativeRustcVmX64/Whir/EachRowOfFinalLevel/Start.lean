module

public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.Basic

/-! The iterator's exact end test and the common ABI-preserving return. -/

namespace NativeRustcVmX64.Whir.EachRowOfFinalLevel

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Vm.EachRowOfFinalLevel
open NativeRustcVm (Region)

set_option linter.concreteInstances false

public section
open NativeRustcVmX64.Transcript (infix_of)

variable [Host] {a : Region} {q : BitVec 64} {rows : RowsW} {mu k j : Nat} {m0 m : MachineData}

theorem bytes_bound (h : EachRowFinalPre a q rows mu m0) : 8 * (qsOf m0).size < 2 ^ 64 := by
  have hn := (pre_sin h).1.2
  have ha := (pre_sin h).2
  have hs := (lay h).sp
  have hh := (lay h).baseN
  unfold NoWrap at hn
  unfold OffStack Apart at ha
  rw [hh] at ha
  rw [qs_size]
  have := (rspOf m0).isLt
  omega

theorem end_test (h : EachRowFinalPre a q rows mu m0) (hj : j ≤ (qsOf m0).size) :
    (qBytes (reg m0 .rdx).toNat == qBytes j) = decide (j = (qsOf m0).size) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, ← qs_size (m0 := m0)]
  have hn := bytes_bound h
  constructor
  · intro he
    have e := congrArg BitVec.toNat he
    simp only [qBytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : 8 * j < 2 ^ 64)] at e
    omega
  · intro he; rw [he]

omit [Host] in
theorem checked_all (hi : Iter rows mu m0 j m) (hj : j = (qsOf m0).size) :
    eachRowFinal (reg m0 .rdi).toNat mu (alphasOf m0) (foldedOf m0) (qsOf m0) rows = true := by
  rw [EachRow.eachRowFinal_eq, Array.all_eq_true]
  exact fun i h ↦ hi.checked i h (by omega)

omit [Host] in
theorem rejected {j : Nat} (hj : j < (qsOf m0).size) (he : okOf rows mu m0 (qsOf m0)[j] = false) :
    eachRowFinal (reg m0 .rdi).toNat mu (alphasOf m0) (foldedOf m0) (qsOf m0) rows = false := by
  rw [EachRow.eachRowFinal_eq]
  apply Bool.eq_false_iff.mpr
  intro h
  rw [Array.all_eq_true] at h
  exact Bool.false_ne_true (by simpa only [he] using h j hj)

omit [Host] in
private theorem merge8_toNat (x v : BitVec 64) :
    (BinOp.merge.apply .W8 x v).toNat % 256 = v.toNat % 256 := by
  show (((x.extractLsb' 8 (64 - 8)) ++ (v.setWidth 8)).setWidth 64).toNat % 256 = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_append, BitVec.toNat_setWidth]
  have hv : v.toNat % 2 ^ 8 < 2 ^ 8 := Nat.mod_lt _ (by native_decide)
  rw [← Nat.shiftLeft_add_eq_or_of_lt hv, Nat.shiftLeft_eq,
    Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 2 ^ 64)]
  omega

/-- The shared epilogue returns true only for the exhausted byte cursor. -/
theorem finish (h : EachRowFinalPre a q rows mu m0) (hp : Placed code k) (hf : FR m0 8 m)
    (low : Low m0 m.dmem) (hj : j ≤ (qsOf m0).size) (h14 : reg m .r14 = qBytes j)
    (hv : eachRowFinal (reg m0 .rdi).toNat mu (alphasOf m0) (foldedOf m0) (qsOf m0) rows =
      decide (j = (qsOf m0).size)) :
    Eventually (step1 Host.exe) (Done rows mu m0) ⟨m, Host.addrOf (k + b13Offset)⟩ := by
  have hl := lay h
  obtain ⟨hwf, hm⟩ := frame_env (ret := 0) hl hf
  refine exec_at (infix_of b13_in_code (by simp [b13]) hp) run_b13 hwf nofun rfl hm fun st hm' hpc ↦ ?_
  obtain ⟨hpc', hrsp, hsv, hs⟩ := hf.exit hl hwf hm' hpc (by native_decide) (by native_decide)
    (by intro r h; cases r <;> simp_all [calleeSaved, slots]) (by native_decide) (by intro j hj h; cases h)
  refine .done _ ⟨hpc', hrsp, ?_, ?_, hsv⟩
  · unfold OkAl boolRet
    change (reg st.data .rax).toNat % 256 = (okWord (eachRowFinal (reg m0 .rdi).toNat mu
      (alphasOf m0) (foldedOf m0) (qsOf m0) rows)).toNat
    rw [rv hm' (r := .rax) (v := .bin .merge .W8 (.reg .rax)
      (.ite (.cmp .eq .W64 (.load 0 8 8) (.reg .r14)) (.lit 1) (.lit 0))) rfl]
    have he : (EnvF m0 m [] 0).load 0 8 8 = qBytes (reg m0 .rdx).toNat :=
      NativeRustcVmX64.Arrays.load_word (low (8, qBytes (reg m0 .rdx).toNat) (by simp))
    simp only [Sym.eval, SBool.eval, Env.ofMachine_regs, CmpOp.apply, low_W64, he, h14]
    rw [merge8_toNat, end_test h hj, hv]
    by_cases h : j = (qsOf m0).size <;> simp [h, okWord]
  · exact fun p hp ↦ hs p fun h ↦ h.elim (fun h ↦ hp (.inr h)) False.elim

/-- The exit for a failed leaf or residual comparison does not advance the cursor. -/
theorem finish_bad (h : EachRowFinalPre a q rows mu m0) (hp : Placed code k) (hf : FR m0 8 m)
    (low : Low m0 m.dmem) (hj : j < (qsOf m0).size) (h14 : reg m .r14 = qBytes j)
    (he : okOf rows mu m0 (qsOf m0)[j] = false) :
    Eventually (step1 Host.exe) (Done rows mu m0) ⟨m, Host.addrOf (k + b13Offset)⟩ :=
  finish h hp hf low (Nat.le_of_lt hj) h14 (by rw [rejected hj he]; simp [Nat.ne_of_lt hj])

/-- A no-write branch preserves the frame, leaving the choice of edge to the caller. -/
theorem branch {ds : List Directive} {i : Nat} {T : SState} {c : SBool} {l : Label} {R : MachineState → Prop}
    (hl : EachRow.Lay m0 F A N) (hf : FR m0 8 m) (hcode : ds.IsInfixAt Host.prog i)
    (hx : exec ds frameS = some (T, .cond c l)) (hmem : T.mem = [])
    (hsp : T.reg .rsp = some (.ptr 0 8))
    (cont : ∀ (st : MachineState), FR m0 8 st.data → st.data.dmem = m.dmem → Match (EnvF m0 m [] 0) T st.data →
      st.pc = (if c.eval (EnvF m0 m [] 0) then Labels.label l else Host.addrOf (i + ds.length)) →
      Eventually (step1 Host.exe) R st) : Eventually (step1 Host.exe) R ⟨m, Host.addrOf i⟩ := by
  obtain ⟨hwf, hm⟩ := frame_env (ret := 0) hl hf
  refine exec_at hcode hx hwf nofun rfl hm fun st hm' hpc ↦ ?_
  exact cont st (hf.ofBlock hwf hm' hmem hsp) (hm'.dmem_eq hwf hmem) hm' hpc

/-- At the loop head, a live query has its byte offset in R14; exhaustion returns success. -/
theorem start (h : EachRowFinalPre a q rows mu m0) (hp : Placed code k) (hi : Iter rows mu m0 j m)
    (cont : ∀ m', FR m0 8 m' → Low m0 m'.dmem → reg m' .r14 = qBytes j → reg m' .r15 = loc m0 1936 →
      j < (qsOf m0).size → Eventually (step1 Host.exe) (Done rows mu m0) ⟨m', Host.addrOf (k + b3Offset)⟩) :
    Eventually (step1 Host.exe) (Done rows mu m0) ⟨m, Host.addrOf (k + b2Offset)⟩ := by
  have hex : exec b2 frameS = some (after b2 frameS,
      .cond (.cmp .eq .W64 (.load 0 8 8) (.reg .rax)) label_7) := after_eq run_b2 ▸ run_b2
  refine branch (lay h) hi.fr (infix_of b2_in_code (by simp [b2]) hp) hex
    rfl rfl fun st hf hd hm hpc ↦ ?_
  have hl' : Low m0 st.data.dmem := hd.symm ▸ hi.low
  have h14 : reg st.data .r14 = qBytes j :=
    (rv hm (r := .r14) (v := .reg .rax) (by rw [after_eq run_b2]; rfl)).trans hi.rax
  have h15 : reg st.data .r15 = loc m0 1936 :=
    (rv hm (r := .r15) (v := .reg .r15) (by rw [after_eq run_b2]; rfl)).trans hi.r15
  have he : (EnvF m0 m [] 0).load 0 8 8 = qBytes (reg m0 .rdx).toNat :=
    NativeRustcVmX64.Arrays.load_word (hi.low (8, qBytes (reg m0 .rdx).toNat) (by simp))
  simp only [SBool.eval, Sym.eval, Env.ofMachine_regs, CmpOp.apply, low_W64, he, hi.rax, end_test h hi.bound] at hpc
  by_cases hj : j = (qsOf m0).size
  · simp only [hj, decide_true, ite_true, hp.label label_7_at] at hpc
    obtain ⟨dm, pc⟩ := st
    change pc = _ at hpc
    subst pc
    exact finish h hp hf hl' hi.bound h14 (by simp [checked_all hi hj, hj])
  · simp only [hj, decide_false, Bool.false_eq_true, ite_false, Nat.add_assoc, b2_next] at hpc
    obtain ⟨dm, pc⟩ := st
    change pc = _ at hpc
    subst pc
    exact cont dm hf hl' h14 h15 (by have := hi.bound; omega)

end
end NativeRustcVmX64.Whir.EachRowOfFinalLevel
