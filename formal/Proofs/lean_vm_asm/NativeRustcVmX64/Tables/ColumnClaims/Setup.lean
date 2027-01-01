module

public import NativeRustcVmX64.Tables.ColumnClaims.Exit

/-!
# Table setup on x86-64

The count block skips an empty table. Otherwise the point block sets the loop registers and
computes the end pointer from the values' start and byte count.
-/

namespace NativeRustcVmX64.Tables.ColumnClaims

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Tables NativeRustcVmX64.Arrays
open NativeRustcVmX64.Field NativeRustcVmX64.Tables
open NativeRustcVm.Layout (claimsBytes ClaimsWAt)
open NativeRustcVm (wordOf)

public section
variable {ev : Array (Array EW × Array EW)} {cs : Array ColumnClaimW} {m0 : MachineData}

section
variable [Labels]

abbrev EvalEnv (m0 st : MachineData) : Env :=
  Env.ofMachine st [(stackBelow m0 F, F + 8), (reg m0 .rdi, lit% tableEvalsBytes)]

theorem evalEnv_wf (hpre : TableColumnClaimsPre ev cs m0) {st : MachineData} (hb : Bd m0 st) :
    (EvalEnv m0 st).WF := by
  obtain ⟨hS, ⟨hE, hO, -⟩, -⟩ := pre_parts hpre
  have hF := F_le
  have hs := hS.1
  have hap : Apart (stackBelow m0 F) (F + 8) (reg m0 .rdi) tableEvalsBytes := by
    unfold OffStack Apart at hO
    unfold Apart
    rw [stackBelow_toNat (by omega)]
    rw [stackBelow_toNat hs] at hO
    omega
  rw [tableEvalsBytes_eq] at hE hap
  exact wf_two (stackOk_mono hS hF) hb.kept ⟨fun i hi ↦ hb.kept _ (hE.1 i hi), hE.2⟩ hap

omit [Labels] in
theorem evalEnv_load {st : MachineData} (o : Nat) :
    (EvalEnv m0 st).load 1 o 8 = (wordOf st.dmem (reg m0 .rdi + BitVec.ofNat 64 o)).toBitVec := by
  rw [load8_eq, Env.base_eq (b := reg m0 .rdi) (n := lit% tableEvalsBytes) rfl, Env.ofMachine_mem0]

theorem evalEnv_fw {st : MachineData} (o : Nat) : (Sym.load 0 o 8).eval (EvalEnv m0 st) = fw m0 st o := by
  rw [eval_load, load8_eq, Env.base_eq (b := stackBelow m0 F) (n := F + 8) rfl, Env.ofMachine_mem0]
  rfl

theorem evalEnv_match {st : MachineData} (hf : FrameAt m0 st) :
    Match (EvalEnv m0 st) (evalS evPtr) st :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf.body.rsp, trivial⟩ trivial trivial
    ⟨by
      show evPtr.eval (EvalEnv m0 st) = _
      rw [evalEnv_fw, hf.evals]
      simp, trivial⟩

private theorem addE_eval (env : Env) (x : Sym) (o : Nat) (sw : Bool) :
    (addE x o sw).eval env = x.eval env + BitVec.ofNat 64 o := by
  cases sw
  · simp only [addE, Bool.false_eq_true, ↓reduceIte, eval_add, eval_lit]
  · simp only [addE, ↓reduceIte, eval_add, eval_lit]; exact BitVec.add_comm _ _

private theorem ltW_eval {env : Env} {o b v : Nat} (hv : env.load 1 o 8 = BitVec.ofNat 64 v)
    (hlt : v < b) (hb : b < 2 ^ 64) : (ltW o b).eval env = true := by
  simp only [ltW, SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Sym.eval, hv, BitVec.toNat_ofNat,
    decide_eq_true_eq, show Width.W64.bits = 64 from rfl]
  omega

theorem valBytes_eval {env : Env} {t n : Nat} (hc : env.load 1 (lit% tableEvalBytes * t + 728) 8 = BitVec.ofNat 64 n)
    (hn : n ≤ lit% widthCap) : (valBytes t).eval env = BitVec.ofNat 64 (24 * n) := by
  have hlt := ltW_eval hc (show n < lit% (widthCap + 1) by omega) (by decide)
  simp only [valBytes, Sym.eval, hlt, ↓reduceIte]
  change env.load 1 (lit% tableEvalBytes * t + 728) 8 * 8 + env.load 1 (lit% tableEvalBytes * t + 728) 8 * 8 * 2 = _
  rw [hc]
  calc
    _ = BitVec.ofNat 64 n * 24 := by ring
    _ = _ := by
      change BitVec.ofNat 64 n * BitVec.ofNat 64 24 = _
      rw [← BitVec.ofNat_mul, Nat.mul_comm n]

theorem emptyTest_eval {env : Env} {t n : Nat} (hc : env.load 1 (lit% tableEvalBytes * t + 728) 8 = BitVec.ofNat 64 n)
    (hn : n ≤ lit% widthCap) : (emptyTest t).eval env = decide (n = 0) := by
  rw [emptyTest, eval_test, valBytes_eval hc hn, ofNat_beq (by omega) (by decide)]
  simp

structure CountAt (ev : Array (Array EW × Array EW)) (m0 : MachineData) (R : Regs) (t : Nat)
    (st : MachineData) : Prop where
  frame : FrameAt m0 st
  a : reg st R.a = valAddr m0 t
  n : reg st R.n = BitVec.ofNat 64 (24 * cnt ev t)
  last : R = .last → reg st .rsi = reg m0 .rdi ∧ (reg st .rbp).toNat % 256 = 1

theorem valueStart_eval {env : Env} {x : Sym} {t n : Nat} {R : Regs}
    (hx : x.eval env = reg m0 .rdi) (hc : env.load 1 (lit% tableEvalBytes * t + 728) 8 = BitVec.ofNat 64 n)
    (hn : n ≤ lit% widthCap) : (valueStart R t x).eval env = valAddr m0 t := by
  have hlt := ltW_eval hc (show n < lit% (widthCap + 1) by omega) (by decide)
  have he : lit% tableEvalBytes * t + 736 - 8 = lit% tableEvalBytes * t + 728 := by omega
  cases R <;> simp only [valueStart, he, Sym.eval, SBool.eval, hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
    rw [addE_eval, hx, valAddr]

theorem count_regs {R : Regs} {t : Nat} {x : Sym} {env : Env} {S : SState} {st : MachineData}
    (hs : CountRegs R t x S) (hm : Match env S st) (hf : FrameAt m0 st)
    (hx : x.eval env = reg m0 .rdi) (he : R = .last → evPtr.eval env = reg m0 .rdi)
    (hc : env.load 1 (lit% tableEvalBytes * t + 728) 8 = BitVec.ofNat 64 (cnt ev t))
    (hn : cnt ev t ≤ lit% widthCap) : CountAt ev m0 R t st := by
  have ha := hm.regs _ _ (hs (R.a, valueStart R t x) (by simp))
  have hb := hm.regs _ _ (hs (R.n, valBytes t) (by simp))
  refine ⟨hf, ha.trans (valueStart_eval hx hc hn), hb.trans (valBytes_eval hc hn), ?_⟩
  intro h; subst R
  refine ⟨(hm.regs _ _ (hs (.rsi, evPtr) (by simp))).trans (he rfl), ?_⟩
  rw [show reg st .rbp = _ from hm.regs _ _ (hs (.rbp, .bin .merge .W8 (.reg .rbp) (.lit 1)) (by simp))]
  exact NativeRustcVmX64.Transcript.merge_one_mod _

end

variable [Host]

theorem count_step {R : Regs} {t : Nat} {pc next : Int64} {lEnd : Label}
    (code : PlacedStep (evalS evPtr) (.cond (emptyTest t) lEnd) (CountOk R t) pc next)
    (hpre : TableColumnClaimsPre ev cs m0) (ht : t < 6) {st : MachineState}
    (hpc : st.pc = pc) (hf : FrameAt m0 st.data) {Q : MachineState → Prop}
    (cont : ∀ st', CountAt ev m0 R t st'.data → st'.data.dmem = st.data.dmem →
      st'.pc = (if cnt ev t = 0 then Labels.label lEnd else next) →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hwf := evalEnv_wf hpre hf.body
  have hc : (EvalEnv m0 st.data).load 1 (lit% tableEvalBytes * t + 728) 8 = BitVec.ofNat 64 (cnt ev t) := by
    rw [evalEnv_load]; exact cnt_word hpre (same_ev hpre hf.body) ht
  have hn := cnt_le hpre ht
  refine code.run hwf (fun _ h ↦ by cases h) (evalEnv_match hf) hpc
    fun st' _ hm ⟨hr, hmem⟩ hpc' ↦ ?_
  have hd := hm.dmem_eq hwf hmem
  have hsp : rspOf st'.data = rspOf st.data :=
    (hm.regs _ _ (hr (.rsp, .ptr 0 8) (by simp))).trans hf.body.rsp.symm
  have he : evPtr.eval (EvalEnv m0 st.data) = reg m0 .rdi := (evalEnv_fw _).trans hf.evals
  refine cont st' (count_regs hr hm (hf.congr hsp hd) he (fun _ ↦ he) hc hn) hd ?_
  simp only [PcOk, emptyTest_eval hc hn, decide_eq_true_eq] at hpc'
  exact hpc'

theorem point_step {R : Regs} {t : Nat} {pc next : Int64} {lLoop : Label}
    (code : PlacedStep (PointS R) (.jump lLoop) (PointOk R t) pc next)
    (hpre : TableColumnClaimsPre ev cs m0) (ht : t < 6) {st : MachineState}
    (hpc : st.pc = pc) (hc : CountAt ev m0 R t st.data)
    (hcl : ClaimsWAt st.data.dmem (reg m0 .rsi) (cs ++ (pre ev t 0).toArray)) {Q : MachineState → Prop}
    (cont : ∀ st', st'.pc = Labels.label lLoop → LoopAt ev cs m0 R t 0 st'.data →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  let env := EvalEnv m0 st.data
  have he : evPtr.eval env = reg m0 .rdi := (evalEnv_fw _).trans hc.frame.evals
  have hwf := evalEnv_wf hpre hc.frame.body
  have hm : Match env (PointS R) st.data := by
    by_cases h : R = .last
    · unfold PointS; rw [ite_eq_left h]
      exact match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hc.frame.body.rsp, (hc.last h).1.trans he.symm, trivial⟩
        trivial trivial ⟨by
          show evPtr.eval env = _
          rw [he]; simp, trivial⟩
    · unfold PointS; rw [ite_eq_right h]; exact evalEnv_match hc.frame
  have hlen : env.load 1 (lit% tableEvalBytes * t) 8 = BitVec.ofNat 64 (plen ev t) := by
    rw [show env = EvalEnv m0 st.data from rfl, evalEnv_load]; exact plen_word hpre (same_ev hpre hc.frame.body) ht
  have hlt := ltW_eval hlen (show plen ev t < 31 by have := plen_le hpre ht; omega) (by decide)
  refine code.run hwf (fun _ h ↦ by cases h) hm hpc fun st' _ hm' ⟨hr, hmem⟩ hpc' ↦ ?_
  have hd := hm'.dmem_eq hwf hmem
  have hsp : rspOf st'.data = rspOf st.data :=
    (hm'.regs _ _ (hr (.rsp, .ptr 0 8) (by simp))).trans hc.frame.body.rsp.symm
  have ha := hm'.regs _ _ (hr (R.a, .reg R.a) (by simp))
  have hn : reg st'.data R.n = reg st.data R.n := hm'.regs _ _ (hr (R.n, .reg R.n) (by simp))
  have hp : reg st'.data R.p = (pointStart R t).eval env := hm'.regs _ _ (hr (R.p, pointStart R t) (by simp))
  let l := Sym.ite (ltW (lit% tableEvalBytes * t) 31).not (.lit 0) (.load 1 (lit% tableEvalBytes * t) 8)
  have hl : reg st'.data R.l = l.eval env := hm'.regs _ _ (hr (R.l, l) (by simp [l]))
  have hi := hm'.regs _ _ (hr (R.c, .lit 0) (by simp))
  refine cont st' hpc' ⟨⟨hc.frame.congr hsp hd, ?_, ?_, ?_, ?_, hi, ?_⟩, by rw [hd]; exact hcl⟩
  · rw [Nat.mul_zero, add_ofNat_zero]; exact ha.trans hc.a
  · rw [Nat.sub_zero]; exact hn.trans hc.n
  · rw [hp, pointStart]
    by_cases h : R = .direct
    · rw [ite_eq_left h]
      simp only [Sym.eval, SBool.eval, hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [addE_eval, he, ptAddr]
    · rw [ite_eq_right h]
      simp only [Sym.eval, hlt, ↓reduceIte]
      rw [addE_eval, he, ptAddr]
  · rw [hl]
    dsimp only [l]
    simp only [Sym.eval, SBool.eval, hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hlen
  · cases R
    · trivial
    · exact hm'.regs _ _ (hr (.rbx, .label (itemLabel .keccakVirtual)) (by simp))
    · exact hm'.regs _ _ (hr (.rbx, .label (itemLabel .keccakVirtual)) (by simp))
    · simp only [Extra]
      rw [show reg st'.data .rbp = reg st.data .rbp from hm'.regs _ _ (hr (.rbp, .reg .rbp) (by simp))]
      exact (hc.last rfl).2

end

end NativeRustcVmX64.Tables.ColumnClaims
