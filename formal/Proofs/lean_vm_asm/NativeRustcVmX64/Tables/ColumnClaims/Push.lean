module

public import NativeRustcVmX64.Tables.ColumnClaims.Exit

/-! # The nonvirtual value's `push_claim` call on x86-64 -/

namespace NativeRustcVmX64.Tables.ColumnClaims

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Tables NativeRustcVmX64.Arrays
open NativeRustcVmX64.Field NativeRustcVmX64.Tables
open NativeRustcVm.Layout (claimsBytes ClaimsWAt claimCap pointCap Same)

public section

variable [Host] {ev : Array (Array EW × Array EW)} {cs : Array ColumnClaimW} {m0 : MachineData}

omit [Host] in
private theorem app_push (cs : Array ColumnClaimW) (l : List ColumnClaimW) (x : ColumnClaimW) :
    cs ++ (l ++ [x]).toArray = (cs ++ l.toArray).push x := by
  apply Array.toList_inj.mp; simp

/-- The nonvirtual path pushes the value by reference, or proves the complete claim list cannot fit. -/
theorem push_step {R : Regs} {t j : Nat} {pc next : Int64}
    (code : PlacedStep (midS F) (.call Vm.PushClaim.entryLabel) (PushOk R (base t)) pc next)
    (hpush : ∀ xs, Spec (Labels.label Vm.PushClaim.entryLabel) (PushClaimPre xs) (PushClaimPost xs))
    (hpre : TableColumnClaimsPre ev cs m0) (ht : t < 6) (hj : j < cnt ev t)
    (hn : isVirtualColumn (base t + j) = false) {st : MachineState} (hpc : st.pc = pc)
    (hL : LoopAt ev cs m0 R t j st.data)
    {Q : MachineState → Prop}
    (cont : ∀ st', st'.pc = next → Cursor ev m0 R t j st'.data →
      (if (reg st'.data .rax).toNat % 256 = 0 then ¬Fits ev cs else
        ClaimsWAt st'.data.dmem (reg m0 .rsi) (cs ++ (pre ev t (j + 1)).toArray)) →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  obtain ⟨hS, -, -, hCR, hCO, -⟩ := pre_parts hpre
  have hplen := plen_le hpre ht
  have hcnt := cnt_le hpre ht
  have hpp := ev_part hpre (o := lit% tableEvalBytes * t + 8) (n := 24 * plen ev t) (by rw [tableEvalsBytes_eq]; omega)
    (by rw [tableEvalsBytes_eq]; omega)
  have hvp := ev_part hpre (o := lit% tableEvalBytes * t + 736 + 24 * j) (n := 24) (by rw [tableEvalsBytes_eq]; omega)
    (by rw [tableEvalsBytes_eq]; omega)
  have hev := ev_part hpre (o := 0) (n := tableEvalsBytes) (by rw [tableEvalsBytes_eq]; decide) (by omega)
  rw [add_ofNat_zero] at hev
  let env := frameEnv m0 st.data F (fun _ ↦ 0) next.toBitVec
  have hwf : env.WF := hL.frame.body.wf hS F_le
  have hm : Match env (midS F) st.data := hL.frame.body.mid_match
  refine code.run hwf (fun _ _ ↦ rfl) hm hpc fun st1 _ hm1 ⟨hr, hk, hw⟩ hpc1 ↦ ?_
  have hsp := hr (.rsp, .ptr 0 0) (by simp)
  have hrsp : rspOf st1.data = stackBelow m0 F := by
    show reg st1.data .rsp = _
    rw [show reg st1.data .rsp = _ from hm1.regs _ _ hsp]
    simp [Sym.eval, env]
  have hc : clPtr.eval env = reg m0 .rsi := by
    rw [show clPtr = .load 0 24 8 from rfl, eval_load, load8_eq,
      Env.base_eq (b := stackBelow m0 F) (n := F + 8) rfl, Env.ofMachine_mem0]
    exact hL.frame.claims
  have hdi : reg st1.data .rdi = reg m0 .rsi := (hm1.regs _ _ (hr (.rdi, clPtr) (by simp))).trans hc
  have hsi : (reg st1.data .rsi).toNat = base t + j := by
    rw [show reg st1.data .rsi = _ from hm1.regs _ _ (hr (.rsi, callColumn R (base t)) (by simp)),
      callColumn, eval_add, eval_reg, eval_lit, Env.ofMachine_regs]
    show (reg st.data R.c + _).toNat = _
    rw [hL.c, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
    have hb := @base_lt t
    omega
  have hdx : reg st1.data .rdx = ptAddr m0 t := (hm1.regs _ _ (hr (.rdx, .reg R.p) (by simp))).trans hL.p
  have hcx : (reg st1.data .rcx).toNat = plen ev t := by
    rw [show reg st1.data .rcx = reg st.data R.l from hm1.regs _ _ (hr (.rcx, .reg R.l) (by simp)),
      hL.l, BitVec.toNat_ofNat]
    omega
  have h8 : reg st1.data .r8 = valAddr m0 t + BitVec.ofNat 64 (24 * j) :=
    (hm1.regs _ _ (hr (.r8, .reg R.a) (by simp))).trans hL.a
  have hvAddr : valAddr m0 t + BitVec.ofNat 64 (24 * j) =
      reg m0 .rdi + BitVec.ofNat 64 (lit% tableEvalBytes * t + 736 + 24 * j) := by
    rw [valAddr, addr_add]
  have hkept : Kept m0.dmem st1.data.dmem := fun p h ↦ hm1.kept hwf p (hL.frame.body.kept p h)
  have hnf : ∀ {x : BitVec 64} {n : Nat}, NoWrap x n → OffStack m0 x n N → ∀ p, InRange x n p →
      st1.data.dmem.get? p = st.data.dmem.get? p := fun hnw hO p hp ↦
    frame_keep hwf hm1 (by decide) hw fun hi ↦ not_frame hS F_le hnw hO hp
      (by unfold InRange at hi ⊢; omega)
  have hsm : Same m0.dmem st1.data.dmem (reg m0 .rdi) tableEvalsBytes := fun i hi ↦ by
    rw [hnf hev.1.2 hev.2.1 _ (NativeRustcVm.inRange_add hi (by have := hev.1.2; unfold NoWrap at this; omega))]
    exact same_ev hpre hL.frame.body i hi
  let xs := cs ++ (pre ev t j).toArray
  have hjc : j < (claimsOf ev t).length := by rw [length_claimsOf]; exact hj
  have hsize : xs.size = cs.size + (pre ev t j).length := by simp [xs]
  have hstrict := length_pre_lt ht hjc (size_ev hpre) hn
  refine Body.call (hpush xs) hL.frame.body hS frame_push_le (by decide : 8 ≤ F)
    (fun p hp ↦ ⟨(slots_ok p hp).1.trans' (by decide), (slots_ok p hp).2⟩)
    (fun p hp ↦ not_frame hS F_le hCR.2 hCO hp) hwf hm hm1 hpc1
    (by rw [freeRegs_slots]; rfl) hsp hw (fun hst ↦ ?_) (fun m' hq ↦ ?_)
    fun st2 hpc2 hb2 hpost hsv hfr ↦ ?_
  · refine ⟨hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdi]
      exact NativeRustcVm.Tables.ClaimsWAt.of_same hL.claims fun i hi ↦
        hnf hCR.2 hCO _ (NativeRustcVm.inRange_add hi (by have := hCR.2; unfold NoWrap at this; omega))
    · rw [hdi]; exact ⟨fun i hi ↦ hkept _ (hCR.1 i hi), hCR.2⟩
    · rw [hdi]; exact offStack_callee hS hCO hrsp frame_push_le
    · show Readable _ _ (24 * (reg st1.data .rcx).toNat) ∧
        OffStack _ _ (24 * (reg st1.data .rcx).toNat) _
      rw [hdx, hcx]
      exact ⟨⟨fun i hi ↦ hkept _ (hpp.1.1 i hi), hpp.1.2⟩, offStack_callee hS hpp.2.1 hrsp frame_push_le⟩
    · rw [hdi, hdx, hcx]; exact apart_symm hpp.2.2
    · rw [h8, hvAddr]
      exact ⟨fun i hi ↦ hkept _ (hvp.1.1 i hi), hvp.1.2,
        offStack_callee hS hvp.2.1 hrsp frame_push_le⟩
    · rw [hdi, h8, hvAddr]; exact apart_symm hvp.2.2
  · exact ⟨fun p hp ↦ hq.2.1 p fun h ↦ hp (by rw [hdi] at h; exact h), hq.2.2⟩
  have hframe (o : Nat) (ho : 8 ≤ o) (hi : o + 8 ≤ F + 8) : fw m0 st2.data o = fw m0 st.data o := by
    apply fw_congr
    intro i hi'
    rw [hfr _ (by omega)]
    exact frame_keep hwf hm1 (by decide) hw
      (not_inRange_above (k := 8) (by omega) (by have := frame_noWrap (stackOk_mono hS F_le); omega))
  have hL2 : Cursor ev m0 R t j st2.data :=
    hL.toCursor.congr (fun r hr ↦ (hsv r hr).trans (hk.reg_eq hm1 (by
      intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h <;> subst r <;> contradiction)))
      ⟨hb2, (hframe 16 (by decide) (by decide)).trans hL.frame.evals,
        (hframe 24 (by decide) (by decide)).trans hL.frame.claims⟩
  refine cont st2 hpc2 hL2 ?_
  obtain ⟨hres, -, -⟩ := hpost
  rw [hdi, hcx] at hres
  have hpl : plen ev t ≤ pointCap := by unfold pointCap; omega
  by_cases hfit : xs.size < claimCap
  · simp only [hfit, hpl, and_self, ↓reduceIte] at hres
    obtain ⟨hal, hcl⟩ := hres
    have hal' : (reg st2.data .rax).toNat % 256 ≠ 0 := by
      unfold boolRet at hal; rw [hal]; decide
    rw [ite_eq_right hal', pre_succ t j hjc, show isVirtualColumn (globalColumnBasesW.getD t 0 + j) = false from hn]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [app_push, getElem_claimsOf]
    convert hcl using 3
    · exact hsi.symm
    · unfold slice
      rw [hdx, hcx, point_eq hpre hsm ht]
      rfl
    · rw [h8, val_eq hpre hsm ht hj]
      rfl
  · simp only [hfit, false_and, ↓reduceIte] at hres
    have hal : (reg st2.data .rax).toNat % 256 = 0 := hres
    rw [ite_eq_left hal]
    unfold Fits
    omega

end

end NativeRustcVmX64.Tables.ColumnClaims
