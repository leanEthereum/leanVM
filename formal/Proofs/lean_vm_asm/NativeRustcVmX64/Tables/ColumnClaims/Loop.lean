module

public import NativeRustcVmX64.Tables.ColumnClaims.Filter
public import NativeRustcVmX64.Tables.ColumnClaims.Push

/-! # The unrolled table loops on x86-64 -/

namespace NativeRustcVmX64.Tables.ColumnClaims

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Tables NativeRustcVmX64.Arrays
open NativeRustcVmX64.Field NativeRustcVmX64.Tables
open NativeRustcVm.Layout (ClaimsWAt)

public section

variable [Host] {ev : Array (Array EW × Array EW)} {cs : Array ColumnClaimW} {m0 : MachineData}

/-- The placed blocks of one table's loop. The guard's out-of-range branch and the bitmap's zero
branch both call `push_claim`; the nonzero branch skips the call and advances the same cursor. -/
structure LoopCode (R : Regs) (t : Nat) (lLoop lPush lAdv lEnd lFail : Label)
    (bitPc skipPc skipNext callNext : Int64) : Prop where
  guard : PlacedStep regsS (.cond (overBitmap R (base t)) lPush) (NoWrite []) (Kraken.Labels.label! lLoop) bitPc
  bitmap : PlacedStep (BitmapS R (base t)) (.cond bitmapZero lPush) (NoWrite [.rax]) bitPc skipPc
  skip : PlacedStep regsS (.jump lAdv) (NoWrite []) skipPc skipNext
  push : PlacedStep (midS F) (.call Vm.PushClaim.entryLabel) (PushOk R (base t)) (Kraken.Labels.label! lPush) callNext
  check : PlacedStep regsS (.cond failed lFail) (NoWrite []) callNext (Kraken.Labels.label! lAdv)
  advance : PlacedStep regsS (.cond (atEnd R) lEnd) (AdvanceOk R) (Kraken.Labels.label! lAdv) (Kraken.Labels.label! lLoop)

private theorem failed_eval (st : MachineData) : failed.eval (Env.ofMachine st []) =
    decide ((reg st .rax).toNat % 256 = 0) := by
  simp only [failed, SBool.eval, Sym.eval]
  rw [NativeRustcVmX64.Sumcheck.testAl_eq]
  rfl

/-- Advance after either a successful push or a skipped virtual value. -/
private theorem advance_step {R : Regs} {t j : Nat} {pc next : Int64} {lEnd : Label}
    (code : PlacedStep regsS (.cond (atEnd R) lEnd) (AdvanceOk R) pc next)
    (hpre : TableColumnClaimsPre ev cs m0) (ht : t < 6) (hj : j < cnt ev t)
    {st : MachineState} (hpc : st.pc = pc) (hcur : Cursor ev m0 R t j st.data)
    (hcl : ClaimsWAt st.data.dmem (reg m0 .rsi) (cs ++ (pre ev t (j + 1)).toArray))
    {Q : MachineState → Prop}
    (cont : ∀ st', LoopAt ev cs m0 R t (j + 1) st'.data →
      st'.pc = (if j + 1 = cnt ev t then Kraken.Labels.label! lEnd else next) →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  let env := Env.ofMachine st.data []
  have hcnt := cnt_le hpre ht
  have hax : (nextValue R).eval env = valAddr m0 t + BitVec.ofNat 64 (24 * (j + 1)) := by
    rw [nextValue, eval_add, eval_lit, eval_reg, Env.ofMachine_regs]
    show _ + reg st.data R.a = _
    rw [hcur.a, BitVec.add_comm (BitVec.ofNat 64 24), BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [show 24 * j + 24 = 24 * (j + 1) by omega]
  have hbytes : (nextBytes R).eval env = BitVec.ofNat 64 (24 * (cnt ev t - (j + 1))) := by
    rw [nextBytes, eval_add, eval_lit, eval_reg, Env.ofMachine_regs]
    change BitVec.ofNat 64 (2 ^ 64 - 24) + reg st.data R.n = _
    rw [hcur.remaining, ← BitVec.ofNat_add]
    rw [show 2 ^ 64 - 24 + 24 * (cnt ev t - j) = 2 ^ 64 + 24 * (cnt ev t - (j + 1)) by omega,
      BitVec.ofNat_add]
    exact BitVec.zero_add _
  have hend : (atEnd R).eval env = decide (j + 1 = cnt ev t) := by
    rw [atEnd, eval_cmp_eq, hbytes, eval_lit, ofNat_beq (by omega) (by decide)]
    simp [show cnt ev t - (j + 1) = 0 ↔ j + 1 = cnt ev t by omega]
  refine code.run (Env.wf_nil _) (fun _ h ↦ by cases h) (match_nil _) hpc
    fun st' _ hm ⟨hr, hk, hmem⟩ hpc' ↦ ?_
  have hd := hm.dmem_eq (Env.wf_nil _) hmem
  have ha := hm.regs _ _ (hr (R.a, nextValue R) (by simp))
  have he : reg st'.data R.c = (nextIndex R).eval env := hm.regs _ _ (hr (R.c, nextIndex R) (by simp))
  have hbn := hm.regs _ _ (hr (R.n, nextBytes R) (by simp))
  have hk' : ∀ r ∉ [R.a, R.c, R.n], reg st'.data r = reg st.data r := fun r h ↦ hk.reg_eq hm h
  have he' : reg st'.data R.c = BitVec.ofNat 64 (j + 1) := by
    rw [he, nextIndex, eval_add, eval_reg, eval_lit, Env.ofMachine_regs]
    show reg st.data R.c + _ = _
    rw [hcur.c, ← BitVec.ofNat_add]
  refine cont st' ⟨⟨hcur.frame.congr (hk' .rsp (by cases R <;> simp [Regs.a, Regs.c, Regs.n])) hd, ha.trans hax,
    hbn.trans hbytes,
    (hk' R.p (by cases R <;> simp [Regs.a, Regs.c, Regs.n, Regs.p])).trans hcur.p,
    (hk' R.l (by cases R <;> simp [Regs.a, Regs.c, Regs.n, Regs.l])).trans hcur.l, he',
    hcur.extra.congr fun r hr' ↦ hk' _ (by cases R <;> simp_all [Regs.a, Regs.c, Regs.n])⟩,
    by rw [hd]; exact hcl⟩ ?_
  have hend' : (atEnd R).eval (Env.ofMachine st.data []) = decide (j + 1 = cnt ev t) := hend
  simpa only [PcOk, hend', decide_eq_true_eq] using hpc'

/-- Walk every value in one table, maintaining the exact filtered claim prefix. -/
theorem table_loop {R : Regs} {t : Nat} {lLoop lPush lAdv lEnd lFail : Label}
    {bitPc skipPc skipNext callNext : Int64}
    (code : LoopCode R t lLoop lPush lAdv lEnd lFail bitPc skipPc skipNext callNext)
    (hpush : ∀ xs, Spec (Kraken.Labels.label! Vm.PushClaim.entryLabel) (PushClaimPre xs) (PushClaimPost xs))
    (hpre : TableColumnClaimsPre ev cs m0) (ht : t < 6)
    (hfail : ∀ st, st.pc = Kraken.Labels.label! lFail → Bd m0 st.data → ¬Fits ev cs →
      Eventually (step1 Host.exe) (Goal ev cs m0) st)
    (hdone : ∀ st, st.pc = Kraken.Labels.label! lEnd → LoopAt ev cs m0 R t (cnt ev t) st.data →
      Eventually (step1 Host.exe) (Goal ev cs m0) st)
    {st0 : MachineState} (hpc0 : st0.pc = Kraken.Labels.label! lLoop)
    (hL0 : LoopAt ev cs m0 R t 0 st0.data) (hn : 0 < cnt ev t) :
    Eventually (step1 Host.exe) (Goal ev cs m0) st0 := by
  refine Sym.loop (fun c st ↦ st.pc = Kraken.Labels.label! lLoop ∧ ∃ j, j < cnt ev t ∧ cnt ev t - j = c ∧
    LoopAt ev cs m0 R t j st.data) (fun c st ⟨hpc, j, hj, hc, hL⟩ ↦ ?_) ⟨hpc0, 0, hn, rfl, hL0⟩
  let P := fun st ↦ Goal ev cs m0 st ∨ ∃ c' < c,
    st.pc = Kraken.Labels.label! lLoop ∧ ∃ j', j' < cnt ev t ∧ cnt ev t - j' = c' ∧ LoopAt ev cs m0 R t j' st.data
  have adv : ∀ st, st.pc = Kraken.Labels.label! lAdv → Cursor ev m0 R t j st.data →
      ClaimsWAt st.data.dmem (reg m0 .rsi) (cs ++ (pre ev t (j + 1)).toArray) →
      Eventually (step1 Host.exe) P st := by
    intro st' hp cur cl
    refine advance_step code.advance hpre ht hj hp cur cl fun st'' hl hp' ↦ ?_
    by_cases h : j + 1 = cnt ev t
    · rw [ite_eq_left h] at hp'
      rw [h] at hl
      exact Eventually.mono (hdone st'' hp' hl) fun _ hh ↦ Or.inl hh
    · rw [ite_eq_right h] at hp'
      exact .done _ (Or.inr ⟨cnt ev t - (j + 1), by omega, hp', j + 1, by omega, rfl, hl⟩)
  have real : ∀ st, st.pc = Kraken.Labels.label! lPush → LoopAt ev cs m0 R t j st.data →
      isVirtualColumn (base t + j) = false → Eventually (step1 Host.exe) P st := by
    intro st' hp hl hreal
    refine push_step code.push hpush hpre ht hj hreal hp hl fun st'' hp' cur result ↦ ?_
    refine code.check.run (Env.wf_nil _) (fun _ h ↦ by cases h) (match_nil _) hp'
      fun st''' _ hm ⟨hk, hmem⟩ hp'' ↦ ?_
    have hd := hm.dmem_eq (Env.wf_nil _) hmem
    have he : ∀ r, reg st'''.data r = reg st''.data r := fun _ ↦ hk.reg_eq hm (by simp)
    have hf := cur.frame.congr (he .rsp) hd
    simp only [PcOk, failed_eval, decide_eq_true_eq] at hp''
    by_cases h : (reg st''.data .rax).toNat % 256 = 0
    · rw [ite_eq_left h] at hp'' result
      exact Eventually.mono (hfail st''' hp'' hf.body result) fun _ hx ↦ Or.inl hx
    · rw [ite_eq_right h] at hp'' result
      exact adv st''' hp'' (cur.congr (fun r _ ↦ he r) hf) (by rw [hd]; exact result)
  refine guard_step code.guard hpre ht hj hpc hL fun st' hl hp ↦ ?_
  by_cases hg : 210 ≤ base t + j
  · rw [ite_eq_left hg] at hp
    exact real st' hp hl (outside_real hg)
  · rw [ite_eq_right hg] at hp
    refine bitmap_step code.bitmap hpre (by omega) hp hl fun st'' hl' hp' ↦ ?_
    cases hvirt : isVirtualColumn (base t + j)
    · exact real st'' (by simpa only [hvirt, Bool.false_eq_true, ↓reduceIte] using hp') hl' hvirt
    · simp only [hvirt, ↓reduceIte] at hp'
      refine code.skip.run (Env.wf_nil _) (fun _ h ↦ by cases h) (match_nil _) hp'
        fun st''' _ hm ⟨hk, hmem⟩ hp'' ↦ ?_
      have hd := hm.dmem_eq (Env.wf_nil _) hmem
      have he : ∀ r, reg st'''.data r = reg st''.data r := fun _ ↦ hk.reg_eq hm (by simp)
      have hjc : j < (claimsOf ev t).length := by rw [length_claimsOf]; exact hj
      refine adv st''' hp'' (hl'.toCursor.congr (fun r _ ↦ he r) (hl'.frame.congr (he .rsp) hd)) ?_
      rw [hd, pre_succ t j hjc, show isVirtualColumn (globalColumnBasesW.getD t 0 + j) = true from hvirt]
      simpa only [Env.ofMachine_mem0, ↓reduceIte] using hl'.claims

end

end NativeRustcVmX64.Tables.ColumnClaims
