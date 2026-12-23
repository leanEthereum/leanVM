module

public import NativeRustcVmX64.Tables.ColumnClaims.Setup

/-! # Entry and table-boundary claims on x86-64 -/

namespace NativeRustcVmX64.Tables.ColumnClaims

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Tables NativeRustcVmX64.Arrays
open NativeRustcVmX64.Field NativeRustcVmX64.Tables
open NativeRustcVm.Layout (claimsBytes ClaimsWAt)

public section

variable {ev : Array (Array EW × Array EW)} {cs : Array ColumnClaimW} {m0 : MachineData}

theorem claims_next {t : Nat} {d : DataMem} {a : BitVec 64}
    (h : ClaimsWAt d a (cs ++ (pre ev t (cnt ev t)).toArray)) :
    ClaimsWAt d a (cs ++ (pre ev (t + 1) 0).toArray) := by
  rwa [show cnt ev t = (claimsOf ev t).length from (length_claimsOf t).symm, pre_next] at h

theorem claims_end (h6 : ev.size = 6) {d : DataMem} {a : BitVec 64}
    (h : ClaimsWAt d a (cs ++ (pre ev 5 (cnt ev 5)).toArray)) :
    ClaimsWAt d a (cs ++ tableColumnClaims ev) := by
  have hn := claims_next h
  rwa [pre_six h6, Array.toArray_toList] at hn

variable [Host]

/-- The prologue and first count test establish the saved evaluation and claim pointers, whether
or not table zero is empty. -/
theorem entry {pc firstPc next : Int64} {lEnd : Label}
    (pro : PlacedStep (frameS F) .fall PrologueOk pc firstPc)
    (count : PlacedStep (evalS (.reg .rdi)) (.cond (emptyTest 0) lEnd) FirstCountOk firstPc next)
    (hpre : TableColumnClaimsPre ev cs m0) {Q : MachineState → Prop}
    (cont : ∀ st, CountAt ev m0 .direct 0 st.data →
      ClaimsWAt st.data.dmem (reg m0 .rsi) (cs ++ (pre ev 0 0).toArray) →
      st.pc = (if cnt ev 0 = 0 then Labels.label lEnd else next) →
      Eventually (step1 Host.exe) Q st) :
    Eventually (step1 Host.exe) Q ⟨m0, pc⟩ := by
  obtain ⟨hS, -, -, hCR, hCO, hcl⟩ := pre_parts hpre
  have hsF := stackOk_mono hS F_le
  have hwf := frame_wf (m := m0) (vars := fun _ ↦ 0) (ret := 0) hsF fun _ h ↦ h
  refine pro.run hwf (fun _ h ↦ by cases h) match_frame rfl
    fun st1 _ hm1 ⟨hsl, hw0, hr0⟩ hpc1 ↦ ?_
  have hb : Bd m0 st1.data := Body.of_entry hS F_le hm1 (hr0 (.rsp, .ptr 0 8) (by simp)) hsl
    (by rw [freeRegs_slots]; simp) hw0
  have hdi : reg st1.data .rdi = reg m0 .rdi := hm1.regs _ _ (hr0 (.rdi, .reg .rdi) (by simp))
  have hsi : reg st1.data .rsi = reg m0 .rsi := hm1.regs _ _ (hr0 (.rsi, .reg .rsi) (by simp))
  have hwf2 := evalEnv_wf hpre hb
  have hm2 : Match (EvalEnv m0 st1.data) (evalS (.reg .rdi)) st1.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb.rsp, trivial⟩ trivial trivial
      ⟨by show reg st1.data .rdi = _; rw [hdi]; simp, trivial⟩
  have hn : (EvalEnv m0 st1.data).load 1 (4024 * 0 + 728) 8 = BitVec.ofNat 64 (cnt ev 0) := by
    rw [evalEnv_load]; exact cnt_word hpre (same_ev hpre hb) (by native_decide)
  have hle := cnt_le hpre (t := 0) (by native_decide)
  refine count.run hwf2 (fun _ h ↦ by cases h) hm2 hpc1 fun st2 S hm3 ⟨hr, hw, he, hc⟩ hpc2 ↦ ?_
  have hrsp : S.reg .rsp = some (.ptr 0 8) := hr (.rsp, .ptr 0 8) (by simp)
  have hkeep : keepsRegs (evalS (.reg .rdi)) S (.rsp :: freeRegs slots) = true := by
    rw [freeRegs_slots]; simp only [keepsRegs, List.all_cons, List.all_nil, Bool.and_true, hrsp]; rfl
  have hframe : FrameAt m0 st2.data := by
    refine ⟨Body.of_frame hb hS F_le hwf2 hm2 hm3 hkeep hw (by native_decide) slots_ok, ?_, ?_⟩
    · have hwrite := wordAt_of_write hm3 (r := 0) (b := stackBelow m0 F) (sz := F + 8) rfl (by native_decide) he
      unfold fw
      rw [NativeRustcVm.wordOf_of_wordAt hwrite, UInt64.toBitVec_ofBitVec]
      exact hdi
    · have hwrite := wordAt_of_write hm3 (r := 0) (b := stackBelow m0 F) (sz := F + 8) rfl (by native_decide) hc
      unfold fw
      rw [NativeRustcVm.wordOf_of_wordAt hwrite, UInt64.toBitVec_ofBitVec]
      exact hsi

  have hp := count_regs hr hm3 hframe hdi (fun h ↦ by cases h) hn hle
  have hcl' : ClaimsWAt st2.data.dmem (reg m0 .rsi) (cs ++ (pre ev 0 0).toArray) := by
    rw [pre_zero, show cs ++ ([] : List ColumnClaimW).toArray = cs from by simp]
    refine NativeRustcVm.Tables.ClaimsWAt.of_same hcl fun i hi ↦ ?_
    have hni := not_frame hS F_le hCR.2 hCO
      (NativeRustcVm.inRange_add hi (by have := hCR.2; unfold NoWrap at this; omega))
    have mono : ∀ {L : Nat}, L ≤ F + 8 → ¬InRange (stackBelow m0 F) L
        (reg m0 .rsi + BitVec.ofNat 64 i) := fun hL hin ↦ hni (by unfold InRange at hin ⊢; omega)
    rw [frame_keep hwf2 hm3 (by native_decide) hw (mono (by native_decide))]
    exact frame_keep hwf hm1 (by native_decide) hw0 (mono (by native_decide))
  refine cont st2 hp hcl' ?_
  simp only [PcOk, emptyTest_eval hn hle, decide_eq_true_eq] at hpc2
  exact hpc2

end

end NativeRustcVmX64.Tables.ColumnClaims
