module

public import NativeRustcVmX64.Tables.ColumnClaims.Defs
public import NativeRustcVmX64.Transcript.Arith

/-!
# The column-claims epilogue on x86-64

The failure clears EBP; success leaves BPL one. The common epilogue copies BPL to AL before
restoring the six saved registers.
-/

namespace NativeRustcVmX64.Tables.ColumnClaims

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Arrays NativeRustcVmX64.Field
open NativeRustcVm.Layout (claimsBytes ClaimsWAt)

public section

variable [Host] {ev : Array (Array EW × Array EW)} {cs : Array ColumnClaimW} {m0 : MachineData}

/-- The epilogue, with the result in BPL. -/
theorem exit_step {pc next : Int64}
    (code : PlacedStep (midS F) (.ret (.load 0 F 8)) EpilogueOk pc next)
    (hpre : TableColumnClaimsPre ev cs m0) {st : MachineState} (hpc : st.pc = pc)
    (hb : Bd m0 st.data)
    (hal : (reg st.data .rbp).toNat % 256 = (okWord (decide (Fits ev cs))).toNat)
    (hc : Fits ev cs → ClaimsWAt st.data.dmem (reg m0 .rsi) (cs ++ tableColumnClaims ev)) :
    Eventually (step1 Host.exe) (Goal ev cs m0) st := by
  obtain ⟨hS, -, -, hCR, hCO, -⟩ := pre_parts hpre
  refine code.run (hb.wf (vars := fun _ ↦ 0) (ret := 0) hS F_le) (fun _ h ↦ by cases h) hb.mid_match hpc
    fun st' _ hm ⟨hr, hmem, hax⟩ hpc' ↦ .done _ ?_
  obtain ⟨hpc'', hrsp, hdm, hsaved⟩ := hb.done hS F_le hm hpc' hr hmem (ret_not_in hS hCR.2 hCO)
  refine ⟨hpc'', hrsp, ?_, fun h ↦ by rw [hdm]; exact hc h, fun p hp' ↦ by
    rw [hdm]; exact hb.same p hp', hsaved⟩
  show (reg st'.data .rax).toNat % 256 = _
  rw [show reg st'.data .rax = _ from hm.regs _ _ (hax (.rax, .un .trunc .W32 (.reg .rbp)) (by simp))]
  exact (NativeRustcVmX64.Transcript.trunc32_mod _).trans hal

/-- The failure path clears EBP before returning. -/
theorem fail_step {pc exitPc next : Int64}
    (failCode : PlacedStep regsS .fall
      (fun S ↦ RegsAre S [(.rbp, .lit 0)] ∧ NoWrite [.rbp] S) pc exitPc)
    (exitCode : PlacedStep (midS F) (.ret (.load 0 F 8)) EpilogueOk exitPc next)
    (hpre : TableColumnClaimsPre ev cs m0) {st : MachineState} (hpc : st.pc = pc)
    (hb : Bd m0 st.data) (hn : ¬Fits ev cs) : Eventually (step1 Host.exe) (Goal ev cs m0) st := by
  refine failCode.run (Env.wf_nil _) (fun _ h ↦ by cases h) (match_nil _) hpc
    fun st' _ hm ⟨hr, hk, hmem⟩ hpc' ↦ ?_
  have hd := hm.dmem_eq (Env.wf_nil _) hmem
  refine exit_step exitCode hpre hpc' (hb.congr_frame (keptBut_reg hm hk (by simp)) hd) ?_ (fun h ↦ (hn h).elim)
  rw [show reg st'.data .rbp = _ from hm.regs _ _ (hr (.rbp, .lit 0) (by simp)), decide_eq_false hn]
  rfl

/-- A successful return has all the filtered claims, which witness that they fit. -/
theorem done_step {pc next : Int64}
    (code : PlacedStep (midS F) (.ret (.load 0 F 8)) EpilogueOk pc next)
    (hpre : TableColumnClaimsPre ev cs m0) {st : MachineState} (hpc : st.pc = pc)
    (hb : Bd m0 st.data) (hal : (reg st.data .rbp).toNat % 256 = 1)
    (hc : ClaimsWAt st.data.dmem (reg m0 .rsi) (cs ++ tableColumnClaims ev)) :
    Eventually (step1 Host.exe) (Goal ev cs m0) st := by
  have hfit : Fits ev cs := by simpa only [Array.size_append] using hc.len_le
  refine exit_step code hpre hpc hb ?_ (fun _ ↦ hc)
  rw [hal, decide_eq_true hfit]
  rfl

end

end NativeRustcVmX64.Tables.ColumnClaims
