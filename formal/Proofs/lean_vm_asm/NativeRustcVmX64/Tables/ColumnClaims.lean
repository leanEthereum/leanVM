module

public import NativeRustcVmX64.Tables.ColumnClaims.Entry
public import NativeRustcVmX64.Tables.ColumnClaims.Loop

/-! # The placed `table_column_claims` function on x86-64 -/

namespace NativeRustcVmX64.Tables.ColumnClaims

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Tables NativeRustcVmX64.Arrays
open NativeRustcVmX64.Vm.TableColumnClaims NativeRustcVmX64.Field NativeRustcVmX64.Tables
open NativeRustcVm.Layout (ClaimsWAt)

public section

variable [Host] {k : Nat}

private theorem step (hp : Placed code k) {d : List Directive} {off : Nat}
    (hin : d.IsInfixAt code off) (hne : d ≠ []) {s : SState} {x : Exit} {P : SState → Prop}
    {pc next : Int64} (hpc : pc = Host.addrOf (k + off))
    (hnext : next = Host.addrOf (k + (off + d.length))) (hok : BlockOk d s x P) :
    PlacedStep s x P pc next := ⟨d, k + off, hin.trans hp.1 hne, hpc, by simpa only [Nat.add_assoc] using hnext, hok⟩

private theorem first_blocks (hp : Placed code k) :
    PlacedStep (frameS F) .fall PrologueOk (Labels.label entryLabel) (Host.addrOf (k + 8)) ∧
    PlacedStep (evalS (.reg .rdi)) (.cond (emptyTest 0) label_1) FirstCountOk
      (Host.addrOf (k + 8)) (Host.addrOf (k + b1Offset)) := by
  have h := b0_in_code
  rw [← List.take_append_drop 8 b0] at h
  obtain ⟨ha, hb⟩ := h.append
  exact ⟨step hp (show prologue.IsInfixAt code b0Offset from ha) (by native_decide)
      (hp.label entry_at) (by rfl) (by native_decide),
    step hp (show firstCount.IsInfixAt code (b0Offset + prologue.length) from hb) (by native_decide)
      rfl rfl (by native_decide)⟩

private theorem epilogue (hp : Placed code k) :
    PlacedStep (midS F) (.ret (.load 0 F 8)) EpilogueOk (Labels.label label_36)
      (Host.addrOf (k + (b55Offset + b55.length))) :=
  step hp b55_in_code (by native_decide) (hp.label label_36_at) rfl (by native_decide)

private theorem failure (hp : Placed code k) :
    PlacedStep regsS .fall (fun S ↦ RegsAre S [(.rbp, .lit 0)] ∧ NoWrite [.rbp] S)
      (Labels.label label_35) (Labels.label label_36) :=
  step hp b54_in_code (by native_decide) (hp.label label_35_at)
    (hp.label label_36_at) (by native_decide)

private theorem point0 (hp : Placed code k) :
    PlacedStep (PointS .direct) (.jump label_32) (PointOk .direct 0)
      (Host.addrOf (k + b1Offset)) (Host.addrOf (k + b2Offset)) :=
  step hp b1_in_code (by native_decide) rfl
    rfl (by native_decide)

private theorem loop0 (hp : Placed code k) :
    LoopCode .direct 0 label_32 label_34 label_37 label_1 label_35
      (Host.addrOf (k + b7Offset)) (Host.addrOf (k + b8Offset)) (Host.addrOf (k + b9Offset)) (Host.addrOf (k + b4Offset)) where
  guard := step hp b6_in_code (by native_decide) (hp.label label_32_at)
    rfl (by native_decide)
  bitmap := step hp b7_in_code (by native_decide) rfl
    rfl (by native_decide)
  skip := step hp b8_in_code (by native_decide) rfl
    rfl (by native_decide)
  push := step hp b3_in_code (by native_decide) (hp.label label_34_at)
    rfl (by native_decide)
  check := step hp b4_in_code (by native_decide) rfl
    (hp.label label_37_at) (by native_decide)
  advance := step hp b5_in_code (by native_decide) (hp.label label_37_at)
    (hp.label label_32_at) (by native_decide)

private theorem count1 (hp : Placed code k) :
    PlacedStep (evalS evPtr) (.cond (emptyTest 1) label_7) (CountOk .held 1)
      (Labels.label label_1) (Host.addrOf (k + b10Offset)) :=
  step hp b9_in_code (by native_decide) (hp.label label_1_at)
    rfl (by native_decide)

private theorem point1 (hp : Placed code k) :
    PlacedStep (PointS .held) (.jump label_3) (PointOk .held 1)
      (Host.addrOf (k + b10Offset)) (Host.addrOf (k + b11Offset)) :=
  step hp b10_in_code (by native_decide) rfl
    rfl (by native_decide)

private theorem loop1 (hp : Placed code k) :
    LoopCode .held 1 label_3 label_5 label_6 label_7 label_35
      (Host.addrOf (k + b16Offset)) (Host.addrOf (k + b17Offset)) (Host.addrOf (k + b18Offset)) (Host.addrOf (k + b13Offset)) where
  guard := step hp b15_in_code (by native_decide) (hp.label label_3_at)
    rfl (by native_decide)
  bitmap := step hp b16_in_code (by native_decide) rfl
    rfl (by native_decide)
  skip := step hp b17_in_code (by native_decide) rfl
    rfl (by native_decide)
  push := step hp b12_in_code (by native_decide) (hp.label label_5_at)
    rfl (by native_decide)
  check := step hp b13_in_code (by native_decide) rfl
    (hp.label label_6_at) (by native_decide)
  advance := step hp b14_in_code (by native_decide) (hp.label label_6_at)
    (hp.label label_3_at) (by native_decide)

private theorem count2 (hp : Placed code k) :
    PlacedStep (evalS evPtr) (.cond (emptyTest 2) label_13) (CountOk .direct 2)
      (Labels.label label_7) (Host.addrOf (k + b19Offset)) :=
  step hp b18_in_code (by native_decide) (hp.label label_7_at)
    rfl (by native_decide)

private theorem point2 (hp : Placed code k) :
    PlacedStep (PointS .direct) (.jump label_9) (PointOk .direct 2)
      (Host.addrOf (k + b19Offset)) (Host.addrOf (k + b20Offset)) :=
  step hp b19_in_code (by native_decide) rfl
    rfl (by native_decide)

private theorem loop2 (hp : Placed code k) :
    LoopCode .direct 2 label_9 label_11 label_12 label_13 label_35
      (Host.addrOf (k + b25Offset)) (Host.addrOf (k + b26Offset)) (Host.addrOf (k + b27Offset)) (Host.addrOf (k + b22Offset)) where
  guard := step hp b24_in_code (by native_decide) (hp.label label_9_at)
    rfl (by native_decide)
  bitmap := step hp b25_in_code (by native_decide) rfl
    rfl (by native_decide)
  skip := step hp b26_in_code (by native_decide) rfl
    rfl (by native_decide)
  push := step hp b21_in_code (by native_decide) (hp.label label_11_at)
    rfl (by native_decide)
  check := step hp b22_in_code (by native_decide) rfl
    (hp.label label_12_at) (by native_decide)
  advance := step hp b23_in_code (by native_decide) (hp.label label_12_at)
    (hp.label label_9_at) (by native_decide)

private theorem count3 (hp : Placed code k) :
    PlacedStep (evalS evPtr) (.cond (emptyTest 3) label_19) (CountOk .heldAlt 3)
      (Labels.label label_13) (Host.addrOf (k + b28Offset)) :=
  step hp b27_in_code (by native_decide) (hp.label label_13_at)
    rfl (by native_decide)

private theorem point3 (hp : Placed code k) :
    PlacedStep (PointS .heldAlt) (.jump label_15) (PointOk .heldAlt 3)
      (Host.addrOf (k + b28Offset)) (Host.addrOf (k + b29Offset)) :=
  step hp b28_in_code (by native_decide) rfl
    rfl (by native_decide)

private theorem loop3 (hp : Placed code k) :
    LoopCode .heldAlt 3 label_15 label_17 label_18 label_19 label_35
      (Host.addrOf (k + b34Offset)) (Host.addrOf (k + b35Offset)) (Host.addrOf (k + b36Offset)) (Host.addrOf (k + b31Offset)) where
  guard := step hp b33_in_code (by native_decide) (hp.label label_15_at)
    rfl (by native_decide)
  bitmap := step hp b34_in_code (by native_decide) rfl
    rfl (by native_decide)
  skip := step hp b35_in_code (by native_decide) rfl
    rfl (by native_decide)
  push := step hp b30_in_code (by native_decide) (hp.label label_17_at)
    rfl (by native_decide)
  check := step hp b31_in_code (by native_decide) rfl
    (hp.label label_18_at) (by native_decide)
  advance := step hp b32_in_code (by native_decide) (hp.label label_18_at)
    (hp.label label_15_at) (by native_decide)

private theorem count4 (hp : Placed code k) :
    PlacedStep (evalS evPtr) (.cond (emptyTest 4) label_25) (CountOk .direct 4)
      (Labels.label label_19) (Host.addrOf (k + b37Offset)) :=
  step hp b36_in_code (by native_decide) (hp.label label_19_at)
    rfl (by native_decide)

private theorem point4 (hp : Placed code k) :
    PlacedStep (PointS .direct) (.jump label_21) (PointOk .direct 4)
      (Host.addrOf (k + b37Offset)) (Host.addrOf (k + b38Offset)) :=
  step hp b37_in_code (by native_decide) rfl
    rfl (by native_decide)

private theorem loop4 (hp : Placed code k) :
    LoopCode .direct 4 label_21 label_23 label_24 label_25 label_35
      (Host.addrOf (k + b43Offset)) (Host.addrOf (k + b44Offset)) (Host.addrOf (k + b45Offset)) (Host.addrOf (k + b40Offset)) where
  guard := step hp b42_in_code (by native_decide) (hp.label label_21_at)
    rfl (by native_decide)
  bitmap := step hp b43_in_code (by native_decide) rfl
    rfl (by native_decide)
  skip := step hp b44_in_code (by native_decide) rfl
    rfl (by native_decide)
  push := step hp b39_in_code (by native_decide) (hp.label label_23_at)
    rfl (by native_decide)
  check := step hp b40_in_code (by native_decide) rfl
    (hp.label label_24_at) (by native_decide)
  advance := step hp b41_in_code (by native_decide) (hp.label label_24_at)
    (hp.label label_21_at) (by native_decide)

private theorem count5 (hp : Placed code k) :
    PlacedStep (evalS evPtr) (.cond (emptyTest 5) label_36) (CountOk .last 5)
      (Labels.label label_25) (Host.addrOf (k + b46Offset)) :=
  step hp b45_in_code (by native_decide) (hp.label label_25_at)
    rfl (by native_decide)

private theorem point5 (hp : Placed code k) :
    PlacedStep (PointS .last) (.jump label_27) (PointOk .last 5)
      (Host.addrOf (k + b46Offset)) (Host.addrOf (k + b47Offset)) :=
  step hp b46_in_code (by native_decide) rfl
    rfl (by native_decide)

private theorem loop5 (hp : Placed code k) :
    LoopCode .last 5 label_27 label_29 label_30 label_36 label_35
      (Host.addrOf (k + b52Offset)) (Host.addrOf (k + b53Offset)) (Host.addrOf (k + b54Offset)) (Host.addrOf (k + b49Offset)) where
  guard := step hp b51_in_code (by native_decide) (hp.label label_27_at)
    rfl (by native_decide)
  bitmap := step hp b52_in_code (by native_decide) rfl
    rfl (by native_decide)
  skip := step hp b53_in_code (by native_decide) rfl
    rfl (by native_decide)
  push := step hp b48_in_code (by native_decide) (hp.label label_29_at)
    rfl (by native_decide)
  check := step hp b49_in_code (by native_decide) rfl
    (hp.label label_30_at) (by native_decide)
  advance := step hp b50_in_code (by native_decide) (hp.label label_30_at)
    (hp.label label_27_at) (by native_decide)

variable {ev : Array (Array EW × Array EW)} {cs : Array ColumnClaimW} {m0 : MachineData}

private abbrev PushSpec := ∀ xs,
  Spec (Labels.label Vm.PushClaim.entryLabel) (PushClaimPre xs) (PushClaimPost xs)

private abbrev Finish (ev : Array (Array EW × Array EW)) (cs : Array ColumnClaimW)
    (m0 : MachineData) (R : Regs) (t : Nat) (lEnd : Label) :=
  ∀ st : MachineState, st.pc = Labels.label lEnd → FrameAt m0 st.data →
    (R = .last → (reg st.data .rbp).toNat % 256 = 1) →
    ClaimsWAt st.data.dmem (reg m0 .rsi) (cs ++ (pre ev t (cnt ev t)).toArray) →
    Eventually (step1 Host.exe) (Goal ev cs m0) st

private theorem from_count {R : Regs} {t : Nat} {pointPc pointNext bitPc skipPc skipNext callNext : Int64}
    {lLoop lPush lAdv lEnd lFail : Label}
    (point : PlacedStep (PointS R) (.jump lLoop) (PointOk R t) pointPc pointNext)
    (loop : LoopCode R t lLoop lPush lAdv lEnd lFail bitPc skipPc skipNext callNext)
    (hpush : PushSpec) (hpre : TableColumnClaimsPre ev cs m0) (ht : t < 6)
    (hfail : ∀ st, st.pc = Labels.label lFail → Bd m0 st.data → ¬Fits ev cs →
      Eventually (step1 Host.exe) (Goal ev cs m0) st)
    (hdone : Finish ev cs m0 R t lEnd)
    {st : MachineState} (hcount : CountAt ev m0 R t st.data)
    (hcl : ClaimsWAt st.data.dmem (reg m0 .rsi) (cs ++ (pre ev t 0).toArray))
    (hpc : st.pc = (if cnt ev t = 0 then Labels.label lEnd else pointPc)) :
    Eventually (step1 Host.exe) (Goal ev cs m0) st := by
  by_cases hn : cnt ev t = 0
  · rw [ite_eq_left hn] at hpc
    exact hdone st hpc hcount.frame (fun h ↦ (hcount.last h).2) (by rw [hn]; exact hcl)
  · rw [ite_eq_right hn] at hpc
    refine point_step point hpre ht hpc hcount hcl fun st' hp hl ↦ ?_
    refine table_loop loop hpush hpre ht hfail (fun st'' hp' hl' ↦ ?_) hp hl (by omega)
    exact hdone st'' hp' hl'.frame (fun h ↦ by
      have he := hl'.extra
      rw [h] at he
      exact he) hl'.claims

private theorem next_table {R R' : Regs} {t : Nat} {lStart lLoop lPush lAdv lEnd lFail : Label}
    {pointPc pointNext bitPc skipPc skipNext callNext : Int64}
    (count : PlacedStep (evalS evPtr) (.cond (emptyTest (t + 1)) lEnd) (CountOk R' (t + 1))
      (Labels.label lStart) pointPc)
    (point : PlacedStep (PointS R') (.jump lLoop) (PointOk R' (t + 1)) pointPc pointNext)
    (loop : LoopCode R' (t + 1) lLoop lPush lAdv lEnd lFail bitPc skipPc skipNext callNext)
    (hpush : PushSpec) (hpre : TableColumnClaimsPre ev cs m0) (ht : t + 1 < 6)
    (hfail : ∀ st, st.pc = Labels.label lFail → Bd m0 st.data → ¬Fits ev cs →
      Eventually (step1 Host.exe) (Goal ev cs m0) st)
    (hdone : Finish ev cs m0 R' (t + 1) lEnd) : Finish ev cs m0 R t lStart := by
  intro st hpc hf _ hcl
  refine count_step count hpre ht hpc hf fun st' hc hd hp ↦ ?_
  exact from_count point loop hpush hpre ht hfail hdone hc (by rw [hd]; exact claims_next hcl) hp

/-- The placed function returns precisely the nonvirtual table claims when they fit. -/
theorem tableColumnClaims_spec (hp : Placed code k)
    (hpush : ∀ cs, Spec (Labels.label Vm.PushClaim.entryLabel) (PushClaimPre cs) (PushClaimPost cs))
    {ev : Array (Array EW × Array EW)} {cs : Array ColumnClaimW} :
    Spec (Labels.label entryLabel) (TableColumnClaimsPre ev cs) (TableColumnClaimsPost ev cs) := by
  intro m0 hpre
  have hfail : ∀ st, st.pc = Labels.label label_35 → Bd m0 st.data → ¬Fits ev cs →
      Eventually (step1 Host.exe) (Goal ev cs m0) st :=
    fun _ hpc hb hn ↦ fail_step (failure hp) (epilogue hp) hpre hpc hb hn
  have finish5 : Finish ev cs m0 .last 5 label_36 := fun _ hpc hf hal hcl ↦
    done_step (epilogue hp) hpre hpc hf.body (hal rfl) (claims_end (size_ev hpre) hcl)
  have finish4 : Finish ev cs m0 .direct 4 label_25 :=
    next_table (count5 hp) (point5 hp) (loop5 hp) hpush hpre (by native_decide) hfail finish5
  have finish3 : Finish ev cs m0 .heldAlt 3 label_19 :=
    next_table (count4 hp) (point4 hp) (loop4 hp) hpush hpre (by native_decide) hfail finish4
  have finish2 : Finish ev cs m0 .direct 2 label_13 :=
    next_table (count3 hp) (point3 hp) (loop3 hp) hpush hpre (by native_decide) hfail finish3
  have finish1 : Finish ev cs m0 .held 1 label_7 :=
    next_table (count2 hp) (point2 hp) (loop2 hp) hpush hpre (by native_decide) hfail finish2
  have finish0 : Finish ev cs m0 .direct 0 label_1 :=
    next_table (count1 hp) (point1 hp) (loop1 hp) hpush hpre (by native_decide) hfail finish1
  obtain ⟨hpro, hcount⟩ := first_blocks hp
  exact entry hpro hcount hpre fun _ hc hcl hpc ↦
    from_count (point0 hp) (loop0 hp) hpush hpre (by native_decide) hfail finish0 hc hcl hpc

end

end NativeRustcVmX64.Tables.ColumnClaims
