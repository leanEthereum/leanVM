module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.FoldR2Tail
public import NativeRustcVmX64.KeccakGkr.KeccakOpen.FoldR34Rows
public import NativeRustcVmX64.KeccakGkr.KeccakOpen.ExecR01

/-! # `keccak_open`: rounds 2 to 4 -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVm.Transcript (off)

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW}
  {m0 : MachineData} {cx : Cx} {rows : Array (Array EW)}

/-- Round 2: its `Scaled` filled, 8 rows folded. -/
theorem round2 (hp : Placed code k) (h : PreOk a s c m0)
    (hcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hA : cx.a = a) (hrsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    (hfill : Spec (Labels.label NativeRustcVmX64.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b20Offset))
    (hm : Mid cx m0 24 st.data) (hk : KAt m0 (varsOf m0 cx.sl 2 0) kS st.data)
    (hw : Words m0 (varsOf m0 cx.sl 2 0) [] st.data)
    (hr : ElemsAt st.data.dmem (rwA m0) (Fr cx.sl rows 2) 4096) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b61Offset) ∧
      Mid cx m0 24 st'.data ∧ KAt m0 (varsOf m0 cx.sl 3 0) K2 st'.data ∧
      Words m0 (varsOf m0 cx.sl 3 0) W4 st'.data ∧
      ElemsAt st'.data.dmem (rwA m0) (Fr cx.sl rows 3) 4096) st := by
  refine (fill_run hp hfill h hA (varsOf_ok cx (by decide)) (by decide) (by decide) b20_in_code
    (by simp [b20]) x20 f20 hpc hm hk hw hr).bind
    fun st ⟨hpc, hm, hk, hw, hr, hsc⟩ ↦ ?_
  have hh : Row cx m0 rows 2 0 (varsOf m0 cx.sl 2 0) kS [] st.data :=
    ⟨hm, hk, hw, by simpa only [F_zero] using hr, hsc⟩
  replace hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b21Offset) := hpc.trans (by
    rw [Nat.add_assoc]
    exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.KeccakOpen.b20_next)
  refine (row2_0 hp h hcpy hmul hA hrsz hrow hpc hh).bind fun st ⟨hpc, hh⟩ ↦ ?_
  refine (row2_1 hp h hcpy hmul hA hrsz hrow hpc hh).bind fun st ⟨hpc, hh⟩ ↦ ?_
  refine (row2_2 hp h hcpy hmul hA hrsz hrow hpc hh).bind fun st ⟨hpc, hh⟩ ↦ ?_
  refine (row2_3 hp h hcpy hmul hA hrsz hrow hpc hh).bind fun st ⟨hpc, hh⟩ ↦ ?_
  refine (row2_4 hp h hcpy hmul hA hrsz hrow hpc hh).bind fun st ⟨hpc, hh⟩ ↦ ?_
  refine (row2_5 hp h hcpy hmul hA hrsz hrow hpc hh).bind fun st ⟨hpc, hh⟩ ↦ ?_
  refine (row2_6 hp h hcpy hmul hA hrsz hrow hpc hh).bind fun st ⟨hpc, hh⟩ ↦ ?_
  refine (row2_7 hp h hcpy hmul hA hrsz hrow hpc hh).mono fun st' ⟨hp', hh'⟩ ↦ ?_
  refine ⟨hp', hh'.mid, K2_of hh'.known varsOf_four, W4_of hh'.words, ?_⟩
  have hr' := hh'.rows
  change ElemsAt st'.data.dmem (rwA m0) (F cx.sl rows 2 (half 2) 0) 4096 at hr'
  rwa [F_half] at hr'

/-- Round 3: its `Scaled` filled, 4 rows folded. -/
theorem round3 (hp : Placed code k) (h : PreOk a s c m0)
    (hcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hA : cx.a = a) (hrsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    (hfill : Spec (Labels.label NativeRustcVmX64.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b61Offset))
    (hm : Mid cx m0 24 st.data) (hk : KAt m0 (varsOf m0 cx.sl 3 0) K2 st.data)
    (hw : Words m0 (varsOf m0 cx.sl 3 0) W4 st.data)
    (hr : ElemsAt st.data.dmem (rwA m0) (Fr cx.sl rows 3) 4096) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b82Offset) ∧
      Mid cx m0 24 st'.data ∧ KAt m0 (varsOf m0 cx.sl 4 0) K2 st'.data ∧
      Words m0 (varsOf m0 cx.sl 4 0) W4 st'.data ∧
      ElemsAt st'.data.dmem (rwA m0) (Fr cx.sl rows 4) 4096) st := by
  refine (fill_run hp hfill h hA (varsOf_ok cx (by decide)) (by decide) (by decide) b61_in_code
    (by simp [b61]) x61 f61 hpc hm hk hw hr).bind
    fun st ⟨hpc, hm, hk, hw, hr, hsc⟩ ↦ ?_
  have hh : Row cx m0 rows 3 0 (varsOf m0 cx.sl 3 0) K2 W4 st.data :=
    ⟨hm, hk, hw, by simpa only [F_zero] using hr, hsc⟩
  replace hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b62Offset) := hpc.trans (by
    rw [Nat.add_assoc]
    exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.KeccakOpen.b61_next)
  refine (row3_0 hp h hcpy hmul hA hrsz hrow hpc hh).bind fun st ⟨hpc, hh⟩ ↦ ?_
  refine (row3_1 hp h hcpy hmul hA hrsz hrow hpc hh).bind fun st ⟨hpc, hh⟩ ↦ ?_
  refine (row3_2 hp h hcpy hmul hA hrsz hrow hpc hh).bind fun st ⟨hpc, hh⟩ ↦ ?_
  refine (row3_3 hp h hcpy hmul hA hrsz hrow hpc hh).mono fun st' ⟨hp', hh'⟩ ↦ ?_
  refine ⟨hp', hh'.mid, K2_of hh'.known varsOf_four, W4_of hh'.words, ?_⟩
  have hr' := hh'.rows
  change ElemsAt st'.data.dmem (rwA m0) (F cx.sl rows 3 (half 3) 0) 4096 at hr'
  rwa [F_half] at hr'

/-- Round 4: its `Scaled` filled, 2 rows folded. -/
theorem round4 (hp : Placed code k) (h : PreOk a s c m0)
    (hcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hA : cx.a = a) (hrsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    (hfill : Spec (Labels.label NativeRustcVmX64.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b82Offset))
    (hm : Mid cx m0 24 st.data) (hk : KAt m0 (varsOf m0 cx.sl 4 0) K2 st.data)
    (hw : Words m0 (varsOf m0 cx.sl 4 0) W4 st.data)
    (hr : ElemsAt st.data.dmem (rwA m0) (Fr cx.sl rows 4) 4096) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b93Offset) ∧
      Mid cx m0 24 st'.data ∧ KAt m0 (varsOf m0 cx.sl 5 0) K2 st'.data ∧
      Words m0 (varsOf m0 cx.sl 5 0) W4 st'.data ∧
      ElemsAt st'.data.dmem (rwA m0) (Fr cx.sl rows 5) 4096) st := by
  refine (fill_run hp hfill h hA (varsOf_ok cx (by decide)) (by decide) (by decide) b82_in_code
    (by simp [b82]) x82 f82 hpc hm hk hw hr).bind
    fun st ⟨hpc, hm, hk, hw, hr, hsc⟩ ↦ ?_
  have hh : Row cx m0 rows 4 0 (varsOf m0 cx.sl 4 0) K2 W4 st.data :=
    ⟨hm, hk, hw, by simpa only [F_zero] using hr, hsc⟩
  replace hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b83Offset) := hpc.trans (by
    rw [Nat.add_assoc]
    exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.KeccakOpen.b82_next)
  refine (row4_0 hp h hcpy hmul hA hrsz hrow hpc hh).bind fun st ⟨hpc, hh⟩ ↦ ?_
  refine (row4_1 hp h hcpy hmul hA hrsz hrow hpc hh).mono fun st' ⟨hp', hh'⟩ ↦ ?_
  refine ⟨hp', hh'.mid, K2_of hh'.known varsOf_four, W4_of hh'.words, ?_⟩
  have hr' := hh'.rows
  change ElemsAt st'.data.dmem (rwA m0) (F cx.sl rows 4 (half 4) 0) 4096 at hr'
  rwa [F_half] at hr'

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
