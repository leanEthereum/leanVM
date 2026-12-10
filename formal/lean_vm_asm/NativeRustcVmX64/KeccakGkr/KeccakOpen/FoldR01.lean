module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.FoldR01Rows

/-! # `keccak_open`: rounds 0 and 1 -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVm.Field (ScaledAt)

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW}
  {m0 : MachineData} {cx : Cx} {rows : Array (Array EW)}

/-- Round 0, its `Scaled` filled: 32 rows folded. -/
theorem round0 (hp : Placed code k) (h : PreOk a s c m0)
    (hcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hA : cx.a = a) (hrsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b6Offset))
    (hm : Mid cx m0 24 st.data) (hk : KAt m0 (varsOf m0 cx.sl 0 0) kR st.data)
    (hr : ElemsAt st.data.dmem (rwA m0) (Fr cx.sl rows 0) 4096)
    (hsc : ScaledAt st.data.dmem (scA m0) (Scaled.fill (cx.sl.getD 0 0))) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b12Offset) ∧
      Mid cx m0 24 st'.data ∧ KAt m0 (varsOf m0 cx.sl 1 0) kS st'.data ∧
      ElemsAt st'.data.dmem (rwA m0) (Fr cx.sl rows 1) 4096) st := by
  have hh : Row cx m0 rows 0 0 (varsOf m0 cx.sl 0 0) kR [] st.data :=
    ⟨hm, hk, trivial, by simpa only [F_zero] using hr, hsc⟩
  refine (inner_loop (I := fun i d ↦ Row cx m0 rows 0 i (varsOf m0 cx.sl 0 i) kR [] d)
    (fun i hi st' hp' hh' ↦ row0 hp h hcpy hmul hA hrsz hrow hi hp' hh') (by decide) hpc hh).mono
    fun st' ⟨hp', hh'⟩ ↦ ?_
  refine ⟨hp', hh'.mid, kS_of hh'.known (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.head _)))) varsOf_four, ?_⟩
  have hr' := hh'.rows
  change ElemsAt st'.data.dmem (rwA m0) (F cx.sl rows 0 (half 0) 0) 4096 at hr'
  rwa [F_half] at hr'

/-- Round 1: its `Scaled` filled, 16 rows folded. -/
theorem round1 (hp : Placed code k) (h : PreOk a s c m0)
    (hcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hfill : Spec (Labels.label NativeRustcVmX64.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost)
    (hA : cx.a = a) (hrsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b12Offset))
    (hm : Mid cx m0 24 st.data) (hk : KAt m0 (varsOf m0 cx.sl 1 0) kS st.data)
    (hr : ElemsAt st.data.dmem (rwA m0) (Fr cx.sl rows 1) 4096) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b20Offset) ∧
      Mid cx m0 24 st'.data ∧ KAt m0 (varsOf m0 cx.sl 2 0) kS st'.data ∧
      ElemsAt st'.data.dmem (rwA m0) (Fr cx.sl rows 2) 4096) st := by
  refine (fill_run hp hfill h hA (varsOf_ok cx (by decide)) (by decide) (by decide) b12_in_code
    (by simp [b12]) x12 f12 hpc hm hk trivial hr).bind
    fun st1 ⟨hpc1, hm1, hk1, _, hr1, hsc1⟩ ↦ ?_
  have hpc1' : st1.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b13Offset) := hpc1.trans (by
    rw [Nat.add_assoc]
    exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.KeccakOpen.b12_next)
  refine blk_run hp h hA (varsOf_ok cx (by decide)) (by decide) (by decide) b13_in_code
    (by simp [b13]) x13 f13 (ret := 0) nofun hpc1' hm1 hk1 trivial
    fun st2 hpc2 _ hm2 hk2 _ hso2 ↦ ?_
  have hpc2' : st2.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b14Offset) := by
    simp only [PcOk] at hpc2
    exact hpc2.trans (by
      rw [Nat.add_assoc]
      exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.KeccakOpen.b13_next)
  have hh : Row cx m0 rows 1 0 (varsOf m0 cx.sl 1 0) kR [] st2.data :=
    ⟨hm2, kZ_kR hk2, trivial, by simpa only [F_zero] using low64_rows h hr1 hso2,
      sc_keep h hsc1 hso2 fun q hq ↦ touch64_safe h hq⟩
  refine (inner_loop (I := fun i d ↦ Row cx m0 rows 1 i (varsOf m0 cx.sl 1 i) kR [] d)
    (fun i hi st' hp' hh' ↦ row1 hp h hcpy hmul hA hrsz hrow hi hp' hh') (by decide) hpc2' hh).mono
    fun st' ⟨hp', hh'⟩ ↦ ?_
  refine ⟨hp', hh'.mid, kS_of hh'.known (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.head _)))) varsOf_four, ?_⟩
  have hr' := hh'.rows
  change ElemsAt st'.data.dmem (rwA m0) (F cx.sl rows 1 (half 1) 0) 4096 at hr'
  rwa [F_half] at hr'

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
