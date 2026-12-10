module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.FoldR01
public import NativeRustcVmX64.KeccakGkr.KeccakOpen.FoldR5

/-! # `keccak_open`: the six in-place rounds -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVm.Field (ScaledAt)

public section

/-- The six in-place rounds, each with its `Scaled`, preserving the frame and all non-output
memory. -/
theorem fold_run [Host] {k : Nat} (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hfill : Spec (Labels.label NativeRustcVmX64.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost)
    (hcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW} {m0 : MachineData} (h : PreOk a s c m0)
    {cx : Cx} (hA : cx.a = a) {rows : Array (Array EW)}
    (hrsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b6Offset))
    (hm : Mid cx m0 24 st.data) (hk : KAt m0 (varsOf m0 cx.sl 0 0) kR st.data)
    (hr : ElemsAt st.data.dmem (rwA m0) (Fr cx.sl rows 0) 4096)
    (hsc : ScaledAt st.data.dmem (scA m0) (Scaled.fill (cx.sl.getD 0 0))) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b99Offset) ∧
      Mid cx m0 24 st'.data ∧ ElemsAt st'.data.dmem (rwA m0) (Fr cx.sl rows 6) 4096) st := by
  refine (round0 hp h hcpy hmul hA hrsz hrow hpc hm hk hr hsc).bind fun st ⟨hpc, hm, hk, hr⟩ ↦ ?_
  refine (round1 hp h hcpy hmul hfill hA hrsz hrow hpc hm hk hr).bind fun st ⟨hpc, hm, hk, hr⟩ ↦ ?_
  refine (round2 hp h hcpy hmul hA hrsz hrow hfill hpc hm hk trivial hr).bind
    fun st ⟨hpc, hm, hk, hw, hr⟩ ↦ ?_
  refine (round3 hp h hcpy hmul hA hrsz hrow hfill hpc hm hk hw hr).bind
    fun st ⟨hpc, hm, hk, hw, hr⟩ ↦ ?_
  refine (round4 hp h hcpy hmul hA hrsz hrow hfill hpc hm hk hw hr).bind
    fun st ⟨hpc, hm, hk, hw, hr⟩ ↦ ?_
  exact round5 hp h hcpy hmul hfill hA hrsz hrow hpc hm hk hw hr

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
