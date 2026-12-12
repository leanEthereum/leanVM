module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Check.Factors
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Check.Finish

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeVm.Model NativeRustcVmArm.Vm.KeccakOpen
open NativeRustcVm (Region EWsAt)
open NativeRustcVm.KeccakGkr (off addInputWindows addInputWindows_size)
open Check

public section

variable [Host] {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m0 : MachineData} {k : Nat}

/-- The windowed rows are ready: evaluate the factors, check the opening, and return. -/
theorem check_run (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0)
    (hmul : MulSpec) (hmle : MleSpec) (heq : EqSpec) (hdot : DotSpec)
    {t : TState} {p sl : Array EW} {gamma value : EW} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b36Offset)) (hb : Body m0 st.data)
    (data : DataAt a m0 t p sl gamma value st.data)
    (h19 : st.data.regs.X19 = m0.regs.X2) (h22 : st.data.regs.X22.toBitVec = oA m0)
    (h24 : st.data.regs.X24.toBitVec = off (oA m0) 8)
    (hinputs : EWsAt st.data.dmem (inRowA m0) (inputRow inst.size claim p).toList)
    (hrow : EWsAt st.data.dmem (comRowA m0)
      (addInputWindows gamma iw (slotKernel inst.size p) (committedRow inst.size first p)).toList)
    (hrun : runOpen s inst first claim iw m0 =
      if checkValue inst first claim iw gamma p sl == value then some ((p, sl), t) else none) :
    Eventually (step1 Host.exe) (fun z ↦ z.pc = retOf m0 ∧
      KeccakOpenPost a s inst first claim iw m0 z.data) st := by
  refine factors hp h hmul hmle heq hpc hb data h19 h22 h24 fun z hz hb' hs h22' hIn hInst ↦ ?_
  refine finish hp h hmul hdot data hinputs (NativeVm.Math.Keccak.slotRow_size ..) hrow
    (by rw [addInputWindows_size]; exact NativeVm.Math.Keccak.slotRow_size ..)
    hz hb' hs h22' hIn hInst fun ret hpcRet hbRet hsRet hv ↦ ?_
  change ret.data.regs.X0 = okWord (checkValue inst first claim iw gamma p sl == value) at hv
  refine return_run hp h hpcRet hbRet ?_ fun p' sl' t' hr ↦ ?_
  · rw [hv, hrun]
    cases (checkValue inst first claim iw gamma p sl == value) <;> rfl
  · rw [hrun] at hr
    split at hr
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Option.some.inj hr
      have hd := hsRet.data h data
      exact ⟨hd.ts, hd.out⟩
    · contradiction

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
