module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Check.Factors
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Check.Finish
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Exit

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Vm.KeccakOpen
open NativeRustcVm (Region EWsAt)
open NativeRustcVm.KeccakGkr (off addInputWindows addInputWindows_size)
open Check

set_option linter.concreteInstances false

public section

variable [Host] {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m : MachineData} {k : Nat}

/-- The windowed rows are ready: evaluate the factors, check the opening, and return. -/
theorem check_run (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m)
    (hmul : MulSpec) (hmle : MleSpec) (heq : EqSpec) (hdot : DotSpec)
    {t : TState} {p sl : Array EW} {gamma value : EW} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + entryOff)) (hb : Body m st.data)
    (data : Opening a m t p sl st.data) (ready : Ready m gamma value 0 st.data)
    (hinputs : EWsAt st.data.dmem (inRowA m) (inputRow inst.size claim p).toList)
    (hrow : EWsAt st.data.dmem (comRowA m)
      (addInputWindows gamma iw (slotKernel inst.size p) (committedRow inst.size first p)).toList)
    (hrun : runOpen s inst first claim iw m =
      if checkValue inst first claim iw gamma p sl == value then some ((p, sl), t) else none) :
    Eventually (step1 Host.exe) (fun z ↦ z.pc = retOf m ∧ KeccakOpenPost a s inst first claim iw m z.data) st := by
  refine factors hp h hmul hmle heq hpc hb data ready fun z hz hs hIn hInst ↦ ?_
  refine finish hp h hmul hdot data hinputs (NativeVm.Math.Keccak.slotRow_size ..) hrow
    (by rw [addInputWindows_size]; exact NativeVm.Math.Keccak.slotRow_size ..)
    hz hs hIn hInst fun ret hpcRet hst hv ↦ ?_
  change ret.data.regs.X0 = okWord (checkValue inst first claim iw gamma p sl == value) at hv
  refine return_run hp h hpcRet hst.body ?_ ?_
  · rw [hv, hrun]
    cases (checkValue inst first claim iw gamma p sl == value) <;> rfl
  · intro p' sl' t' hr
    rw [hrun] at hr
    split at hr
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Option.some.inj hr
      have hg := data.keep h hst
      exact ⟨hg.ts, hg.out⟩
    · contradiction

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
