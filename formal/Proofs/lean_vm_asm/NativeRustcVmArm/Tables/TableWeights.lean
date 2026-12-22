module

public import NativeRustcVmArm.Tables.TableWeights.Exit

/-! `table_weights` walks the point. In each turn the six cubic multiplications extend the
model's prefix by one coordinate; `memcpy` returns exactly the six accumulated weights. -/

namespace NativeRustcVmArm.Tables.TableWeights

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TableWeights

public section

variable [Host] {k : Nat} {m0 : MachineData}

private theorem weightLoop (hp : Placed code k) (hmul : MulSpec) (hmcp : CopySpec)
    (hpre : TableWeightsPre m0) {c : Nat} {st : MachineState}
    (pc : st.pc = Host.addrOf (k + b10Offset)) (p : Head m0 c st.data) :
    Eventually (step1 Host.exe) (Goal m0) st := by
  have hst := hpre.1
  have he := hpre.2.2.2.2.1
  have hs := hpre.2.2.2.2.2
  refine adjust hp hst hs he pc p fun u pcu hu a ↦ ?_
  refine firstMul hp hmul hst hs pcu hu a fun v pcv hv ↦ ?_
  refine restMul hp hmul hst p.lt pcv hv fun w pcw hw ↦ ?_
  exact closeTurn hp hst hs p.lt pcw hw
    (fun z pcz hz ↦ weightLoop hp hmul hmcp hpre pcz hz)
    (fun z pcz hz ↦ copyOut hp hmcp hpre pcz hz)
termination_by n m0 - c
decreasing_by have := p.lt; omega

/-- The placed routine meets the exact cubic table-weights and output-frame contract. -/
theorem table_weights_spec (hp : Placed code k) (hmul : MulSpec) (hmcp : CopySpec) :
    Spec (Kraken.Labels.label! entryLabel) TableWeightsPre TableWeightsPost := by
  intro m hpre
  exact entry hp hpre (fun _ pc p ↦ weightLoop hp hmul hmcp hpre pc p)
    (fun _ pc p ↦ copyOut hp hmcp hpre pc p)

end
end NativeRustcVmArm.Tables.TableWeights
