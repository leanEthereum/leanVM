module

public import NativeRustcVmArm.Bus.BytecodeShare.Loop

namespace NativeRustcVmArm.Bus.BytecodeShare

open NativeRustcArm NativeRustcVmArm.Vm.BytecodeShare
open NativeVm.Model (TState)
/-- The placed ARM `bytecode_share`: a cubic slot sumcheck and an evaluation check, followed
by the exact bytecode-point copy. -/
public theorem bytecodeShare_spec [Host] {a : NativeRustcVm.Region} {s : TState} {k : Nat}
    (hp : Placed code k) (hrs : ReadSpec a) (hc : ClearSpec) (hsc : PlainSpec a)
    (hek : KernelSpec) (hdot : DotSpec) (hmul : MulSpec) :
    Spec (Kraken.Labels.label! entryLabel) (BytecodeSharePre a s) (BytecodeSharePost a s) := by
  refine enter hp hrs fun h hf hr hsh hts hread ↦ ?_
  refine rounds hp h hrs hc hsc hf hr hsh hts hread fun hf hr h25 h28 h27 h26 hsh hv hsp hsz hts hres ↦ ?_
  exact check hp h hc hek hdot hmul hf hr h25 h28 h27 h26 hsh hv hsp hsz hts hres (copy hp h)

end NativeRustcVmArm.Bus.BytecodeShare
