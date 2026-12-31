module

public import NativeRustcVmArm.Bus.Fingerprints.Finish

namespace NativeRustcVmArm.Bus.Fingerprints

open NativeRustcArm NativeRustcVmArm.Vm.Fingerprints

/-- The placed ARM `fingerprints` computes four cubic dot products with the prepared indices
and adds the bytecode share to the final result. -/
public theorem fingerprints_spec [Host] {k : Nat} (hp : Placed code k) (hd : DotSpec) :
    Spec (Labels.label entryLabel) FingerprintsPre FingerprintsPost := by
  intro m h
  have h := pre h
  exact state hp h hd fun m f r h0 ↦ inputs hp h hd f r h0 fun m f r h0 h1 ↦
    memory hp h hd f r h0 h1 fun m f r h0 h1 h2 ↦ bytecode hp h hd f r h0 h1 h2

end NativeRustcVmArm.Bus.Fingerprints
