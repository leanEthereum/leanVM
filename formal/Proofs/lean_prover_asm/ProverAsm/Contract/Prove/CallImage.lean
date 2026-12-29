module

public import ProverAsm.Contract.Prove.LoadedImage

/-!
# The image at a call

`CallImage` is `LoadedImage` without the statics' values: the linked addresses, the static bytes, the loader's words and where the objects lie. It holds at a process's first call
and at a later one.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

variable [Kraken.Labels] {I : Image} {σ : RtState} {tb : BitVec 64} {off n unit : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {m : MachineData}

/-- **The image at a call**, cold or not: `LoadedImage` without the values of the statics. -/
structure CallImage (I : Image) (σ : RtState) (tb : BitVec 64) (off n unit : Nat) (R : BitVec 64 → Prop)
    (buf : BitVec 64) (cap : Nat) (m : MachineData) : Prop where
  link : LinkOk I
  file : FileAt I m.dmem
  loader : LoaderAt I off m
  held : HeldApart I σ tb n unit R buf cap m

theorem LoadedImage.callImage (h : LoadedImage I σ tb off n unit R buf cap m) :
    CallImage I σ tb off n unit R buf cap m := ⟨h.link, h.file, h.loader, h.held⟩

end

end ProverAsm.Contract.Prove.EntryImage
