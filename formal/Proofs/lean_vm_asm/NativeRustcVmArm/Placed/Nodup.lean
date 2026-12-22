module

public import NativeRustcVmArm.Placed.Basic
public import Bridge.NativeRustcVmArm.Code.Vm
public meta import Bridge.Elf.ElfWitness
public meta import Bridge.NativeRustcVmArm.Code.Vm

/-!
# The labels of `leanvm_verify`'s program are distinct

One kernel check over the program: the labels' numbers (`labelKey`) pairwise distinct
(`allDistinct`).
-/

namespace NativeRustcVmArm.Placement

open NativeRustc.ElfWitness

set_option Elab.async false

/-- **The program's labels are pairwise distinct.** -/
public theorem labels_nodup : (progLabels Vm.code).Nodup :=
  nodup_of_labelKeys (allDistinct_sound (by native_decide))

end NativeRustcVmArm.Placement
