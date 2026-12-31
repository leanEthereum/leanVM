module

public import Bridge.VmAsm.Statement.BinaryArm
import all Bridge.Elf.Arm.BinaryBridge

/-! The layout recovered by `check-linked-elf-vm-arm --no-require-caller` from the linked AArch64 harness of `run/check.sh --arch arm`. -/

namespace VmAsm.Witness.Arm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustc.ElfWitness
open VmAsm.Statement.Arm VmAsm.Statement.BinaryArm

@[expose] public def lay : ArmElfLayout where
  codeAddrs := [
    0x293c18, 0x285828, 0x285908, 0x285a30, 0x285b5c, 0x285f90, 0x2863e0, 0x286490,
    0x286ab0, 0x286b2c, 0x287f00, 0x287fb4, 0x287ff0, 0x288084, 0x2880e0, 0x288100,
    0x288168, 0x2881e0, 0x288258, 0x2882d0, 0x288348, 0x2883c0, 0x288650, 0x2887b8,
    0x28880c, 0x28886c, 0x288a24, 0x288b90, 0x288cf8, 0x288e3c, 0x289114, 0x289190,
    0x289228, 0x289460, 0x288f50, 0x2894f8, 0x28955c, 0x2896b0, 0x289710, 0x289788,
    0x2898e0, 0x289988, 0x289e34, 0x289e58, 0x28a024, 0x28a314, 0x28a824, 0x28a864,
    0x28acc0, 0x28b678, 0x28b96c, 0x28bab4, 0x28bf1c, 0x28bf54, 0x28c04c, 0x28c0ec,
    0x28c4f0, 0x28c7c4, 0x28ca00, 0x28cb14, 0x28ce8c, 0x28cfd8, 0x28d5d8, 0x28e08c,
    0x28e110, 0x28e1ec, 0x28e75c, 0x28e82c, 0x28e930, 0x28eb00, 0x28eeb4, 0x28efa0,
    0x28f338, 0x28f3dc, 0x28f6bc, 0x28f8d0, 0x28f9e4, 0x28fc50, 0x28fd04, 0x28fff8,
    0x2901c0, 0x2902d0, 0x2903dc, 0x290464, 0x29052c, 0x290638, 0x290724, 0x290aec,
    0x290b74, 0x290c20, 0x290e40, 0x290de4, 0x290ff8, 0x2911a4, 0x29121c, 0x2912f0,
    0x2913a0, 0x291414, 0x291528, 0x2915b4, 0x29163c, 0x291890, 0x291908, 0x291c38,
    0x291cfc, 0x291d88, 0x2920e8, 0x292124, 0x292174, 0x2921ec, 0x29238c, 0x292664,
    0x2928b0, 0x292a30, 0x292b7c, 0x292cc4, 0x292d5c, 0x292f30, 0x293198, 0x293338,
    0x293498, 0x29382c, 0x293a34, 0x293aa4, 0x293bfc, 0x293cd0, 0x293d1c,
  ]
  rodataAddrs := [
    0x20ba28, 0x20ba40, 0x20ba58, 0x20c358, 0x20ca18, 0x20ca98, 0x20cb58, 0x20cb70,
    0x20cbf0, 0x20cc58, 0x20d668, 0x20d728, 0x20ea18, 0x20ed98, 0x20f118, 0x20f428,
    0x20f4f0, 0x2103d0, 0x2105f0, 0x213360, 0x21bb40, 0x21bc10,
  ]

/-- The recovered layout also passes the structural checks in the kernel. -/
public theorem lay_structuralOk : lay.structuralOk vmArmElfSpec = true := by decide +kernel

/-- The `LinkedElfVerifyConfined` host at the recovered layout. -/
public instance host : Host := mkArmHost vmArmElfSpec lay lay_structuralOk

public theorem allPlaced : AllPlaced :=
  (lay.structuralOk_layout vmArmElfSpec lay_structuralOk).1

public theorem tableAddress (i : Nat) (hi : i < NativeRustcVmArm.tableLabels.length) :
    (label NativeRustcVmArm.tableLabels[i]).toBitVec =
      BitVec.ofNat 64 (lay.rodataAddrs.getD i 0) := by
  have h := (lay.structuralOk_layout vmArmElfSpec lay_structuralOk).2 i (by
    simpa only [vmArmElfSpec, List.length_map] using hi)
  exact congrArg Int64.toBitVec (by simpa only [vmArmElfSpec, List.getElem_map] using h)

private theorem flatAddrLowerBound (spec : ArmElfSpec) (l : ArmElfLayout)
    (hst : l.structuralOk spec = true) (hne : l.sortedSections spec ≠ [])
    (j : Nat) :
    letI : Host := mkArmHost spec l hst
    (l.flatLayout spec).start.toBitVec.toNat ≤ (Host.addrOf j).toBitVec.toNat := by
  let localHost : Host := mkArmHost spec l hst
  have hok := hst
  simp only [ArmElfLayout.structuralOk, Bool.and_eq_true] at hok
  have hno : Host.exe.startAddr.toBitVec.toNat +
      Host.exe.sizeBefore Host.exe.program.length < 2 ^ 64 :=
    flatSecsOk_noWrap (l.flatLayout spec) (.int64 0)
      (l.sortedSections spec) hne rfl hok.1.2
  have hj := sizeBefore_le_total Host.exe j
  change Host.exe.startAddr.toBitVec.toNat ≤
    (Host.exe.startAddr + Int64.ofNat (Host.exe.sizeBefore j)).toBitVec.toNat
  rw [int64_add_ofNat_toNat_eq (by omega)]
  omega

/-- Every directive address in the flattened layout is at or above its first table. -/
public theorem addrLowerBound (j : Nat) : 0x20ba28 ≤ (Host.addrOf j).toBitVec.toNat := by
  have hstart : (lay.flatLayout vmArmElfSpec).start.toBitVec.toNat = 0x20ba28 := by
    decide +kernel
  have hne : lay.sortedSections vmArmElfSpec ≠ [] := by decide +kernel
  rw [← hstart]
  exact flatAddrLowerBound vmArmElfSpec lay lay_structuralOk hne j

end VmAsm.Witness.Arm
