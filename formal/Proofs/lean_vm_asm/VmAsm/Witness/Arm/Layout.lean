module

public import Bridge.VmAsm.Statement.BinaryArm
import all Bridge.Elf.Arm.BinaryBridge

/-! The layout recovered by `check-linked-elf-vm-arm --no-require-caller` from the linked AArch64 harness of `run/check.sh --arch arm`. -/

namespace VmAsm.Witness.Arm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustc.ElfWitness
open VmAsm.Statement.Arm VmAsm.Statement.BinaryArm

@[expose] public def lay : ArmElfLayout where
  codeAddrs := [
    0x293d5c, 0x285828, 0x285908, 0x285a30, 0x285b5c, 0x285f90, 0x2863e0, 0x286490,
    0x286ab0, 0x286b2c, 0x287f00, 0x287fb4, 0x287ff0, 0x288084, 0x2880e0, 0x288100,
    0x288168, 0x2881e0, 0x288258, 0x2882d0, 0x288348, 0x2883c0, 0x28864c, 0x2887b4,
    0x288808, 0x288868, 0x288a20, 0x288b8c, 0x288cf4, 0x288e38, 0x289110, 0x28918c,
    0x289224, 0x28945c, 0x288f4c, 0x2894f4, 0x289558, 0x2896ac, 0x28970c, 0x289784,
    0x2898dc, 0x289984, 0x289e30, 0x289e48, 0x28a014, 0x28a304, 0x28a814, 0x28a854,
    0x28acb0, 0x28b668, 0x28b95c, 0x28baa4, 0x28bf0c, 0x28bf44, 0x28c03c, 0x28c0dc,
    0x28c4e0, 0x28c7b4, 0x28c9f0, 0x28cb04, 0x28cf1c, 0x28d0e4, 0x28d7d4, 0x28e344,
    0x28e3c8, 0x28e4a4, 0x28ea14, 0x28eae4, 0x28ebe8, 0x28edb8, 0x28f16c, 0x28f258,
    0x28f5f0, 0x28f694, 0x28f974, 0x28fb88, 0x28fc9c, 0x28ff08, 0x28ffbc, 0x2902b0,
    0x290478, 0x290588, 0x290694, 0x29071c, 0x2907e4, 0x2908f0, 0x2909dc, 0x290da4,
    0x290e2c, 0x290ed8, 0x2910f8, 0x29109c, 0x2912b0, 0x29145c, 0x2914d4, 0x2915a8,
    0x291658, 0x2916cc, 0x2917e0, 0x29186c, 0x2918f4, 0x291b48, 0x291bc0, 0x291ef0,
    0x291fb4, 0x292040, 0x2923a0, 0x2923dc, 0x29242c, 0x2924a4, 0x292644, 0x29291c,
    0x292b68, 0x292ce8, 0x292e34, 0x292f7c, 0x293014, 0x2931e8, 0x293450, 0x28ce94,
    0x2935f0, 0x293984, 0x293b78, 0x293be8, 0x293d40, 0x293e14, 0x293e60
  ]
  rodataAddrs := [
    0x20ba28, 0x20ba40, 0x20ba58, 0x20c358, 0x20ca18, 0x20ca98, 0x20cb58, 0x20cb70,
    0x20cbf0, 0x20cc58, 0x20d668, 0x20d728, 0x20ea18, 0x20ed98, 0x20f118, 0x20f428,
    0x20f4f0, 0x2103d0, 0x2105f0, 0x213360, 0x21bb40, 0x21bc10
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
