module

public import Bridge.VmAsm.Statement.BinaryArm
import all Bridge.Elf.Arm.BinaryBridge

/-! The layout recovered by `check-linked-elf-vm-arm --no-require-caller` from the linked AArch64 harness of `run/check.sh --arch arm`. -/

namespace VmAsm.Witness.Arm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustc.ElfWitness
open VmAsm.Statement.Arm VmAsm.Statement.BinaryArm

@[expose] public def lay : ArmElfLayout where
  codeAddrs := [
    0x293b40, 0x285858, 0x285938, 0x285a60, 0x285b8c, 0x285fc0, 0x286410, 0x2864c0,
    0x286ae0, 0x286b5c, 0x287db4, 0x287e68, 0x287ea4, 0x287f38, 0x287f94, 0x287fb4,
    0x28801c, 0x288094, 0x28810c, 0x288184, 0x2881fc, 0x288274, 0x288504, 0x28866c,
    0x2886c0, 0x288720, 0x2888d8, 0x288a44, 0x288bac, 0x288cf0, 0x288fc8, 0x289044,
    0x2890dc, 0x289348, 0x288e04, 0x2893f4, 0x289458, 0x2895ac, 0x28960c, 0x289684,
    0x2897dc, 0x289884, 0x289d30, 0x289d54, 0x289f28, 0x28a218, 0x28a728, 0x28a768,
    0x28abc4, 0x28b57c, 0x28b870, 0x28b9b8, 0x28be20, 0x28be58, 0x28bf50, 0x28bff0,
    0x28c3f4, 0x28c6c8, 0x28c904, 0x28ca18, 0x28cd90, 0x28cedc, 0x28d4dc, 0x28df90,
    0x28e014, 0x28e0f0, 0x28e660, 0x28e730, 0x28e834, 0x28ea08, 0x28edbc, 0x28eea8,
    0x28f240, 0x28f2e4, 0x28f5c4, 0x28f7d8, 0x28f8ec, 0x28fb58, 0x28fc0c, 0x28ff00,
    0x2900c8, 0x2901d8, 0x2902dc, 0x290364, 0x29042c, 0x290538, 0x290624, 0x2909ec,
    0x290a74, 0x290b20, 0x290d40, 0x290ce4, 0x290ef8, 0x2910a4, 0x29111c, 0x2911f0,
    0x2912a0, 0x291314, 0x291428, 0x2914b4, 0x29153c, 0x291790, 0x291810, 0x291b40,
    0x291c04, 0x291c90, 0x291ff0, 0x29202c, 0x29207c, 0x2920f4, 0x292294, 0x29256c,
    0x2927b8, 0x292938, 0x292a84, 0x292bcc, 0x292c64, 0x292e38, 0x2930a0, 0x293240,
    0x2933a0, 0x293734, 0x29393c, 0x2939ac, 0x293b24, 0x293bf8, 0x293c44,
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
