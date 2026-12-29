module

public import Bridge.VmAsm.Statement.BinaryArm
import all Bridge.Elf.Arm.BinaryBridge

/-! The layout recovered by `check-linked-elf-vm-arm --no-require-caller` from the linked AArch64 harness of `run/check.sh --arch arm`. -/

namespace VmAsm.Witness.Arm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustc.ElfWitness
open VmAsm.Statement.Arm VmAsm.Statement.BinaryArm

@[expose] public def lay : ArmElfLayout where
  codeAddrs := [
    0x293d78, 0x285a88, 0x285b68, 0x285c90, 0x285dbc, 0x2861f0, 0x286640, 0x2866f0,
    0x286d10, 0x286d8c, 0x287fe4, 0x288098, 0x2880d4, 0x288168, 0x2881c4, 0x2881e4,
    0x28824c, 0x2882c4, 0x28833c, 0x2883b4, 0x28842c, 0x2884a4, 0x288734, 0x28889c,
    0x2888f0, 0x288950, 0x288b08, 0x288c74, 0x288ddc, 0x288f20, 0x2891f8, 0x289274,
    0x28930c, 0x289578, 0x289034, 0x289624, 0x289688, 0x2897dc, 0x28983c, 0x2898b4,
    0x289a0c, 0x289ab4, 0x289f60, 0x289f84, 0x28a158, 0x28a448, 0x28a958, 0x28a998,
    0x28adf4, 0x28b7ac, 0x28baa0, 0x28bbe8, 0x28c050, 0x28c088, 0x28c180, 0x28c220,
    0x28c624, 0x28c8f8, 0x28cb34, 0x28cc48, 0x28cfc0, 0x28d10c, 0x28d70c, 0x28e1c0,
    0x28e244, 0x28e320, 0x28e890, 0x28e960, 0x28ea64, 0x28ec38, 0x28efec, 0x28f0d8,
    0x28f470, 0x28f514, 0x28f7f4, 0x28fa08, 0x28fb1c, 0x28fd88, 0x28fe3c, 0x290130,
    0x2902f8, 0x290408, 0x29050c, 0x290594, 0x29065c, 0x290768, 0x290854, 0x290c1c,
    0x290ca4, 0x290d50, 0x290f70, 0x290f14, 0x291128, 0x2912d4, 0x29134c, 0x291420,
    0x2914d0, 0x291544, 0x291658, 0x2916e4, 0x29176c, 0x2919c0, 0x291a40, 0x291d70,
    0x291e34, 0x291ec0, 0x292220, 0x29225c, 0x2922ac, 0x292324, 0x2924c4, 0x2927a4,
    0x2929f0, 0x292b70, 0x292cbc, 0x292e04, 0x292e9c, 0x293070, 0x2932d8, 0x293478,
    0x2935d8, 0x29396c, 0x293b74, 0x293be4, 0x293d5c, 0x293e30, 0x293e7c,
  ]
  rodataAddrs := [
    0x20ba28, 0x20ba40, 0x20ba58, 0x20c358, 0x20ca18, 0x20ca98, 0x20cb58, 0x20cb70,
    0x20cbf0, 0x20cc58, 0x20d668, 0x20d728, 0x20ea48, 0x20edc8, 0x20f148, 0x20f458,
    0x20f520, 0x210400, 0x210620, 0x213390, 0x21bd70, 0x21be42,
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
