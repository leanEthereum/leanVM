module

public import VmAsm.Statement.BinaryArm
import all Elf.Arm.BinaryBridge

/-! The layout recovered by `check-linked-elf-vm-arm` from the linked AArch64 bindings library. -/

namespace VmAsm.Witness.Arm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustc.ElfWitness
open VmAsm.Statement.Arm VmAsm.Statement.BinaryArm

@[expose] public def lay : ArmElfLayout where
  codeAddrs := [
    0x1ac124, 0x19db84, 0x19dc44, 0x19dd28, 0x19de1c, 0x19e224, 0x19e5b4, 0x19e630,
    0x19e904, 0x19e980, 0x19fbd8, 0x19fc8c, 0x19fcdc, 0x19fd10, 0x19fda4, 0x19fe08,
    0x19fe28, 0x19fe58, 0x19fec0, 0x19ff28, 0x19ff90, 0x19fff8, 0x1a0060, 0x1a00b4,
    0x1a02c4, 0x1a092c, 0x1a0964, 0x1a0994, 0x1a0b18, 0x1a0c64, 0x1a0dd0, 0x1a0f14,
    0x1a0fdc, 0x1a1054, 0x1a10c4, 0x1a1330, 0x1a13ec, 0x1a1424, 0x1a1568, 0x1a15dc,
    0x1a1658, 0x1a172c, 0x1a1934, 0x1a1f00, 0x1a1f24, 0x1a20f8, 0x1a2438, 0x1a28b0,
    0x1a2910, 0x1a2bf4, 0x1a36b4, 0x1a3a38, 0x1a3f6c, 0x1a430c, 0x1a4344, 0x1a442c,
    0x1a4528, 0x1a4904, 0x1a4af8, 0x1a4c84, 0x1a4d5c, 0x1a50cc, 0x1a5208, 0x1a53fc,
    0x1a590c, 0x1a63b4, 0x1a6470, 0x1a6514, 0x1a69d4, 0x1a6b94, 0x1a6ce0, 0x1a6d6c,
    0x1a70f4, 0x1a7228, 0x1a729c, 0x1a7a14, 0x1a7c34, 0x1a7ec4, 0x1a8054, 0x1a8198,
    0x1a8418, 0x1a84cc, 0x1a8748, 0x1a88a8, 0x1a8bf0, 0x1a8d28, 0x1a8db0, 0x1a8e4c,
    0x1a8f24, 0x1a8fec, 0x1a9328, 0x1a93ac, 0x1a9458, 0x1a961c, 0x1a9678, 0x1a97b4,
    0x1a9804, 0x1a9860, 0x1a98cc, 0x1a9940, 0x1a9a54, 0x1a9ac0, 0x1a9b4c, 0x1a9e14,
    0x1a9e94, 0x1aa0a0, 0x1aa164, 0x1aa1e8, 0x1aa548, 0x1aa584, 0x1aa5d8, 0x1aa698,
    0x1aa838, 0x1aaad8, 0x1aab8c, 0x1aadd4, 0x1aaf54, 0x1ab07c, 0x1ab160, 0x1ab220,
    0x1ab43c, 0x1ab65c, 0x1ab848, 0x1ab9e8, 0x1abd78, 0x1abf6c, 0x1abfdc, 0x1ac108,
    0x1ac1dc, 0x1ac228,
  ]
  rodataAddrs := [
    0x6ea28, 0x6f2e8, 0x6f828, 0x6f8a8, 0x6f968, 0x6f9d0, 0x703c0, 0x704b0,
    0x71080, 0x713f0, 0x71760, 0x5e9a0, 0x71a70, 0x71af8, 0x72638, 0x72818,
    0x74fc8, 0x7abd8, 0x7ac9a,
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
public theorem addrLowerBound (j : Nat) : 0x5e9a0 ≤ (Host.addrOf j).toBitVec.toNat := by
  have hstart : (lay.flatLayout vmArmElfSpec).start.toBitVec.toNat = 0x5e9a0 := by
    decide +kernel
  have hne : lay.sortedSections vmArmElfSpec ≠ [] := by decide +kernel
  rw [← hstart]
  exact flatAddrLowerBound vmArmElfSpec lay lay_structuralOk hne j

end VmAsm.Witness.Arm
