module

public import VmAsm.Statement.BinaryArm
import all Elf.Arm.BinaryBridge

/-! The layout recovered by `check-linked-elf-vm-arm` from the linked AArch64 bindings library. -/

namespace VmAsm.Witness.Arm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustc.ElfWitness
open VmAsm.Statement.Arm VmAsm.Statement.BinaryArm

@[expose] public def lay : ArmElfLayout where
  codeAddrs := [
    0x1aa5c4, 0x19bd9c, 0x19be7c, 0x19bfa4, 0x19c0d0, 0x19c504, 0x19c954, 0x19ca04,
    0x19d024, 0x19d0a0, 0x19e2f8, 0x19e3ac, 0x19e3e8, 0x19e47c, 0x19e4d8, 0x19e4f8,
    0x19e560, 0x19e5d8, 0x19e650, 0x19e6c8, 0x19e740, 0x19e9d0, 0x19eb38, 0x19eb8c,
    0x19ebec, 0x19eda4, 0x19ef10, 0x19f078, 0x19f1bc, 0x19f494, 0x19f510, 0x19f5a8,
    0x19f814, 0x19f2d0, 0x19f8c0, 0x19f924, 0x19fa78, 0x19fad8, 0x19fb50, 0x19fca8,
    0x19fd50, 0x1a01fc, 0x1a0220, 0x1a03f4, 0x1a06e0, 0x1a0bd8, 0x1a0c18, 0x1a1074,
    0x1a1a2c, 0x1a1d44, 0x1a1e8c, 0x1a22f4, 0x1a232c, 0x1a2404, 0x1a24a4, 0x1a28a8,
    0x1a2b7c, 0x1a2db8, 0x1a2ecc, 0x1a323c, 0x1a3388, 0x1a3580, 0x1a3b84, 0x1a4970,
    0x1a49f4, 0x1a4ad0, 0x1a5040, 0x1a5110, 0x1a5214, 0x1a53e8, 0x1a579c, 0x1a5888,
    0x1a5c20, 0x1a5cc4, 0x1a5f4c, 0x1a615c, 0x1a6270, 0x1a64c8, 0x1a657c, 0x1a6870,
    0x1a69d0, 0x1a6ae0, 0x1a6be4, 0x1a6c6c, 0x1a6d34, 0x1a6e40, 0x1a6f2c, 0x1a72f4,
    0x1a7390, 0x1a743c, 0x1a765c, 0x1a7600, 0x1a7814, 0x1a79c0, 0x1a7a38, 0x1a7b0c,
    0x1a7bbc, 0x1a7c30, 0x1a7d44, 0x1a7dd0, 0x1a7e58, 0x1a80ac, 0x1a812c, 0x1a8444,
    0x1a8508, 0x1a8594, 0x1a88f4, 0x1a8930, 0x1a8980, 0x1a89f8, 0x1a8b98, 0x1a8e54,
    0x1a8f58, 0x1a91a4, 0x1a9324, 0x1a9470, 0x1a95b8, 0x1a9658, 0x1a98d4, 0x1a9b3c,
    0x1a9ce4, 0x1a9e44, 0x1aa1d8, 0x1aa3e0, 0x1aa450, 0x1aa5a8, 0x1aa67c, 0x1aa6c8,
  ]
  rodataAddrs := [
    0x6bc28, 0x6bc40, 0x6bc58, 0x6c518, 0x6ca58, 0x6cad8, 0x6cb98, 0x6cbb0,
    0x6cc30, 0x6cc98, 0x6d688, 0x6d778, 0x6e9c0, 0x6ed30, 0x6f0a0, 0x6f3b0,
    0x6f478, 0x6ffb8, 0x70198, 0x72ea8, 0x7b668, 0x7b731,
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
public theorem addrLowerBound (j : Nat) : 0x6bc28 ≤ (Host.addrOf j).toBitVec.toNat := by
  have hstart : (lay.flatLayout vmArmElfSpec).start.toBitVec.toNat = 0x6bc28 := by
    decide +kernel
  have hne : lay.sortedSections vmArmElfSpec ≠ [] := by decide +kernel
  rw [← hstart]
  exact flatAddrLowerBound vmArmElfSpec lay lay_structuralOk hne j

end VmAsm.Witness.Arm
