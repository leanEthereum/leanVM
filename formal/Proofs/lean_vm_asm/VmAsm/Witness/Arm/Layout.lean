module

public import Bridge.VmAsm.Statement.BinaryArm
import all Bridge.Elf.Arm.BinaryBridge

/-! The layout recovered by `check-linked-elf-vm-arm --no-require-caller` from the linked AArch64 harness of `run/check.sh --arch arm`. -/

namespace VmAsm.Witness.Arm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustc.ElfWitness
open VmAsm.Statement.Arm VmAsm.Statement.BinaryArm

@[expose] public def lay : ArmElfLayout where
  codeAddrs := [
    0x29a33c, 0x28bf98, 0x28c078, 0x28c1a0, 0x28c2cc, 0x28c700, 0x28cb50, 0x28cc00,
    0x28d220, 0x28d29c, 0x28e670, 0x28e724, 0x28e760, 0x28e7f4, 0x28e850, 0x28e870,
    0x28e8d8, 0x28e950, 0x28e9c8, 0x28ea40, 0x28eab8, 0x28eb30, 0x28edbc, 0x28ef24,
    0x28ef78, 0x28efd8, 0x28f190, 0x28f2fc, 0x28f464, 0x28f5a8, 0x28f880, 0x28f8fc,
    0x28f994, 0x28fbcc, 0x28f6bc, 0x28fc64, 0x28fcc8, 0x28fe1c, 0x28fe7c, 0x28fef4,
    0x29004c, 0x2900f4, 0x2905a0, 0x2905b8, 0x290784, 0x290a88, 0x290f94, 0x290fd4,
    0x291430, 0x291de8, 0x2920dc, 0x292224, 0x29268c, 0x2926c4, 0x2927bc, 0x29285c,
    0x292c60, 0x292f34, 0x293170, 0x293284, 0x29367c, 0x293844, 0x293f34, 0x294b08,
    0x294b8c, 0x294c68, 0x2951d8, 0x2952a8, 0x2953ac, 0x29557c, 0x295930, 0x295a1c,
    0x295db4, 0x295e58, 0x296138, 0x29634c, 0x296460, 0x2966cc, 0x296780, 0x296a74,
    0x296c3c, 0x296d4c, 0x296e58, 0x296ee0, 0x296fa8, 0x2970b4, 0x2971a0, 0x297568,
    0x2975f0, 0x29769c, 0x2978bc, 0x297860, 0x297a74, 0x297c20, 0x297c98, 0x297d6c,
    0x297e1c, 0x297e90, 0x297fa4, 0x298030, 0x2980b8, 0x29830c, 0x298384, 0x2986b4,
    0x298778, 0x298804, 0x298b64, 0x298ba0, 0x298bf0, 0x298c68, 0x298e08, 0x298f4c,
    0x299140, 0x2992c0, 0x29940c, 0x299554, 0x2995ec, 0x2997c8, 0x299a30, 0x2935f4,
    0x299bd0, 0x299f68, 0x29a158, 0x29a1c8, 0x29a320, 0x29a3f4, 0x29a440
  ]
  rodataAddrs := [
    0x20ba28, 0x20ba40, 0x20ba58, 0x20ca58, 0x20e358, 0x20e3d8, 0x20e498, 0x20e4b0,
    0x20e530, 0x20e598, 0x20eee8, 0x20efa8, 0x2107a8, 0x210ae8, 0x210e28, 0x2110f8,
    0x2111c0, 0x2120a0, 0x2122c0, 0x214d10, 0x222330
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
