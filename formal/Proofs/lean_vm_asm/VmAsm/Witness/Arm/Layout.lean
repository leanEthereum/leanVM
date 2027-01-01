module

public import Bridge.VmAsm.Statement.BinaryArm
import all Bridge.Elf.Arm.BinaryBridge

/-! The layout recovered by `check-linked-elf-vm-arm --no-require-caller` from the linked AArch64 harness of `run/check.sh --arch arm`. -/

namespace VmAsm.Witness.Arm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustc.ElfWitness
open VmAsm.Statement.Arm VmAsm.Statement.BinaryArm

@[expose] public def lay : ArmElfLayout where
  codeAddrs := [
    0x299294, 0x28aef8, 0x28afd8, 0x28b100, 0x28b22c, 0x28b660, 0x28bab0, 0x28bb60,
    0x28c180, 0x28c1fc, 0x28d5d0, 0x28d684, 0x28d6c0, 0x28d754, 0x28d7b0, 0x28d7d0,
    0x28d838, 0x28d8b0, 0x28d928, 0x28d9a0, 0x28da18, 0x28da90, 0x28dd1c, 0x28de84,
    0x28ded8, 0x28df38, 0x28e0f0, 0x28e25c, 0x28e3c4, 0x28e508, 0x28e7e0, 0x28e85c,
    0x28e8f4, 0x28eb2c, 0x28e61c, 0x28ebc4, 0x28ec28, 0x28ed7c, 0x28eddc, 0x28ee54,
    0x28efac, 0x28f054, 0x28f500, 0x28f518, 0x28f6e4, 0x28f9ec, 0x28fef8, 0x28ff38,
    0x290394, 0x290d4c, 0x291040, 0x291188, 0x2915f0, 0x291628, 0x291720, 0x2917c0,
    0x291bc4, 0x291e98, 0x2920d4, 0x2921e8, 0x2925d0, 0x292798, 0x292e88, 0x293a60,
    0x293ae4, 0x293bc0, 0x294130, 0x294200, 0x294304, 0x2944d4, 0x294888, 0x294974,
    0x294d0c, 0x294db0, 0x295090, 0x2952a4, 0x2953b8, 0x295624, 0x2956d8, 0x2959cc,
    0x295b94, 0x295ca4, 0x295db0, 0x295e38, 0x295f00, 0x29600c, 0x2960f8, 0x2964c0,
    0x296548, 0x2965f4, 0x296814, 0x2967b8, 0x2969cc, 0x296b78, 0x296bf0, 0x296cc4,
    0x296d74, 0x296de8, 0x296efc, 0x296f88, 0x297010, 0x297264, 0x2972dc, 0x29760c,
    0x2976d0, 0x29775c, 0x297abc, 0x297af8, 0x297b48, 0x297bc0, 0x297d60, 0x297ea4,
    0x298098, 0x298218, 0x298364, 0x2984ac, 0x298544, 0x298720, 0x298988, 0x292548,
    0x298b28, 0x298ec0, 0x2990b0, 0x299120, 0x299278, 0x29934c, 0x299398
  ]
  rodataAddrs := [
    0x20ba28, 0x20ba40, 0x20ba58, 0x20ca18, 0x20e2d8, 0x20e358, 0x20e418, 0x20e430,
    0x20e4b0, 0x20e518, 0x20ee08, 0x20eec8, 0x210668, 0x210988, 0x210ca8, 0x210f58,
    0x211020, 0x211f00, 0x212120, 0x2149d0, 0x221290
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
