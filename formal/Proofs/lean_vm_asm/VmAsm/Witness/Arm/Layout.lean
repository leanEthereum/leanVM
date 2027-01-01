module

public import Bridge.VmAsm.Statement.BinaryArm
import all Bridge.Elf.Arm.BinaryBridge

/-! The layout recovered by `check-linked-elf-vm-arm --no-require-caller` from the linked AArch64 harness of `run/check.sh --arch arm`. -/

namespace VmAsm.Witness.Arm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustc.ElfWitness
open VmAsm.Statement.Arm VmAsm.Statement.BinaryArm

@[expose] public def lay : ArmElfLayout where
  codeAddrs := [
    0x299214, 0x28ae78, 0x28af58, 0x28b080, 0x28b1ac, 0x28b5e0, 0x28ba30, 0x28bae0,
    0x28c100, 0x28c17c, 0x28d550, 0x28d604, 0x28d640, 0x28d6d4, 0x28d730, 0x28d750,
    0x28d7b8, 0x28d830, 0x28d8a8, 0x28d920, 0x28d998, 0x28da10, 0x28dc9c, 0x28de04,
    0x28de58, 0x28deb8, 0x28e070, 0x28e1dc, 0x28e344, 0x28e488, 0x28e760, 0x28e7dc,
    0x28e874, 0x28eaac, 0x28e59c, 0x28eb44, 0x28eba8, 0x28ecfc, 0x28ed5c, 0x28edd4,
    0x28ef2c, 0x28efd4, 0x28f480, 0x28f498, 0x28f664, 0x28f96c, 0x28fe78, 0x28feb8,
    0x290314, 0x290ccc, 0x290fc0, 0x291108, 0x291570, 0x2915a8, 0x2916a0, 0x291740,
    0x291b44, 0x291e18, 0x292054, 0x292168, 0x292550, 0x292718, 0x292e08, 0x2939e0,
    0x293a64, 0x293b40, 0x2940b0, 0x294180, 0x294284, 0x294454, 0x294808, 0x2948f4,
    0x294c8c, 0x294d30, 0x295010, 0x295224, 0x295338, 0x2955a4, 0x295658, 0x29594c,
    0x295b14, 0x295c24, 0x295d30, 0x295db8, 0x295e80, 0x295f8c, 0x296078, 0x296440,
    0x2964c8, 0x296574, 0x296794, 0x296738, 0x29694c, 0x296af8, 0x296b70, 0x296c44,
    0x296cf4, 0x296d68, 0x296e7c, 0x296f08, 0x296f90, 0x2971e4, 0x29725c, 0x29758c,
    0x297650, 0x2976dc, 0x297a3c, 0x297a78, 0x297ac8, 0x297b40, 0x297ce0, 0x297e24,
    0x298018, 0x298198, 0x2982e4, 0x29842c, 0x2984c4, 0x2986a0, 0x298908, 0x2924c8,
    0x298aa8, 0x298e40, 0x299030, 0x2990a0, 0x2991f8, 0x2992cc, 0x299318
  ]
  rodataAddrs := [
    0x20ba28, 0x20ba40, 0x20ba58, 0x20ca18, 0x20e2d8, 0x20e358, 0x20e418, 0x20e430,
    0x20e4b0, 0x20e518, 0x20ee08, 0x20eec8, 0x210668, 0x210988, 0x210ca8, 0x210f58,
    0x211020, 0x211f00, 0x212120, 0x2149d0, 0x221210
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
