module

public import Bridge.VmAsm.Statement.BinaryArm
import all Bridge.Elf.Arm.BinaryBridge

/-! The layout recovered by `check-linked-elf-vm-arm --no-require-caller` from the linked AArch64 harness of `run/check.sh --arch arm`. -/

namespace VmAsm.Witness.Arm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustc.ElfWitness
open VmAsm.Statement.Arm VmAsm.Statement.BinaryArm

@[expose] public def lay : ArmElfLayout where
  codeAddrs := [
    0x29994c, 0x28b5a8, 0x28b688, 0x28b7b0, 0x28b8dc, 0x28bd10, 0x28c160, 0x28c210,
    0x28c830, 0x28c8ac, 0x28dc80, 0x28dd34, 0x28dd70, 0x28de04, 0x28de60, 0x28de80,
    0x28dee8, 0x28df60, 0x28dfd8, 0x28e050, 0x28e0c8, 0x28e140, 0x28e3cc, 0x28e534,
    0x28e588, 0x28e5e8, 0x28e7a0, 0x28e90c, 0x28ea74, 0x28ebb8, 0x28ee90, 0x28ef0c,
    0x28efa4, 0x28f1dc, 0x28eccc, 0x28f274, 0x28f2d8, 0x28f42c, 0x28f48c, 0x28f504,
    0x28f65c, 0x28f704, 0x28fbb0, 0x28fbc8, 0x28fd94, 0x29009c, 0x2905a8, 0x2905e8,
    0x290a44, 0x2913fc, 0x2916f0, 0x291838, 0x291ca0, 0x291cd8, 0x291dd0, 0x291e70,
    0x292274, 0x292548, 0x292784, 0x292898, 0x292c90, 0x292e58, 0x293548, 0x294120,
    0x2941a4, 0x294280, 0x2947f0, 0x2948c0, 0x2949c4, 0x294b94, 0x294f48, 0x295034,
    0x2953cc, 0x295470, 0x295750, 0x295964, 0x295a78, 0x295ce4, 0x295d98, 0x29608c,
    0x296254, 0x296364, 0x296470, 0x2964f8, 0x2965c0, 0x2966cc, 0x2967b8, 0x296b80,
    0x296c08, 0x296cb4, 0x296ed4, 0x296e78, 0x29708c, 0x297238, 0x2972b0, 0x297384,
    0x297434, 0x2974a8, 0x2975bc, 0x297648, 0x2976d0, 0x297924, 0x29799c, 0x297ccc,
    0x297d90, 0x297e1c, 0x29817c, 0x2981b8, 0x298208, 0x298280, 0x298420, 0x29855c,
    0x298750, 0x2988d0, 0x298a1c, 0x298b64, 0x298bfc, 0x298dd8, 0x299040, 0x292c08,
    0x2991e0, 0x299578, 0x299768, 0x2997d8, 0x299930, 0x299a04, 0x299a50
  ]
  rodataAddrs := [
    0x20ba28, 0x20ba40, 0x20ba58, 0x20ca18, 0x20e2d8, 0x20e358, 0x20e418, 0x20e430,
    0x20e4b0, 0x20e518, 0x20ee68, 0x20ef28, 0x2106f8, 0x210a38, 0x210d78, 0x211048,
    0x211110, 0x211ff0, 0x212210, 0x214c60, 0x221940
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
