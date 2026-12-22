module

public import Bridge.VmAsm.Statement.BinaryArm
import all Bridge.Elf.Arm.BinaryBridge

/-! The layout recovered by `check-linked-elf-vm-arm --no-require-caller` from the linked AArch64 harness of `run/check.sh --arch arm`. -/

namespace VmAsm.Witness.Arm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustc.ElfWitness
open VmAsm.Statement.Arm VmAsm.Statement.BinaryArm

@[expose] public def lay : ArmElfLayout where
  codeAddrs := [
    0x293d74, 0x2856d8, 0x2857b8, 0x2858e0, 0x285a0c, 0x285e40, 0x286290, 0x286340,
    0x286960, 0x2869dc, 0x287c34, 0x287ce8, 0x287d24, 0x287db8, 0x287e14, 0x287e34,
    0x287e9c, 0x287f14, 0x287f8c, 0x288004, 0x28807c, 0x28830c, 0x288474, 0x2884c8,
    0x288528, 0x2886e0, 0x28884c, 0x2889b4, 0x288af8, 0x288dd0, 0x288e4c, 0x288ee4,
    0x289150, 0x288c0c, 0x2891fc, 0x289260, 0x2893b4, 0x289414, 0x28948c, 0x2895e4,
    0x28968c, 0x289b38, 0x289b5c, 0x289d30, 0x28a020, 0x28a530, 0x28a570, 0x28a9cc,
    0x28b384, 0x28b69c, 0x28b7e4, 0x28bc4c, 0x28bc84, 0x28bd5c, 0x28bdfc, 0x28c200,
    0x28c4d4, 0x28c710, 0x28c824, 0x28cb9c, 0x28cce8, 0x28cee0, 0x28d4e0, 0x28e2cc,
    0x28e350, 0x28e42c, 0x28e99c, 0x28ea6c, 0x28eb70, 0x28ed44, 0x28f0f8, 0x28f1e4,
    0x28f57c, 0x28f620, 0x28f8a8, 0x28fab8, 0x28fbcc, 0x28fe24, 0x28fed8, 0x2901cc,
    0x29032c, 0x29043c, 0x290540, 0x2905c8, 0x290690, 0x29079c, 0x290888, 0x290c50,
    0x290cd8, 0x290d84, 0x290fa4, 0x290f48, 0x29115c, 0x291308, 0x291380, 0x291454,
    0x291504, 0x291578, 0x29168c, 0x291718, 0x2917a0, 0x2919f4, 0x291a74, 0x291d8c,
    0x291e50, 0x291edc, 0x29223c, 0x292278, 0x2922c8, 0x292340, 0x2924e0, 0x2927c0,
    0x292a0c, 0x292b8c, 0x292cd8, 0x292e20, 0x292eb8, 0x29308c, 0x2932f4, 0x293494,
    0x2935f4, 0x293988, 0x293b90, 0x293c00, 0x293d58, 0x293e2c, 0x293e78,
  ]
  rodataAddrs := [
    0x20ba48, 0x20ba60, 0x20ba78, 0x20c378, 0x20ca38, 0x20cab8, 0x20cb78, 0x20cb90,
    0x20cc10, 0x20cc78, 0x20d688, 0x20d748, 0x20ea68, 0x20ede8, 0x20f168, 0x20f478,
    0x20f540, 0x210080, 0x210260, 0x212fd0, 0x21b9b0, 0x21ba82,
  ]

/-- The recovered layout also passes the structural checks in the kernel. -/
public theorem lay_structuralOk : lay.structuralOk vmArmElfSpec = true := by decide +kernel

/-- The `LinkedElfVerifyConfined` host at the recovered layout. -/
public instance host : Host := mkArmHost vmArmElfSpec lay lay_structuralOk

public theorem allPlaced : AllPlaced :=
  (lay.structuralOk_layout vmArmElfSpec lay_structuralOk).1

public theorem tableAddress (i : Nat) (hi : i < NativeRustcVmArm.tableLabels.length) :
    (Kraken.label! NativeRustcVmArm.tableLabels[i]).toBitVec =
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
      Host.exe.sizeBefore Host.exe.program.length < 2 ^ 64 := by
    have h := flatSecsOk_noWrap (l.flatLayout spec) (.int64 0) (l.sortedSections spec) hne rfl hok.1.2
    dsimp only at h
    rw [← Sizes.toLayout_apply] at h
    exact h
  have hj := sizeBefore_le_total Host.exe j
  change Host.exe.startAddr.toBitVec.toNat ≤
    (Host.exe.startAddr + Int64.ofNat (Host.exe.sizeBefore j)).toBitVec.toNat
  rw [int64_add_ofNat_toNat_eq (by omega)]
  omega

/-- Every directive address in the flattened layout is at or above its first table. -/
public theorem addrLowerBound (j : Nat) : 0x20ba48 ≤ (Host.addrOf j).toBitVec.toNat := by
  have hstart : (lay.flatLayout vmArmElfSpec).start.toBitVec.toNat = 0x20ba48 := by
    decide +kernel
  have hne : lay.sortedSections vmArmElfSpec ≠ [] := by decide +kernel
  rw [← hstart]
  exact flatAddrLowerBound vmArmElfSpec lay lay_structuralOk hne j

end VmAsm.Witness.Arm
