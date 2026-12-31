module

public import Bridge.VmAsm.Statement.BinaryArm
import all Bridge.Elf.Arm.BinaryBridge

/-! The layout recovered by `check-linked-elf-vm-arm --no-require-caller` from the linked AArch64 harness of `run/check.sh --arch arm`. -/

namespace VmAsm.Witness.Arm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustc.ElfWitness
open VmAsm.Statement.Arm VmAsm.Statement.BinaryArm

@[expose] public def lay : ArmElfLayout where
  codeAddrs := [
    0x2944a8, 0x286118, 0x2861f8, 0x286320, 0x28644c, 0x286880, 0x286cd0, 0x286d80,
    0x2873a0, 0x28741c, 0x2887f0, 0x2888a4, 0x2888e0, 0x288974, 0x2889d0, 0x2889f0,
    0x288a58, 0x288ad0, 0x288b48, 0x288bc0, 0x288c38, 0x288cb0, 0x288f40, 0x2890a8,
    0x2890fc, 0x28915c, 0x289314, 0x289480, 0x2895e8, 0x28972c, 0x289a04, 0x289a80,
    0x289b18, 0x289d50, 0x289840, 0x289de8, 0x289e4c, 0x289fa0, 0x28a000, 0x28a078,
    0x28a1d0, 0x28a278, 0x28a724, 0x28a748, 0x28a914, 0x28ac04, 0x28b110, 0x28b150,
    0x28b5ac, 0x28bf64, 0x28c258, 0x28c3a0, 0x28c808, 0x28c840, 0x28c938, 0x28c9d8,
    0x28cddc, 0x28d0b0, 0x28d2ec, 0x28d400, 0x28d778, 0x28d8c4, 0x28dec4, 0x28e978,
    0x28e9fc, 0x28ead8, 0x28f048, 0x28f118, 0x28f21c, 0x28f3ec, 0x28f7a0, 0x28f88c,
    0x28fc24, 0x28fcc8, 0x28ffa8, 0x2901bc, 0x2902d0, 0x29053c, 0x2905f0, 0x2908e4,
    0x290aac, 0x290bbc, 0x290cc8, 0x290d50, 0x290e18, 0x290f24, 0x291010, 0x2913d8,
    0x291460, 0x29150c, 0x29172c, 0x2916d0, 0x2918e4, 0x291a90, 0x291b08, 0x291bdc,
    0x291c8c, 0x291d00, 0x291e14, 0x291ea0, 0x291f28, 0x29217c, 0x2921f4, 0x292524,
    0x2925e8, 0x292674, 0x2929d4, 0x292a10, 0x292a60, 0x292ad8, 0x292c78, 0x292f50,
    0x293140, 0x2932c0, 0x29340c, 0x293554, 0x2935ec, 0x2937c0, 0x293a28, 0x293bc8,
    0x293d28, 0x2940bc, 0x2942c4, 0x294334, 0x29448c, 0x294560, 0x2945ac,
  ]
  rodataAddrs := [
    0x20ba28, 0x20ba40, 0x20ba58, 0x20c358, 0x20d3d8, 0x20d458, 0x20d518, 0x20d530,
    0x20d5b0, 0x20d618, 0x20e028, 0x20e0e8, 0x20f3d8, 0x20f758, 0x20fad8, 0x20fde8,
    0x20feb0, 0x210d90, 0x210fb0, 0x213d20, 0x21c500,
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
