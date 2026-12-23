module

public import Bridge.VmAsm.Statement.BinaryArm
import all Bridge.Elf.Arm.BinaryBridge
public meta import Bridge.VmAsm.Statement.BinaryArm

/-! The layout recovered by `check-linked-elf-vm-arm --no-require-caller` from the linked AArch64 harness of `run/check.sh --arch arm`. -/

namespace VmAsm.Witness.Arm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustc.ElfWitness
open VmAsm.Statement.Arm VmAsm.Statement.BinaryArm

@[expose] public def lay : ArmElfLayout where
  codeAddrs := [
    0x2937d0, 0x285688, 0x285768, 0x285890, 0x2859bc, 0x285df0, 0x286240, 0x2862f0,
    0x286910, 0x28698c, 0x287be4, 0x287c98, 0x287cd4, 0x287d68, 0x287dc4, 0x287de4,
    0x287e4c, 0x287ec4, 0x287f3c, 0x287fb4, 0x28802c, 0x2882bc, 0x288424, 0x288478,
    0x2884d8, 0x288690, 0x2887fc, 0x288964, 0x288aa8, 0x288d80, 0x288dfc, 0x288e94,
    0x289100, 0x288bbc, 0x2891ac, 0x289210, 0x289364, 0x2893c4, 0x28943c, 0x289594,
    0x28963c, 0x289ae8, 0x289b0c, 0x289ce0, 0x289fd0, 0x28a4e0, 0x28a520, 0x28a97c,
    0x28b334, 0x28b628, 0x28b770, 0x28bbd8, 0x28bc10, 0x28bce8, 0x28bd88, 0x28c18c,
    0x28c460, 0x28c69c, 0x28c7b0, 0x28cb28, 0x28cc74, 0x28d274, 0x28dd28, 0x28ddac,
    0x28de88, 0x28e3f8, 0x28e4c8, 0x28e5cc, 0x28e7a0, 0x28eb54, 0x28ec40, 0x28efd8,
    0x28f07c, 0x28f304, 0x28f514, 0x28f628, 0x28f880, 0x28f934, 0x28fc28, 0x28fd88,
    0x28fe98, 0x28ff9c, 0x290024, 0x2900ec, 0x2901f8, 0x2902e4, 0x2906ac, 0x290734,
    0x2907e0, 0x290a00, 0x2909a4, 0x290bb8, 0x290d64, 0x290ddc, 0x290eb0, 0x290f60,
    0x290fd4, 0x2910e8, 0x291174, 0x2911fc, 0x291450, 0x2914d0, 0x2917e8, 0x2918ac,
    0x291938, 0x291c98, 0x291cd4, 0x291d24, 0x291d9c, 0x291f3c, 0x29221c, 0x292468,
    0x2925e8, 0x292734, 0x29287c, 0x292914, 0x292ae8, 0x292d50, 0x292ef0, 0x293050,
    0x2933e4, 0x2935ec, 0x29365c, 0x2937b4, 0x293888, 0x2938d4,
  ]
  rodataAddrs := [
    0x20ba48, 0x20ba60, 0x20ba78, 0x20c378, 0x20ca38, 0x20cab8, 0x20cb78, 0x20cb90,
    0x20cc10, 0x20cc78, 0x20d688, 0x20d748, 0x20ea68, 0x20ede8, 0x20f168, 0x20f478,
    0x20f540, 0x210080, 0x210260, 0x212fd0, 0x21b9b0, 0x21ba82,
  ]

/-- The recovered layout also passes the structural checks in the kernel. -/
public theorem lay_structuralOk : lay.structuralOk vmArmElfSpec = true := by native_decide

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
public theorem addrLowerBound (j : Nat) : 0x20ba48 ≤ (Host.addrOf j).toBitVec.toNat := by
  have hstart : (lay.flatLayout vmArmElfSpec).start.toBitVec.toNat = 0x20ba48 := by
    native_decide
  have hne : lay.sortedSections vmArmElfSpec ≠ [] := by native_decide
  rw [← hstart]
  exact flatAddrLowerBound vmArmElfSpec lay lay_structuralOk hne j

end VmAsm.Witness.Arm
