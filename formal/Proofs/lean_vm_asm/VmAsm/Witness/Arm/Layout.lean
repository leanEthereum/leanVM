module

public import Bridge.VmAsm.Statement.BinaryArm
import all Bridge.Elf.Arm.BinaryBridge

/-! The layout recovered by `check-linked-elf-vm-arm --no-require-caller` from the linked AArch64 harness of `run/check.sh --arch arm`. -/

namespace VmAsm.Witness.Arm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustc.ElfWitness
open VmAsm.Statement.Arm VmAsm.Statement.BinaryArm

@[expose] public def lay : ArmElfLayout where
  codeAddrs := [
    0x293e10, 0x2855a8, 0x285688, 0x2857b0, 0x2858dc, 0x285d10, 0x286160, 0x286210,
    0x286830, 0x2868ac, 0x287b04, 0x287bb8, 0x287bf4, 0x287c88, 0x287ce4, 0x287d04,
    0x287d6c, 0x287de4, 0x287e5c, 0x287ed4, 0x287f4c, 0x2881dc, 0x288344, 0x288398,
    0x2883f8, 0x2885b0, 0x28871c, 0x288884, 0x2889c8, 0x288ca0, 0x288d1c, 0x288db4,
    0x289020, 0x288adc, 0x2890cc, 0x289130, 0x289284, 0x2892e4, 0x28935c, 0x2894b4,
    0x28955c, 0x289a08, 0x289a2c, 0x289c00, 0x289ef0, 0x28a400, 0x28a440, 0x28a89c,
    0x28b254, 0x28b56c, 0x28b6b4, 0x28bb1c, 0x28bb54, 0x28bc2c, 0x28bccc, 0x28c0d0,
    0x28c3a4, 0x28c5e0, 0x28c6f4, 0x28ca64, 0x28cbb0, 0x28cda8, 0x28d3ac, 0x28e198,
    0x28e21c, 0x28e2f8, 0x28e868, 0x28e938, 0x28ea3c, 0x28ec10, 0x28efc4, 0x28f0b0,
    0x28f448, 0x28f4ec, 0x28f774, 0x28f984, 0x28fa98, 0x28fcf0, 0x28fda4, 0x290098,
    0x2901f8, 0x290308, 0x29040c, 0x290494, 0x29055c, 0x290668, 0x290754, 0x290b1c,
    0x290bb8, 0x290c64, 0x290e84, 0x290e28, 0x29103c, 0x2911e8, 0x291260, 0x291334,
    0x2913e4, 0x291458, 0x29156c, 0x2915f8, 0x291680, 0x2918d4, 0x291954, 0x291c6c,
    0x291d30, 0x291dbc, 0x29211c, 0x292158, 0x2921a8, 0x292220, 0x2923c0, 0x2926a0,
    0x2927a4, 0x2929f0, 0x292b70, 0x292cbc, 0x292e04, 0x292ea4, 0x293120, 0x293388,
    0x293530, 0x293690, 0x293a24, 0x293c2c, 0x293c9c, 0x293df4, 0x293ec8, 0x293f14,
  ]
  rodataAddrs := [
    0x20ba38, 0x20ba50, 0x20ba68, 0x20c368, 0x20ca28, 0x20caa8, 0x20cb68, 0x20cb80,
    0x20cc00, 0x20cc68, 0x20d658, 0x20d748, 0x20ea68, 0x20edd8, 0x20f148, 0x20f458,
    0x20f520, 0x210060, 0x210240, 0x212f50, 0x21b830, 0x21b902,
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
public theorem addrLowerBound (j : Nat) : 0x20ba38 ≤ (Host.addrOf j).toBitVec.toNat := by
  have hstart : (lay.flatLayout vmArmElfSpec).start.toBitVec.toNat = 0x20ba38 := by
    decide +kernel
  have hne : lay.sortedSections vmArmElfSpec ≠ [] := by decide +kernel
  rw [← hstart]
  exact flatAddrLowerBound vmArmElfSpec lay lay_structuralOk hne j

end VmAsm.Witness.Arm
