module

public import Bridge.VmAsm.Statement.BinaryArm
import all Bridge.Elf.Arm.BinaryBridge

/-! The layout recovered by `check-linked-elf-vm-arm --no-require-caller` from the linked AArch64 harness of `run/check.sh --arch arm`. -/

namespace VmAsm.Witness.Arm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustc.ElfWitness
open VmAsm.Statement.Arm VmAsm.Statement.BinaryArm

@[expose] public def lay : ArmElfLayout where
  codeAddrs := [
    0x293f94, 0x285a58, 0x285b38, 0x285c60, 0x285d8c, 0x2861c0, 0x286610, 0x2866c0,
    0x286ce0, 0x286d5c, 0x288130, 0x2881e4, 0x288220, 0x2882b4, 0x288310, 0x288330,
    0x288398, 0x288410, 0x288488, 0x288500, 0x288578, 0x2885f0, 0x28887c, 0x2889e4,
    0x288a38, 0x288a98, 0x288c50, 0x288dbc, 0x288f24, 0x289068, 0x289340, 0x2893bc,
    0x289454, 0x28968c, 0x28917c, 0x289724, 0x289788, 0x2898dc, 0x28993c, 0x2899b4,
    0x289b0c, 0x289bb4, 0x28a060, 0x28a078, 0x28a244, 0x28a534, 0x28aa44, 0x28aa84,
    0x28aee0, 0x28b898, 0x28bb8c, 0x28bcd4, 0x28c13c, 0x28c174, 0x28c26c, 0x28c30c,
    0x28c710, 0x28c9e4, 0x28cc20, 0x28cd34, 0x28d14c, 0x28d314, 0x28da04, 0x28e574,
    0x28e5f8, 0x28e6d4, 0x28ec44, 0x28ed14, 0x28ee18, 0x28efe8, 0x28f39c, 0x28f488,
    0x28f820, 0x28f8c4, 0x28fba4, 0x28fdb8, 0x28fecc, 0x290138, 0x2901ec, 0x2904e0,
    0x2906a8, 0x2907b8, 0x2908c4, 0x29094c, 0x290a14, 0x290b20, 0x290c0c, 0x290fd4,
    0x29105c, 0x291108, 0x291328, 0x2912cc, 0x2914e0, 0x29168c, 0x291704, 0x2917d8,
    0x291888, 0x2918fc, 0x291a10, 0x291a9c, 0x291b24, 0x291d78, 0x291df0, 0x292120,
    0x2921e4, 0x292270, 0x2925d0, 0x29260c, 0x29265c, 0x2926d4, 0x292874, 0x292b54,
    0x292da0, 0x292f20, 0x29306c, 0x2931b4, 0x29324c, 0x293420, 0x293688, 0x28d0c4,
    0x293828, 0x293bbc, 0x293db0, 0x293e20, 0x293f78, 0x29404c, 0x294098,
  ]
  rodataAddrs := [
    0x20ba28, 0x20ba40, 0x20ba58, 0x20c358, 0x20ca18, 0x20ca98, 0x20cb58, 0x20cb70,
    0x20cbf0, 0x20cc58, 0x20d668, 0x20d728, 0x20ea48, 0x20edc8, 0x20f148, 0x20f458,
    0x20f520, 0x210400, 0x210620, 0x213390, 0x21bd70, 0x21be42,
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
