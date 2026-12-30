module

public import Bridge.VmAsm.Statement.BinaryArm
import all Bridge.Elf.Arm.BinaryBridge

/-! The layout recovered by `check-linked-elf-vm-arm --no-require-caller` from the linked AArch64 harness of `run/check.sh --arch arm`. -/

namespace VmAsm.Witness.Arm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustc.ElfWitness
open VmAsm.Statement.Arm VmAsm.Statement.BinaryArm

@[expose] public def lay : ArmElfLayout where
  codeAddrs := [
    0x293e20, 0x285a28, 0x285b08, 0x285c30, 0x285d5c, 0x286190, 0x2865e0, 0x286690,
    0x286cb0, 0x286d2c, 0x288100, 0x2881b4, 0x2881f0, 0x288284, 0x2882e0, 0x288300,
    0x288368, 0x2883e0, 0x288458, 0x2884d0, 0x288548, 0x2885c0, 0x288850, 0x2889b8,
    0x288a0c, 0x288a6c, 0x288c24, 0x288d90, 0x288ef8, 0x28903c, 0x289314, 0x289390,
    0x289428, 0x289660, 0x289150, 0x2896f8, 0x28975c, 0x2898b0, 0x289910, 0x289988,
    0x289ae0, 0x289b88, 0x28a034, 0x28a058, 0x28a224, 0x28a514, 0x28aa24, 0x28aa64,
    0x28aec0, 0x28b878, 0x28bb6c, 0x28bcb4, 0x28c11c, 0x28c154, 0x28c24c, 0x28c2ec,
    0x28c6f0, 0x28c9c4, 0x28cc00, 0x28cd14, 0x28d08c, 0x28d1d8, 0x28d7d8, 0x28e28c,
    0x28e310, 0x28e3ec, 0x28e95c, 0x28ea2c, 0x28eb30, 0x28ed00, 0x28f0b4, 0x28f1a0,
    0x28f538, 0x28f5dc, 0x28f8bc, 0x28fad0, 0x28fbe4, 0x28fe50, 0x28ff04, 0x2901f8,
    0x2903c0, 0x2904d0, 0x2905dc, 0x290664, 0x29072c, 0x290838, 0x290924, 0x290cec,
    0x290d74, 0x290e20, 0x291040, 0x290fe4, 0x2911f8, 0x2913a4, 0x29141c, 0x2914f0,
    0x2915a0, 0x291614, 0x291728, 0x2917b4, 0x29183c, 0x291a90, 0x291b08, 0x291e38,
    0x291efc, 0x291f88, 0x2922e8, 0x292324, 0x292374, 0x2923ec, 0x29258c, 0x29286c,
    0x292ab8, 0x292c38, 0x292d84, 0x292ecc, 0x292f64, 0x293138, 0x2933a0, 0x293540,
    0x2936a0, 0x293a34, 0x293c3c, 0x293cac, 0x293e04, 0x293ed8, 0x293f24,
  ]
  rodataAddrs := [
    0x20b9f8, 0x20ba10, 0x20ba28, 0x20c328, 0x20c9e8, 0x20ca68, 0x20cb28, 0x20cb40,
    0x20cbc0, 0x20cc28, 0x20d638, 0x20d6f8, 0x20ea18, 0x20ed98, 0x20f118, 0x20f428,
    0x20f4f0, 0x2103d0, 0x2105f0, 0x213360, 0x21bd40, 0x21be12,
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
public theorem addrLowerBound (j : Nat) : 0x20b9f8 ≤ (Host.addrOf j).toBitVec.toNat := by
  have hstart : (lay.flatLayout vmArmElfSpec).start.toBitVec.toNat = 0x20b9f8 := by
    decide +kernel
  have hne : lay.sortedSections vmArmElfSpec ≠ [] := by decide +kernel
  rw [← hstart]
  exact flatAddrLowerBound vmArmElfSpec lay lay_structuralOk hne j

end VmAsm.Witness.Arm
