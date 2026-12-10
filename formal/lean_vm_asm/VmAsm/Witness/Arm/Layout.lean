module

public import VmAsm.Statement.BinaryArm
import all Elf.Arm.BinaryBridge

/-! The layout recovered by `check-linked-elf-vm-arm` from the linked AArch64 harness. -/

namespace VmAsm.Witness.Arm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustc.ElfWitness
open VmAsm.Statement.Arm VmAsm.Statement.BinaryArm

@[expose] public def lay : ArmElfLayout where
  codeAddrs := [
    0x22d3c4, 0x21e5c0, 0x21e680, 0x21e764, 0x21e858, 0x21ec60, 0x21eff0, 0x21f06c,
    0x21f340, 0x21f3bc, 0x220614, 0x2206c8, 0x220718, 0x22074c, 0x2207e0, 0x220844,
    0x220864, 0x220894, 0x2208fc, 0x220964, 0x2209cc, 0x220a34, 0x220a9c, 0x220af0,
    0x220d00, 0x221368, 0x2213a0, 0x2213d0, 0x221554, 0x2216a0, 0x22180c, 0x221950,
    0x221a18, 0x221a90, 0x221b00, 0x221d6c, 0x221e28, 0x221e60, 0x221fa4, 0x222018,
    0x222094, 0x222160, 0x222368, 0x222934, 0x222958, 0x222b2c, 0x222ee4, 0x2237b0,
    0x2238f8, 0x223bf0, 0x2246b4, 0x224df0, 0x225324, 0x2256c4, 0x2256fc, 0x2257e4,
    0x2258e0, 0x225cbc, 0x225eb0, 0x22603c, 0x22610c, 0x22645c, 0x226598, 0x22678c,
    0x226cdc, 0x227784, 0x227840, 0x2278e4, 0x227da4, 0x227f64, 0x2280b0, 0x22813c,
    0x2284c4, 0x2285f8, 0x22866c, 0x228de4, 0x229004, 0x229294, 0x229424, 0x229568,
    0x2297e8, 0x22989c, 0x229b18, 0x229c78, 0x229fc0, 0x22a0f8, 0x22a180, 0x22a21c,
    0x22a2f4, 0x22a3bc, 0x22a6f8, 0x22a77c, 0x22a828, 0x22a9ec, 0x22aa48, 0x22ab84,
    0x22abd4, 0x22ac30, 0x22ac9c, 0x22ad10, 0x22ae24, 0x22ae90, 0x22af1c, 0x22b1e4,
    0x22b264, 0x22b470, 0x22b534, 0x22b5b8, 0x22b918, 0x22b954, 0x22b9a8, 0x22ba68,
    0x22bc08, 0x22be18, 0x22becc, 0x22c124, 0x22c2a8, 0x22c3d0, 0x22c4c0, 0x22c580,
    0x22c79c, 0x22c9bc, 0x22cba8, 0x22cd48, 0x22d020, 0x22d20c, 0x22d27c, 0x22d3a8,
    0x22d47c, 0x22d4c8]
  rodataAddrs := [0x200120, 0x2001a0, 0x200260, 0x2002c8, 0x200bf8, 0x200ce8, 0x201678,
    0x2019a8, 0x201cd8, 0x201fa8, 0x201fb8, 0x202040, 0x202b80, 0x202d60, 0x205270,
    0x20ca98, 0x20cb36]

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
public theorem addrLowerBound (j : Nat) : 0x200120 ≤ (Host.addrOf j).toBitVec.toNat := by
  have hstart : (lay.flatLayout vmArmElfSpec).start.toBitVec.toNat = 0x200120 := by
    decide +kernel
  have hne : lay.sortedSections vmArmElfSpec ≠ [] := by decide +kernel
  rw [← hstart]
  exact flatAddrLowerBound vmArmElfSpec lay lay_structuralOk hne j

end VmAsm.Witness.Arm
