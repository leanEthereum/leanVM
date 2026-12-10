module

public import XmssAsm.Statement.Arm
public import XmssAsm.Statement.BinaryArm
public import NativeRustcArm.Xmss
public import NativeRustcArm.Wrapper.Xmss.Proof
public import Elf.Arm.Frame

/-!
# Root theorem witness for the AArch64 leanXMSS verifier

Proves `XmssAsm.Statement.Arm.Theorems` (`XmssAsm.Arm.theorems_hold`) from
`NativeRustcArm.XmssVerifier.verify_correct` and `verify_confined` and, for the bindings wrappers,
from `NativeRustcArm.Wrapper.Xmss`, and pins its axiom footprint to
Lean's three standard axioms.
-/

public section

namespace XmssAsm.Arm

open XmssAsm.Statement XmssAsm.Statement.Arm XmssAsm.Statement.BinaryArm
open NativeRustcArm NativeRustcArm.BinaryBridge

/-- The table rustc's data holds at the framed context's label is the model's `FRAME`. -/
private theorem framedContextBytes_eq : framedContextBytes = NativeRustc.Xmss.frame :=
  tableAt_of_dataAt XmssVerifyProof.framedContext_data

private theorem frame_sameOutside {initDmem d₁' d₂ : Mem 64} {regs : List (BitVec 64 × Nat)} {P : BitVec 64 → Prop}
    (hframe : NativeRustc.MemFrame (NativeRustc.restrictMemory initDmem regs) initDmem d₁' d₂)
    (hsame : NativeRustcArm.SameOutside (NativeRustc.restrictMemory initDmem regs) d₁' P) :
    NativeRustcArm.SameOutside initDmem d₂ P := by
  intro p hp
  cases hd0 : (NativeRustc.restrictMemory initDmem regs).get? p with
  | none => exact hframe.out p hd0
  | some b =>
    have hsub := NativeRustc.restrictMemory_sub initDmem regs p b hd0
    have hs := hsame p hp
    rw [hd0] at hs
    rw [hframe.sub p b hs, hsub]

private theorem frame_memKept {initDmem d₁' d₂ : Mem 64} {regs : List (BitVec 64 × Nat)}
    (hframe : NativeRustc.MemFrame (NativeRustc.restrictMemory initDmem regs) initDmem d₁' d₂) :
    NativeRustcArm.Kept initDmem d₂ := by
  intro p hp
  cases hd0 : (NativeRustc.restrictMemory initDmem regs).get? p with
  | none =>
    rw [hframe.out p hd0]
    exact hp
  | some b =>
    cases hd1 : d₁'.get? p with
    | none =>
      have hnone := (hframe.dom p).mp hd1
      rw [hd0] at hnone
      cases hnone
    | some b' =>
      rw [hframe.sub p b' hd1]
      rfl

private theorem frame_dmemUnchanged {initDmem d₂ : Mem 64} {regs : List (BitVec 64 × Nat)}
    (hframe : NativeRustc.MemFrame (NativeRustc.restrictMemory initDmem regs) initDmem
      (NativeRustc.restrictMemory initDmem regs) d₂) :
    NativeRustcArm.SameOutside initDmem d₂ (fun _ => False) := by
  intro p _
  cases hd0 : (NativeRustc.restrictMemory initDmem regs).get? p with
  | none => exact hframe.out p hd0
  | some b =>
    rw [hframe.sub p b hd0, NativeRustc.restrictMemory_sub initDmem regs p b hd0]

/-- **The AArch64 leanXMSS machine-code end theorems hold.** -/
theorem theorems_hold : Theorems where
  verifyCorrect := by
    intro _ _ _ _ _ _ _ _ hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash pkBytes
      msgBytes sigBytes initState hRet hStackOk hRoundConsts hFramedContext hPkBuf hMsgBuf hSigBuf
    rw [framedContextBytes_eq] at hFramedContext
    exact XmssVerifier.verify_correct hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize
      hpHash pkBytes msgBytes sigBytes initState hRet hStackOk hRoundConsts hFramedContext hPkBuf
      hMsgBuf hSigBuf
  verifyConfined := by
    intro _ _ _ _ _ _ _ _ hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash pkBytes
      msgBytes sigBytes initState hRet hStackOk hRoundConsts hFramedContext hPkBuf hMsgBuf hSigBuf
    rw [framedContextBytes_eq] at hFramedContext
    exact XmssVerifier.verify_confined hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize
      hpHash pkBytes msgBytes sigBytes initState hRet hStackOk hRoundConsts hFramedContext hPkBuf
      hMsgBuf hSigBuf
  wrapperBoolConfined := by
    intro _ _ _ _ _ _ _ _ _ hpBool hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash pkBytes msgBytes sigBytes
      initState _ hStackOk hRoundConsts hFramedContext hPkBuf hMsgBuf hSigBuf
    rw [framedContextBytes_eq] at hFramedContext
    exact Wrapper.Xmss.verify_bool_confined hpBool hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash pkBytes msgBytes sigBytes
      initState hStackOk hRoundConsts hFramedContext hPkBuf hMsgBuf hSigBuf
  wrapperBoolCorrect := by
    intro _ _ _ _ _ _ _ _ _ hpBool hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash pkBytes msgBytes sigBytes
      initState _ hStackOk hRoundConsts hFramedContext hPkBuf hMsgBuf hSigBuf
    rw [framedContextBytes_eq] at hFramedContext
    have ⟨_, hev⟩ := Wrapper.Xmss.verify_bool_confined hpBool hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash pkBytes msgBytes sigBytes
      initState hStackOk hRoundConsts hFramedContext hPkBuf hMsgBuf hSigBuf
    refine Eventually.mono (Eventually.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hx0, hsame, ⟨hsavedRegs, hsp, _⟩⟩
    exact ⟨hpc, hx0, frame_sameOutside hframe hsame, ⟨hsavedRegs, hsp, frame_memKept hframe⟩⟩
  wrapperCheckedInvalid := by
    intro _ _ hpChk initState _ errCode hErr
    exact Wrapper.Xmss.verify_checked_invalid hpChk initState errCode hErr
  wrapperCheckedInvalidCorrect := by
    intro _ _ hpChk initState _ errCode hErr
    have ⟨_, hev⟩ := Wrapper.Xmss.verify_checked_invalid hpChk initState errCode hErr
    refine Eventually.mono (Eventually.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hx0, hdmem, ⟨hsavedRegs, hsp, _⟩⟩
    have hd1 : d₁' = NativeRustc.restrictMemory initState.dmem [] := hdmem
    subst hd1
    exact ⟨hpc, hx0, frame_dmemUnchanged hframe, ⟨hsavedRegs, hsp, frame_memKept hframe⟩⟩
  wrapperCheckedValidConfined := by
    intro _ _ _ _ _ _ _ _ _ hpChk hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash pkBytes msgBytes sigBytes
      initState _ hValid hStackOk hRoundConsts hFramedContext hPkBuf hMsgBuf hSigBuf
    rw [framedContextBytes_eq] at hFramedContext
    exact Wrapper.Xmss.verify_checked_valid_confined hpChk hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash pkBytes msgBytes sigBytes
      initState hValid hStackOk hRoundConsts hFramedContext hPkBuf hMsgBuf hSigBuf
  wrapperCheckedValidCorrect := by
    intro _ _ _ _ _ _ _ _ _ hpChk hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash pkBytes msgBytes sigBytes
      initState _ hValid hStackOk hRoundConsts hFramedContext hPkBuf hMsgBuf hSigBuf
    rw [framedContextBytes_eq] at hFramedContext
    have ⟨_, hev⟩ := Wrapper.Xmss.verify_checked_valid_confined hpChk hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash pkBytes msgBytes sigBytes
      initState hValid hStackOk hRoundConsts hFramedContext hPkBuf hMsgBuf hSigBuf
    refine Eventually.mono (Eventually.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hx0, hsame, ⟨hsavedRegs, hsp, _⟩⟩
    exact ⟨hpc, hx0, frame_sameOutside hframe hsame, ⟨hsavedRegs, hsp, frame_memKept hframe⟩⟩

/-- **Linked-ELF binary end theorem (AArch64)**: for every wrapper mode `mode`, any raw ELF64 byte
array that `verifyArmElf` accepts against `xmssArmElfSpecFor mode` satisfies, on `mkArmHost`, the
conclusions of `VerifyConfined` and of the confined theorems of the wrappers that `mode` includes. -/
theorem linkedElfVerifyConfined (mode : WrapperMode) : LinkedElfVerifyConfined mode := by
  intro elfBytes lay hok
  have ⟨hPlaced, hRodata⟩ := verifyArmElf_layout _ elfBytes lay hok
  let _ : NativeRustcArm.Host := mkArmHost _ lay (verifyArmElf_structuralOk hok)
  have hlen : 7 ≤ (xmssArmElfSpecFor mode).codeFns.length := by cases mode <;> decide
  obtain ⟨_, hVerify⟩   := hPlaced 0 (by omega)
  obtain ⟨_, hMemcpy⟩   := hPlaced 1 (by omega)
  obtain ⟨_, hMemset⟩   := hPlaced 2 (by omega)
  obtain ⟨_, hKeccakF⟩  := hPlaced 3 (by omega)
  obtain ⟨_, hUpdate⟩   := hPlaced 4 (by omega)
  obtain ⟨_, hFinalize⟩ := hPlaced 5 (by omega)
  obtain ⟨_, hHash⟩     := hPlaced 6 (by omega)
  have hRc := congrArg Int64.toBitVec (hRodata 0 (show 0 < 2 by decide))
  have hFc := congrArg Int64.toBitVec (hRodata 1 (show 1 < 2 by decide))
  refine ⟨hRc, hFc,
    theorems_hold.verifyConfined hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash, ?_⟩
  -- The wrappers follow the seven core functions in `codeFns`, in the order `bool`, `checked`.
  cases mode with
  | none => trivial
  | bool =>
    obtain ⟨_, hBool⟩ := hPlaced 7 (by decide)
    exact theorems_hold.wrapperBoolConfined hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash
  | checked =>
    obtain ⟨_, hChecked⟩ := hPlaced 7 (by decide)
    exact ⟨fun s e hr => theorems_hold.wrapperCheckedInvalid hChecked s hr e,
      theorems_hold.wrapperCheckedValidConfined hChecked hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash⟩
  | all =>
    obtain ⟨_, hBool⟩ := hPlaced 7 (by decide)
    obtain ⟨_, hChecked⟩ := hPlaced 8 (by decide)
    exact ⟨theorems_hold.wrapperBoolConfined hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash,
      fun s e hr => theorems_hold.wrapperCheckedInvalid hChecked s hr e,
      theorems_hold.wrapperCheckedValidConfined hChecked hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash⟩

end XmssAsm.Arm

/-- info: 'XmssAsm.Arm.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.Arm.theorems_hold

/-- info: 'XmssAsm.Arm.linkedElfVerifyConfined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.Arm.linkedElfVerifyConfined

end
