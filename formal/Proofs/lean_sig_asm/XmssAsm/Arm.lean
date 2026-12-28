module

public import Bridge.XmssAsm.Statement.Arm
public import Bridge.XmssAsm.Statement.BinaryArm
public import NativeRustcArm.Xmss
public import NativeRustcArm.Wrapper.Xmss.Proof
public import Elf.Arm.Frame
public import Elf.Arm.Returns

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

/-- The first 16 bytes of the table rustc's data holds at the framed context's label are those of
the model's `FRAME`. -/
private theorem framedContextBytes_eq : framedContextBytes = NativeRustc.Xmss.frame.take 16 :=
  congrArg (·.take 16) (tableAt_of_dataAt XmssVerifyProof.framedContext_data)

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

/-- `xmss_verify` returns: `XmssVerifier.verify_correct` at the host confined to `verifyCodes`. -/
private theorem verify_correct : VerifyCorrect := by
  intro _ _ _ _ _ _ _ _ hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash pkBytes
    msgBytes sigBytes initState hRet hStackOk hRoundConsts hFramedContext hPkBuf hMsgBuf hSigBuf
  rw [framedContextBytes_eq] at hFramedContext
  have h := @XmssVerifier.verify_correct (Host.confineTo verifyCodes) _ _ _ _ _ _ _
    (hpVerify.confineTo (by mem_codes))
    (hpMemcpy.confineTo (by mem_codes))
    (hpMemset.confineTo (by mem_codes))
    (hpKeccakF.confineTo (by mem_codes))
    (hpUpdate.confineTo (by mem_codes))
    (hpFinalize.confineTo (by mem_codes))
    (hpHash.confineTo (by mem_codes))
    pkBytes msgBytes sigBytes initState hStackOk
    (by rw [Host.labels_confineTo]; exact hRoundConsts)
    (by rw [Host.labels_confineTo]; exact hFramedContext) hPkBuf hMsgBuf hSigBuf
  rw [Host.labels_confineTo] at h
  exact RunsUntilExit.of_confine h fun _ hst => hst.1 ▸ hRet

/-- `XmssVerifier.verify_confined` at the host confined to `verifyCodes`. -/
private theorem verify_confined : VerifyConfined := by
  intro _ _ _ _ _ _ _ _ hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash pkBytes
    msgBytes sigBytes initState hRet hStackOk hRoundConsts hFramedContext hPkBuf hMsgBuf hSigBuf
  rw [framedContextBytes_eq] at hFramedContext
  have h := @XmssVerifier.verify_confined (Host.confineTo verifyCodes) _ _ _ _ _ _ _
    (hpVerify.confineTo (by mem_codes))
    (hpMemcpy.confineTo (by mem_codes))
    (hpMemset.confineTo (by mem_codes))
    (hpKeccakF.confineTo (by mem_codes))
    (hpUpdate.confineTo (by mem_codes))
    (hpFinalize.confineTo (by mem_codes))
    (hpHash.confineTo (by mem_codes))
    pkBytes msgBytes sigBytes initState hStackOk
    (by rw [Host.labels_confineTo]; exact hRoundConsts)
    (by rw [Host.labels_confineTo]; exact hFramedContext) hPkBuf hMsgBuf hSigBuf
  rw [Host.labels_confineTo] at h
  exact ⟨h.1, RunsUntilExit.of_confine h.2 fun _ hst => hst.1 ▸ hRet⟩

/-- `Wrapper.Xmss.verify_bool_confined` at the host confined to the wrapper and `verifyCodes`. -/
private theorem bool_confined : WrapperBoolConfined := by
  intro _ _ _ _ _ _ _ _ _ hpBool hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash pkBytes msgBytes sigBytes
    initState hRet hStackOk hRoundConsts hFramedContext hPkBuf hMsgBuf hSigBuf
  rw [framedContextBytes_eq] at hFramedContext
  have h := @Wrapper.Xmss.verify_bool_confined (Host.confineTo (Wrapper.XmssBool.code :: verifyCodes))
    _ _ _ _ _ _ _ _
    (hpBool.confineTo (by mem_codes))
    (hpVerify.confineTo (by mem_codes))
    (hpMemcpy.confineTo (by mem_codes))
    (hpMemset.confineTo (by mem_codes))
    (hpKeccakF.confineTo (by mem_codes))
    (hpUpdate.confineTo (by mem_codes))
    (hpFinalize.confineTo (by mem_codes))
    (hpHash.confineTo (by mem_codes))
    pkBytes msgBytes sigBytes initState hStackOk
    (by rw [Host.labels_confineTo]; exact hRoundConsts)
    (by rw [Host.labels_confineTo]; exact hFramedContext) hPkBuf hMsgBuf hSigBuf
  rw [Host.labels_confineTo] at h
  exact ⟨h.1, RunsUntilExit.of_confine h.2 fun _ hst => hst.1 ▸ hRet⟩

/-- `Wrapper.Xmss.verify_checked_invalid` at the host confined to the wrapper. -/
private theorem checked_invalid : WrapperCheckedInvalid := by
  intro _ _ hpChk initState hRet errCode hErr
  have h := @Wrapper.Xmss.verify_checked_invalid (Host.confineTo [Wrapper.XmssChecked.code]) _
    (hpChk.confineTo (by mem_codes)) initState errCode hErr
  rw [Host.labels_confineTo] at h
  exact ⟨h.1, RunsUntilExit.of_confine h.2 fun _ hst => hst.1 ▸ hRet⟩

/-- `Wrapper.Xmss.verify_checked_valid_confined` at the host confined to the wrapper and
`verifyCodes`. -/
private theorem checked_valid_confined : WrapperCheckedValidConfined := by
  intro _ _ _ _ _ _ _ _ _ hpChk hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash pkBytes msgBytes sigBytes
    initState hRet hValid hStackOk hRoundConsts hFramedContext hPkBuf hMsgBuf hSigBuf
  rw [framedContextBytes_eq] at hFramedContext
  have h := @Wrapper.Xmss.verify_checked_valid_confined
    (Host.confineTo (Wrapper.XmssChecked.code :: verifyCodes)) _ _ _ _ _ _ _ _
    (hpChk.confineTo (by mem_codes))
    (hpVerify.confineTo (by mem_codes))
    (hpMemcpy.confineTo (by mem_codes))
    (hpMemset.confineTo (by mem_codes))
    (hpKeccakF.confineTo (by mem_codes))
    (hpUpdate.confineTo (by mem_codes))
    (hpFinalize.confineTo (by mem_codes))
    (hpHash.confineTo (by mem_codes))
    pkBytes msgBytes sigBytes initState hValid hStackOk
    (by rw [Host.labels_confineTo]; exact hRoundConsts)
    (by rw [Host.labels_confineTo]; exact hFramedContext) hPkBuf hMsgBuf hSigBuf
  rw [Host.labels_confineTo] at h
  exact ⟨h.1, RunsUntilExit.of_confine h.2 fun _ hst => hst.1 ▸ hRet⟩

/-- **The AArch64 leanXMSS machine-code end theorems hold.** Each proof is the one of the function
at the host confined to the functions the call runs, where a run cannot leave them before the
return address (`RunsUntilExit.of_confine`). -/
theorem theorems_hold : Theorems where
  verifyCorrect := verify_correct
  verifyConfined := verify_confined
  wrapperBoolConfined := bool_confined
  wrapperBoolCorrect := by
    intro _ _ _ _ _ _ _ _ _ hpBool hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash pkBytes msgBytes sigBytes
      initState hRet hStackOk hRoundConsts hFramedContext hPkBuf hMsgBuf hSigBuf
    have ⟨_, hev⟩ := bool_confined hpBool hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash pkBytes msgBytes sigBytes
      initState hRet hStackOk hRoundConsts hFramedContext hPkBuf hMsgBuf hSigBuf
    refine RunsUntilExit.mono (RunsUntilExit.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hx0, hsame, ⟨hsavedRegs, hsp, _⟩⟩
    exact ⟨hpc, hx0, frame_sameOutside hframe hsame, ⟨hsavedRegs, hsp, frame_memKept hframe⟩⟩
  wrapperCheckedInvalid := checked_invalid
  wrapperCheckedInvalidCorrect := by
    intro _ _ hpChk initState hRet errCode hErr
    have ⟨_, hev⟩ := checked_invalid hpChk initState hRet errCode hErr
    refine RunsUntilExit.mono (RunsUntilExit.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hx0, hdmem, ⟨hsavedRegs, hsp, _⟩⟩
    have hd1 : d₁' = NativeRustc.restrictMemory initState.dmem [] := hdmem
    subst hd1
    exact ⟨hpc, hx0, frame_dmemUnchanged hframe, ⟨hsavedRegs, hsp, frame_memKept hframe⟩⟩
  wrapperCheckedValidConfined := checked_valid_confined
  wrapperCheckedValidCorrect := by
    intro _ _ _ _ _ _ _ _ _ hpChk hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash pkBytes msgBytes sigBytes
      initState hRet hValid hStackOk hRoundConsts hFramedContext hPkBuf hMsgBuf hSigBuf
    have ⟨_, hev⟩ := checked_valid_confined hpChk hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash pkBytes msgBytes sigBytes
      initState hRet hValid hStackOk hRoundConsts hFramedContext hPkBuf hMsgBuf hSigBuf
    refine RunsUntilExit.mono (RunsUntilExit.frame_restrict hev) ?_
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

variable [NativeRustcArm.Host] in
/-- The address after the program's last directive is outside the placed code of every function
that ends in an instruction: a return address there is outside them. -/
theorem retOutside_of_end {m : MachineData} {Fs : List (List Directive)}
    (hm : retOf m = NativeRustcArm.Host.addrOf NativeRustcArm.Host.prog.length)
    (hFs : ∀ F ∈ Fs, ∃ i, F.getLast? = some (.instr i)) : ¬ Inside Fs (retOf m) := by
  refine not_inside_iff.mpr ?_
  intro F hF k ⟨⟨t, ht⟩, _⟩ j hj heq
  obtain ⟨i, hi⟩ := hFs F hF
  rw [hm] at heq
  -- Equal addresses are equal offsets, and the last instruction of `F` has a positive size.
  have hsz := NativeRustcArm.Host.sizeBefore_eq_of_addrOf_eq heq
  have hlen : k + F.length ≤ NativeRustcArm.Host.prog.length := by
    have := congrArg List.length ht
    simp only [List.length_drop, List.length_append] at this
    omega
  have hlast : NativeRustcArm.Host.prog[k + (F.length - 1)]? = some (.instr i) := by
    have h : (NativeRustcArm.Host.prog.drop k)[F.length - 1]? = some (.instr i) := by
      rw [← ht, List.getElem?_append_left (by omega), ← List.getLast?_eq_getElem?]
      exact hi
    simpa [List.getElem?_drop] using h
  have hc := NativeRustcArm.Host.exe_getElem? (k + (F.length - 1))
  rw [hlast] at hc
  have hs := Kraken.Executable.sizeBefore_succ (e := NativeRustcArm.Host.exe) hc
  have hpos : 0 < NativeRustcArm.Host.layout.size (.instr i) (k + (F.length - 1)) :=
    NativeRustcArm.Host.layout.instrSize_pos _
  have h1 := Kraken.Executable.sizeBefore_mono NativeRustcArm.Host.exe
    (show k + j ≤ k + (F.length - 1) by omega)
  have h2 := Kraken.Executable.sizeBefore_mono NativeRustcArm.Host.exe
    (show k + (F.length - 1) + 1 ≤ NativeRustcArm.Host.prog.length by omega)
  dsimp only at hs
  omega

variable [NativeRustcArm.Host] in
/-- **The premise on the return address is needed.** With the return address at a directive of
`xmss_verify_checked`, such as its second instruction, which a run from the entry reaches after one
step, the premise of `WrapperCheckedInvalidCorrect` fails, and no run from any state stays in the
wrapper until it leaves it at that address, whatever else the conclusion asks. -/
theorem checked_ret_inside {kChk : Nat} (hp : Placed Wrapper.XmssChecked.code kChk) {m : MachineData}
    {j : Nat} (hj : j < Wrapper.XmssChecked.code.length) (hret : retOf m = Host.addrOf (kChk + j)) :
    Inside [Wrapper.XmssChecked.code] (retOf m) ∧
      ∀ (post : MachineState → Prop) (s : MachineState),
        ¬ RunsUntilExit [Wrapper.XmssChecked.code] (fun st ↦ st.pc = retOf m ∧ post st) s :=
  have h : Inside [Wrapper.XmssChecked.code] (retOf m) :=
    ⟨_, List.mem_singleton_self _, kChk, hp, j, hj, hret⟩
  ⟨h, fun _ _ => not_runsUntilExit_of_inside h⟩

end XmssAsm.Arm

/-- info: 'XmssAsm.Arm.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.Arm.theorems_hold

/-- info: 'XmssAsm.Arm.linkedElfVerifyConfined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.Arm.linkedElfVerifyConfined

end

/-- info: 'XmssAsm.Arm.checked_ret_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.Arm.checked_ret_inside
