module

public import SphincsAsm.Statement.Arm
public import SphincsAsm.Statement.BinaryArm
public import NativeRustcArm
public import NativeRustcArm.Wrapper.Proof
public import Native.Sphincs.Fields
public import Elf.Arm.Frame

/-!
# Root theorem witness for AArch64 `lean_sig_asm`

Proves `SphincsAsm.Statement.Arm.Theorems` (`SphincsAsm.Arm.theorems_hold`) and pins its
axiom footprint to Lean's three standard axioms.
-/

public section

namespace SphincsAsm.Arm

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

/-- **The end theorems of the AArch64 leanSPHINCS machine-code verifier hold.** -/
theorem theorems_hold :
    SphincsAsm.Statement.Arm.Theorems where
  verifyCorrect := fun {_ _ _ _ _ _ _ _ _ _} hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash hpWots hpTree
      pkBytes msgBytes sigBytes initState _ hStackOk
      hRoundConsts hOneByte hFrame hPkBuf hMsgBuf hSigBuf => by
    rw [Native.SphincsVerifier.verifyWithKeccak_mk pkBytes msgBytes sigBytes]
    exact NativeRustcArm.SphincsVerifier.verify_correct hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash hpWots hpTree
      pkBytes msgBytes sigBytes initState hStackOk
      hRoundConsts hOneByte hFrame hPkBuf hMsgBuf hSigBuf
  verifyConfined := fun {_ _ _ _ _ _ _ _ _ _} hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash hpWots hpTree
      pkBytes msgBytes sigBytes initState _ hStackOk
      hRoundConsts hOneByte hFrame hPkBuf hMsgBuf hSigBuf => by
    rw [Native.SphincsVerifier.verifyWithKeccak_mk pkBytes msgBytes sigBytes]
    exact NativeRustcArm.SphincsVerifier.verify_confined hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash hpWots hpTree
      pkBytes msgBytes sigBytes initState hStackOk
      hRoundConsts hOneByte hFrame hPkBuf hMsgBuf hSigBuf
  wrapperBoolConfined := fun {_ _ _ _ _ _ _ _ _ _ _} hpBool hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash hpWots hpTree
      pkBytes msgBytes sigBytes initState _ hStackOk
      hRoundConsts hOneByte hFrame hPkBuf hMsgBuf hSigBuf => by
    rw [Native.SphincsVerifier.verifyWithKeccak_mk pkBytes msgBytes sigBytes]
    exact NativeRustcArm.Wrapper.verify_bool_confined hpBool hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash hpWots hpTree
      pkBytes msgBytes sigBytes initState hStackOk
      hRoundConsts hOneByte hFrame hPkBuf hMsgBuf hSigBuf
  wrapperBoolCorrect := fun {_ _ _ _ _ _ _ _ _ _ _} hpBool hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash hpWots hpTree
      pkBytes msgBytes sigBytes initState _ hStackOk
      hRoundConsts hOneByte hFrame hPkBuf hMsgBuf hSigBuf => by
    rw [Native.SphincsVerifier.verifyWithKeccak_mk pkBytes msgBytes sigBytes]
    have ⟨_, hev⟩ := NativeRustcArm.Wrapper.verify_bool_confined hpBool hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash hpWots hpTree
      pkBytes msgBytes sigBytes initState hStackOk
      hRoundConsts hOneByte hFrame hPkBuf hMsgBuf hSigBuf
    refine NativeRustcArm.Eventually.mono (NativeRustcArm.Eventually.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hx0, hsame, ⟨hsavedRegs, hsp, _⟩⟩
    exact ⟨hpc, hx0, frame_sameOutside hframe hsame, ⟨hsavedRegs, hsp, frame_memKept hframe⟩⟩
  wrapperCheckedInvalid := fun {_ _} hpChk initState _ errCode hErr =>
    NativeRustcArm.Wrapper.verify_checked_invalid hpChk initState errCode hErr
  wrapperCheckedInvalidCorrect := fun {_ _} hpChk initState _ errCode hErr => by
    have ⟨_, hev⟩ := NativeRustcArm.Wrapper.verify_checked_invalid hpChk initState errCode hErr
    refine NativeRustcArm.Eventually.mono (NativeRustcArm.Eventually.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hx0, hdmem, ⟨hsavedRegs, hsp, _⟩⟩
    have hd1 : d₁' = NativeRustc.restrictMemory initState.dmem [] := hdmem
    subst hd1
    exact ⟨hpc, hx0, frame_dmemUnchanged hframe, ⟨hsavedRegs, hsp, frame_memKept hframe⟩⟩
  wrapperCheckedValidConfined := fun {_ _ _ _ _ _ _ _ _ _ _} hpChk hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash hpWots hpTree
      pkBytes msgBytes sigBytes initState _ hValid hStackOk
      hRoundConsts hOneByte hFrame hPkBuf hMsgBuf hSigBuf => by
    rw [Native.SphincsVerifier.verifyWithKeccak_mk pkBytes msgBytes sigBytes]
    exact NativeRustcArm.Wrapper.verify_checked_valid_confined hpChk hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash hpWots hpTree
      pkBytes msgBytes sigBytes initState hValid hStackOk
      hRoundConsts hOneByte hFrame hPkBuf hMsgBuf hSigBuf
  wrapperCheckedValidCorrect := fun {_ _ _ _ _ _ _ _ _ _ _} hpChk hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash hpWots hpTree
      pkBytes msgBytes sigBytes initState _ hValid hStackOk
      hRoundConsts hOneByte hFrame hPkBuf hMsgBuf hSigBuf => by
    rw [Native.SphincsVerifier.verifyWithKeccak_mk pkBytes msgBytes sigBytes]
    have ⟨_, hev⟩ := NativeRustcArm.Wrapper.verify_checked_valid_confined hpChk hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash hpWots hpTree
      pkBytes msgBytes sigBytes initState hValid hStackOk
      hRoundConsts hOneByte hFrame hPkBuf hMsgBuf hSigBuf
    refine NativeRustcArm.Eventually.mono (NativeRustcArm.Eventually.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hx0, hsame, ⟨hsavedRegs, hsp, _⟩⟩
    exact ⟨hpc, hx0, frame_sameOutside hframe hsame, ⟨hsavedRegs, hsp, frame_memKept hframe⟩⟩

/-- Memory-framing corollary: `VerifyConfined` implies `VerifyCorrect` directly via
`Eventually.frame_restrict`, without re-running the symbolic proof. -/
theorem verify_confined_implies_correct (hConf : SphincsAsm.Statement.Arm.VerifyConfined) :
    SphincsAsm.Statement.Arm.VerifyCorrect := by
  intro host kVerify kMemcpy kMemset kKeccakF kUpdate kFinalize kHash kWots kTree
    hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash hpWots hpTree
    pkBytes msgBytes sigBytes initState hRet hStackOk
    hRoundConsts hOneByte hFrame hPkBuf hMsgBuf hSigBuf
  have ⟨_, hev⟩ := hConf hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash hpWots hpTree
    pkBytes msgBytes sigBytes initState hRet hStackOk
    hRoundConsts hOneByte hFrame hPkBuf hMsgBuf hSigBuf
  refine NativeRustcArm.Eventually.mono (NativeRustcArm.Eventually.frame_restrict hev) ?_
  intro st₂ ⟨d₁', hframe, hpc, hx0, hsame, ⟨hsavedRegs, hsp, hkept⟩⟩
  refine ⟨hpc, hx0, ?_, ⟨hsavedRegs, hsp, ?_⟩⟩
  · intro p hp
    cases hd0 : (NativeRustc.restrictMemory initState.dmem _).get? p with
    | none => exact hframe.out p hd0
    | some b =>
      have hsub := NativeRustc.restrictMemory_sub initState.dmem _ p b hd0
      have hs := hsame p hp
      rw [hd0] at hs
      have h1 := hframe.sub p b hs
      rw [h1, hsub]
  · intro p hp
    cases hd0 : (NativeRustc.restrictMemory initState.dmem _).get? p with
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

open NativeRustc NativeRustcArm SphincsAsm.Statement.Arm in
/-- `VerifyCorrect` implies `VerifyConfined`: the confined statement is `VerifyCorrect` applied to
the entry state whose memory is restricted to the declared stack, input and `.rodata` regions,
which still meets every hypothesis of `VerifyCorrect`. -/
theorem verify_correct_implies_confined (h : VerifyCorrect) : VerifyConfined := by
  intro host kV kMc kMs kK kU kF kH kW kT hV hMc hMs hK hU hF hH hW hT pk msg sig s hR hS hRc hOb hFr hPk hMsg hSig
  dsimp only
  let A : List (BitVec 64 × Nat) := [
      (stackBottom s sphincsStackSize, sphincsStackSize),
      (s.regs.X0.toBitVec, SphincsAsm.Statement.pkSize), (s.regs.X1.toBitVec, SphincsAsm.Statement.msgSize),
      (s.regs.X2.toBitVec, SphincsAsm.Statement.sigSize),
      (roundConstsAddr, roundConstsSize), (oneByteAddr, oneByteSize), (frameAddr, frameSize)]
  let c : MachineData := { s with dmem := restrictMemory s.dmem A }
  -- A read-only buffer of `s` whose region is declared stays one in the restricted state.
  have rb : ∀ {a : BitVec 64} {bs : List UInt8} {n : Nat}, ReadOnlyBuf s.dmem a bs s n →
      (a, bs.length) ∈ A → ReadOnlyBuf c.dmem a bs c n :=
    fun hb hm => ⟨hb.1.restrict hm, hb.2.1, hb.2.2⟩
  have hs : StackOk c sphincsStackSize :=
    ⟨hS.1, hS.2.1, hS.2.2.restrict (by simp [A, stackBottom])⟩
  have hob : (oneByteAddr, oneByteBytes.length) ∈ A := by
    rw [show oneByteBytes.length = oneByteSize by decide]
    simp [A]
  have hfr : (frameAddr, frameBytes.length) ∈ A := by
    rw [show frameBytes.length = frameSize by decide]
    simp [A]
  refine ⟨fun addr hOut => restrictMemory_outside s.dmem hOut, ?_⟩
  exact h hV hMc hMs hK hU hF hH hW hT pk msg sig c hR hs
    (rb (a := roundConstsAddr) hRc (by simp [A]))
    (rb (a := oneByteAddr) hOb hob)
    (rb (a := frameAddr) hFr hfr)
    (rb (a := s.regs.X0.toBitVec) hPk (by simp [A, pk.length_toList]))
    (rb (a := s.regs.X1.toBitVec) hMsg (by simp [A, msg.length_toList]))
    (rb (a := s.regs.X2.toBitVec) hSig (by simp [A, sig.length_toList]))

/-- The two statements of AArch64 `sphincs_verify`'s correctness are equivalent: `VerifyConfined`
says neither more nor less than `VerifyCorrect`. -/
theorem verifyConfined_iff_verifyCorrect :
    SphincsAsm.Statement.Arm.VerifyConfined ↔ SphincsAsm.Statement.Arm.VerifyCorrect :=
  ⟨verify_confined_implies_correct, verify_correct_implies_confined⟩

open SphincsAsm.Statement.BinaryArm NativeRustcArm.BinaryBridge in
/-- **Linked-ELF binary end theorem (AArch64)**: for every wrapper mode `mode`, any raw ELF64 byte
array that `verifyArmElf` accepts against `sphincsArmElfSpecFor mode` satisfies, on `mkArmHost`, the
conclusions of `VerifyConfined` and of the confined theorems of the wrappers that `mode` includes. -/
theorem linkedElfVerifyConfined
    (mode : WrapperMode) : LinkedElfVerifyConfined mode := by
  intro elfBytes lay hok
  have ⟨hPlaced, hRodata⟩ := verifyArmElf_layout _ elfBytes lay hok
  let _ : NativeRustcArm.Host := mkArmHost _ lay (verifyArmElf_structuralOk hok)
  have hlen : 9 ≤ (sphincsArmElfSpecFor mode).codeFns.length := by cases mode <;> decide
  obtain ⟨_, hVerify⟩   := hPlaced 0 (by omega)
  obtain ⟨_, hMemcpy⟩   := hPlaced 1 (by omega)
  obtain ⟨_, hMemset⟩   := hPlaced 2 (by omega)
  obtain ⟨_, hKeccakF⟩  := hPlaced 3 (by omega)
  obtain ⟨_, hUpdate⟩   := hPlaced 4 (by omega)
  obtain ⟨_, hFinalize⟩ := hPlaced 5 (by omega)
  obtain ⟨_, hHash⟩     := hPlaced 6 (by omega)
  obtain ⟨_, hWots⟩     := hPlaced 7 (by omega)
  obtain ⟨_, hTree⟩     := hPlaced 8 (by omega)
  have hRc := congrArg Int64.toBitVec (hRodata 0 (show 0 < 3 by decide))
  have hOb := congrArg Int64.toBitVec (hRodata 1 (show 1 < 3 by decide))
  have hFr := congrArg Int64.toBitVec (hRodata 2 (show 2 < 3 by decide))
  refine ⟨hRc, hOb, hFr, theorems_hold.verifyConfined hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash hWots hTree, ?_⟩
  -- The wrappers follow the nine core functions in `codeFns`, in the order `bool`, `checked`.
  cases mode with
  | none => trivial
  | bool =>
    obtain ⟨_, hBool⟩ := hPlaced 9 (by decide)
    exact theorems_hold.wrapperBoolConfined hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash hWots hTree
  | checked =>
    obtain ⟨_, hChecked⟩ := hPlaced 9 (by decide)
    exact ⟨fun s e hr => theorems_hold.wrapperCheckedInvalid hChecked s hr e,
      theorems_hold.wrapperCheckedValidConfined hChecked hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash hWots hTree⟩
  | all =>
    obtain ⟨_, hBool⟩ := hPlaced 9 (by decide)
    obtain ⟨_, hChecked⟩ := hPlaced 10 (by decide)
    exact ⟨theorems_hold.wrapperBoolConfined hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash hWots hTree,
      fun s e hr => theorems_hold.wrapperCheckedInvalid hChecked s hr e,
      theorems_hold.wrapperCheckedValidConfined hChecked hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash hWots hTree⟩

open NativeRustcArm SphincsAsm.Statement.Arm in
variable [NativeRustcArm.Host] in
/-- The address after the program's last directive is outside the placed code of every function
that ends in an instruction: a state whose return address it is meets `RetOutside`. -/
theorem retOutside_of_end {m : MachineData} {Fs : List (List Directive)}
    (hm : retOf m = NativeRustcArm.Host.addrOf NativeRustcArm.Host.prog.length)
    (hFs : ∀ F ∈ Fs, ∃ i, F.getLast? = some (.instr i)) : RetOutside m Fs := by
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

end SphincsAsm.Arm

/-- info: 'SphincsAsm.Arm.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.Arm.theorems_hold

/-- info: 'SphincsAsm.Arm.verify_confined_implies_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.Arm.verify_confined_implies_correct

/-- info: 'SphincsAsm.Arm.verifyConfined_iff_verifyCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.Arm.verifyConfined_iff_verifyCorrect

/-- info: 'SphincsAsm.Arm.linkedElfVerifyConfined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.Arm.linkedElfVerifyConfined

end
