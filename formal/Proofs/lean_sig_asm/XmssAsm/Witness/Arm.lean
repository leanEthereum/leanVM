module

public import XmssAsm.Arm
public import XmssAsm.Witness.Mem

/-!
# Non-vacuity witness for the AArch64 linked-ELF statement of leanXMSS

`lay` is the layout that `checkLinkedElfArm` finds in the shared library of `xmss_verify` and its
two wrappers that `run/xmss-check.sh` links from the pinned assembly
(`libxmss_wrap_all_aarch64.so`; `run/check-witness-layout-arm.lean`, which the script runs, checks
that it is), and `host` is the `Host` that `mkArmHost` builds from it, the host of
`LinkedElfVerifyConfined .all`.
`hypotheses_hold_together` shows that on this one host the hypotheses of `VerifyCorrect`,
`WrapperBoolCorrect`, `WrapperCheckedInvalid` and `WrapperCheckedValidCorrect` (with their `Placed`
hypotheses) all hold for concrete entry states, so none of these theorems is vacuous there.
`theorems_apply` applies every field of `XmssAsm.Arm.theorems_hold` to those hypotheses.
-/

public section

namespace XmssAsm.Witness.Arm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge
open XmssAsm.Statement XmssAsm.Statement.Arm XmssAsm.Statement.BinaryArm XmssAsm.Witness

/-- The specification with both wrappers. -/
abbrev spec : ArmElfSpec := xmssArmElfSpecFor .all

/-- The layout that `checkLinkedElfArm spec` finds in the AArch64 library of `xmss_verify` and its
wrappers. -/
def lay : ArmElfLayout where
  codeAddrs := [0x12b38, 0x10880, 0x108cc, 0x1406c, 0x144e8, 0x14650, 0x143fc, 0x107ac, 0x107c8]
  rodataAddrs := [0x338, 0x43d]

/-- The layout passes the structural checks of `verifyArmElf`. -/
theorem lay_structuralOk : lay.structuralOk spec = true := by native_decide

/-- The host of `LinkedElfVerifyConfined .all` at `lay`. -/
instance host : NativeRustcArm.Host := mkArmHost spec lay lay_structuralOk

private theorem rcAddr : roundConstsAddr = (0x338 : BitVec 64) :=
  (congrArg Int64.toBitVec ((ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).2 0 (by native_decide))).trans
    (by native_decide)

private theorem fcAddr : framedContextAddr = (0x43d : BitVec 64) :=
  (congrArg Int64.toBitVec ((ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).2 1 (by native_decide))).trans
    (by native_decide)

private def sp : UInt64 := 0x70000000
private def pk : UInt64 := 0x10000000
private def msg : UInt64 := 0x10001000
private def sig : UInt64 := 0x10002000
private def pkV : Vector UInt8 pkSize := Vector.replicate pkSize 0
private def msgV : Vector UInt8 msgSize := Vector.replicate msgSize 0
private def sigV : Vector UInt8 sigSize := Vector.replicate sigSize 0

/-- The entry memory: the wrapper stack (zero) below `sp`, the two tables at their addresses in
`lay`, and zero inputs. -/
private def d1 : DataMem := storeBytes {} (sp.toBitVec - BitVec.ofNat 64 wrapperStackSize) (List.replicate wrapperStackSize 0)
private def d2 : DataMem := storeBytes d1 (0x338 : BitVec 64) roundConstsBytes
private def d3 : DataMem := storeBytes d2 (0x43d : BitVec 64) framedContextBytes
private def d4 : DataMem := storeBytes d3 pk.toBitVec pkV.toList
private def d5 : DataMem := storeBytes d4 msg.toBitVec msgV.toList
private def dm : DataMem := storeBytes d5 sig.toBitVec sigV.toList

/-- A return address after the program's last directive, outside the code of every function. -/
private def retEnd : UInt64 :=
  UInt64.ofBitVec (BitVec.ofInt 64 (NativeRustcArm.Host.addrOf NativeRustcArm.Host.prog.length).toInt)

-- Unfolding the nine functions' programs to their last directive needs the deeper recursion.
set_option maxRecDepth 100000 in
/-- A state with the return address `retEnd` meets `RetOutside` for `xmss_verify`, its six callees
and both wrappers, each of which ends in an instruction. -/
private theorem retOutside (s : MachineData) (h : s.regs.X30 = retEnd) :
    RetOutside s (Wrapper.XmssBool.code :: Wrapper.XmssChecked.code :: verifyCodes) := by
  refine XmssAsm.Arm.retOutside_of_end (retOf_ofInt _ s h) ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- Entry state of `xmss_verify` and `xmss_verify_bool`. -/
private def sv : MachineData :=
  { regs := { SP := sp, X0 := pk, X1 := msg, X2 := sig, X30 := retEnd },
    dmem := dm }
/-- Entry state of `xmss_verify_checked` with valid arguments. -/
private def sc : MachineData :=
  { regs := { SP := sp, X0 := pk, X1 := 40, X2 := msg, X3 := 40, X4 := sig, X5 := 2264, X30 := retEnd },
    dmem := dm }
/-- Entry state of `xmss_verify_checked` with a null public key. -/
private def si : MachineData :=
  { regs := { SP := sp, X0 := 0, X1 := 40, X2 := msg, X3 := 40, X4 := sig, X5 := 2264, X30 := retEnd },
    dmem := dm }

private theorem sv_dmem : sv.dmem = dm := by simp only [sv]
private theorem sv_sp : sv.regs.SP = sp := by simp only [sv]
private theorem sc_dmem : sc.dmem = dm := by simp only [sc]
private theorem sc_sp : sc.regs.SP = sp := by simp only [sc]

private theorem rcLen : roundConstsBytes.length = 192 := by native_decide
private theorem fcLen : framedContextBytes.length = 16 := by native_decide

private theorem bytes :
    HoldsAt dm (sp.toBitVec - BitVec.ofNat 64 wrapperStackSize) (List.replicate wrapperStackSize 0) ∧
    HoldsAt dm (0x338 : BitVec 64) roundConstsBytes ∧
    HoldsAt dm (0x43d : BitVec 64) framedContextBytes ∧
    HoldsAt dm pk.toBitVec pkV.toList ∧ HoldsAt dm msg.toBitVec msgV.toList ∧
    HoldsAt dm sig.toBitVec sigV.toList := by
  have hrcLen := rcLen
  have hfcLen := fcLen
  have hpkL : pkV.toList.length = 40 := by simp [pkV]
  have hmsgL : msgV.toList.length = 40 := by simp [msgV]
  have hsigL : sigV.toList.length = 2264 := by simp [sigV]
  have hz : (List.replicate wrapperStackSize (0 : UInt8)).length = 7216 := List.length_replicate
  have hstk : (sp.toBitVec - BitVec.ofNat 64 wrapperStackSize).toNat = 0x70000000 - 7216 := by native_decide
  have hpk : pk.toBitVec.toNat = 0x10000000 := rfl
  have hmsg : msg.toBitVec.toNat = 0x10001000 := rfl
  have hsig : sig.toBitVec.toNat = 0x10002000 := rfl
  have a1 : (0x338 : BitVec 64).toNat = 0x338 := rfl
  have a2 : (0x43d : BitVec 64).toNat = 0x43d := rfl
  -- Each fact: written by one store, kept by every later store to a disjoint range.
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have b : HoldsAt d1 _ _ := holdsAt_storeBytes _ _ _ (by omega)
    have b : HoldsAt d2 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d3 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d4 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d5 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
  · have b : HoldsAt d2 _ _ := holdsAt_storeBytes _ _ _ (by omega)
    have b : HoldsAt d3 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d4 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d5 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
  · have b : HoldsAt d3 _ _ := holdsAt_storeBytes _ _ _ (by omega)
    have b : HoldsAt d4 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d5 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
  · have b : HoldsAt d4 _ _ := holdsAt_storeBytes _ _ _ (by omega)
    have b : HoldsAt d5 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
  · have b : HoldsAt d5 _ _ := holdsAt_storeBytes _ _ _ (by omega)
    exact holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
  · exact holdsAt_storeBytes _ _ _ (by omega)

private theorem hspv : sp.toBitVec = (0x70000000 : BitVec 64) := rfl

/-- `sp` is 16-byte aligned and the `n` bytes below it are data memory, for every `n` up to the
wrapper stack. -/
private theorem stackOk (s : MachineData) (hd : s.dmem = dm) (hr : s.regs.SP = sp) (n : Nat)
    (hn : n ≤ wrapperStackSize) : StackOk s n := by
  obtain ⟨hlowB, -⟩ := bytes
  have hn' : n ≤ 7216 := hn
  refine ⟨by rw [hr]; native_decide, by rw [hr]; change n ≤ 0x70000000; omega, fun i hi => ?_⟩
  rw [hr, hd]
  have hk : wrapperStackSize - n + i < (List.replicate wrapperStackSize (0 : UInt8)).length := by
    rw [List.length_replicate]; omega
  have heq : sp.toBitVec - BitVec.ofNat 64 n + BitVec.ofNat 64 i =
      (sp.toBitVec - BitVec.ofNat 64 wrapperStackSize) + BitVec.ofNat 64 (wrapperStackSize - n + i) := by
    rw [hspv, show wrapperStackSize = 7216 from rfl]; bv_omega
  rw [heq, hlowB _ hk]; rfl

/-- A range below the wrapper stack or from `sp` up is apart from the `n` bytes below `sp`. -/
private theorem apart (s : MachineData) (hr : s.regs.SP = sp) (a : BitVec 64) (len n : Nat)
    (hn : n ≤ wrapperStackSize)
    (hap : a.toNat + len ≤ 0x70000000 - 7216 ∨ 0x70000000 ≤ a.toNat) :
    Apart a len (stackBottom s n) n := by
  have hn' : n ≤ 7216 := hn
  have h : (sp.toBitVec - BitVec.ofNat 64 n).toNat = 0x70000000 - n := by
    rw [hspv]; bv_omega
  unfold stackBottom; rw [hr]; unfold Apart; rw [h]; omega

/-- A buffer of the entry memory below the wrapper stack or from `sp` up is a read-only buffer for
`xmss_verify`. -/
private theorem rbuf (s : MachineData) (hd : s.dmem = dm) (hr : s.regs.SP = sp) (a : BitVec 64)
    (bs : List UInt8) (hb : HoldsAt dm a bs) (hno : a.toNat + bs.length ≤ 2 ^ 64)
    (hap : a.toNat + bs.length ≤ 0x70000000 - 7216 ∨ 0x70000000 ≤ a.toNat) :
    ReadOnlyBuf s.dmem a bs s xmssStackSize :=
  ⟨by rw [hd]; exact hb, hno, apart s hr a bs.length xmssStackSize (by native_decide) hap⟩

/-- The same buffer is a read-only buffer for a wrapper. -/
private theorem wbuf (s : MachineData) (hd : s.dmem = dm) (hr : s.regs.SP = sp) (a : BitVec 64)
    (bs : List UInt8) (hb : HoldsAt dm a bs) (hno : a.toNat + bs.length ≤ 2 ^ 64)
    (hap : a.toNat + bs.length ≤ 0x70000000 - 7216 ∨ 0x70000000 ≤ a.toNat) :
    WrapperReadOnlyBuf s.dmem a bs s :=
  ⟨by rw [hd]; exact hb, hno, apart s hr a bs.length wrapperStackSize (Nat.le_refl _) hap⟩

/-- **The hypotheses of the AArch64 theorems hold together on a host from a linked ELF.** On
`host`, built by `mkArmHost` from the layout of the AArch64 library of `xmss_verify` and its
wrappers, the seven core functions and both wrappers are placed, and concrete entry states meet
every hypothesis of `VerifyCorrect`, of `WrapperBoolCorrect`, of `WrapperCheckedInvalid` (on a null
public key) and of `WrapperCheckedValidCorrect` (on valid arguments). -/
theorem hypotheses_hold_together :
    ∃ (kV kMc kMs kK kU kF kH kB kC : Nat),
      Placed Xmss.XmssVerify.code kV ∧ Placed Common.Memcpy.code kMc ∧
      Placed Common.Memset.code kMs ∧ Placed Common.KeccakF.code kK ∧
      Placed Common.Update.code kU ∧ Placed Common.Finalize.code kF ∧
      Placed Common.Hash.code kH ∧
      Placed Wrapper.XmssBool.code kB ∧ Placed Wrapper.XmssChecked.code kC ∧
      (∃ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
          (sigBytes : Vector UInt8 sigSize) (s : MachineData),
        RetOutside s verifyCodes ∧ StackOk s xmssStackSize ∧
        ReadOnlyBuf s.dmem roundConstsAddr roundConstsBytes s xmssStackSize ∧
        ReadOnlyBuf s.dmem framedContextAddr framedContextBytes s xmssStackSize ∧
        ReadOnlyBuf s.dmem s.regs.X0.toBitVec pkBytes.toList s xmssStackSize ∧
        ReadOnlyBuf s.dmem s.regs.X1.toBitVec msgBytes.toList s xmssStackSize ∧
        ReadOnlyBuf s.dmem s.regs.X2.toBitVec sigBytes.toList s xmssStackSize) ∧
      (∃ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
          (sigBytes : Vector UInt8 sigSize) (s : MachineData),
        RetOutside s (Wrapper.XmssBool.code :: verifyCodes) ∧ StackOk s wrapperStackSize ∧
        WrapperReadOnlyBuf s.dmem roundConstsAddr roundConstsBytes s ∧
        WrapperReadOnlyBuf s.dmem framedContextAddr framedContextBytes s ∧
        WrapperReadOnlyBuf s.dmem s.regs.X0.toBitVec pkBytes.toList s ∧
        WrapperReadOnlyBuf s.dmem s.regs.X1.toBitVec msgBytes.toList s ∧
        WrapperReadOnlyBuf s.dmem s.regs.X2.toBitVec sigBytes.toList s) ∧
      (∃ (s : MachineData) (errCode : Nat),
        RetOutside s [Wrapper.XmssChecked.code] ∧
        checkedErrorCode s.regs.X0.toBitVec s.regs.X1.toBitVec s.regs.X2.toBitVec
          s.regs.X3.toBitVec s.regs.X4.toBitVec s.regs.X5.toBitVec = some errCode) ∧
      (∃ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
          (sigBytes : Vector UInt8 sigSize) (s : MachineData),
        RetOutside s (Wrapper.XmssChecked.code :: verifyCodes) ∧
        checkedErrorCode s.regs.X0.toBitVec s.regs.X1.toBitVec s.regs.X2.toBitVec
          s.regs.X3.toBitVec s.regs.X4.toBitVec s.regs.X5.toBitVec = none ∧
        StackOk s wrapperStackSize ∧
        WrapperReadOnlyBuf s.dmem roundConstsAddr roundConstsBytes s ∧
        WrapperReadOnlyBuf s.dmem framedContextAddr framedContextBytes s ∧
        WrapperReadOnlyBuf s.dmem s.regs.X0.toBitVec pkBytes.toList s ∧
        WrapperReadOnlyBuf s.dmem s.regs.X2.toBitVec msgBytes.toList s ∧
        WrapperReadOnlyBuf s.dmem s.regs.X4.toBitVec sigBytes.toList s) := by
  obtain ⟨_, hV⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 0 (by native_decide)
  obtain ⟨_, hMc⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 1 (by native_decide)
  obtain ⟨_, hMs⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 2 (by native_decide)
  obtain ⟨_, hK⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 3 (by native_decide)
  obtain ⟨_, hU⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 4 (by native_decide)
  obtain ⟨_, hF⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 5 (by native_decide)
  obtain ⟨_, hH⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 6 (by native_decide)
  obtain ⟨_, hB⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 7 (by native_decide)
  obtain ⟨_, hC⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 8 (by native_decide)
  obtain ⟨-, hrc, hfc, hpkB, hmsgB, hsigB⟩ := bytes
  have hpkL : pkV.toList.length = 40 := by simp [pkV]
  have hmsgL : msgV.toList.length = 40 := by simp [msgV]
  have hsigL : sigV.toList.length = 2264 := by simp [sigV]
  have hrcN : (0x338 : BitVec 64).toNat + roundConstsBytes.length ≤ 2 ^ 64 := by rw [rcLen]; native_decide
  have hrcA : (0x338 : BitVec 64).toNat + roundConstsBytes.length ≤ 0x70000000 - 7216 ∨
      0x70000000 ≤ (0x338 : BitVec 64).toNat := by rw [rcLen]; native_decide
  have hfcN : (0x43d : BitVec 64).toNat + framedContextBytes.length ≤ 2 ^ 64 := by rw [fcLen]; native_decide
  have hfcA : (0x43d : BitVec 64).toNat + framedContextBytes.length ≤ 0x70000000 - 7216 ∨
      0x70000000 ≤ (0x43d : BitVec 64).toNat := by rw [fcLen]; native_decide
  -- Each `RetOutside` list is a sublist of the one `retOutside` proves.
  have hret : ∀ (s : MachineData), s.regs.X30 = retEnd → ∀ Fs : List (List Directive),
      (∀ F ∈ Fs, F ∈ Wrapper.XmssBool.code :: Wrapper.XmssChecked.code :: verifyCodes) → RetOutside s Fs :=
    fun s h _ hsub F hF => retOutside s h F (hsub F hF)
  refine ⟨_, _, _, _, _, _, _, _, _, hV, hMc, hMs, hK, hU, hF, hH, hB, hC, ?_, ?_, ?_, ?_⟩
  · refine ⟨pkV, msgV, sigV, sv, hret sv rfl _ (by simp), stackOk sv sv_dmem sv_sp _ (by native_decide),
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [rcAddr]; exact rbuf sv sv_dmem sv_sp _ _ hrc hrcN hrcA
    · rw [fcAddr]; exact rbuf sv sv_dmem sv_sp _ _ hfc hfcN hfcA
    · exact rbuf sv sv_dmem sv_sp _ _ hpkB (by rw [hpkL]; native_decide) (by rw [hpkL]; native_decide)
    · exact rbuf sv sv_dmem sv_sp _ _ hmsgB (by rw [hmsgL]; native_decide) (by rw [hmsgL]; native_decide)
    · exact rbuf sv sv_dmem sv_sp _ _ hsigB (by rw [hsigL]; native_decide) (by rw [hsigL]; native_decide)
  · refine ⟨pkV, msgV, sigV, sv, hret sv rfl _ (by simp), stackOk sv sv_dmem sv_sp _ (Nat.le_refl _),
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [rcAddr]; exact wbuf sv sv_dmem sv_sp _ _ hrc hrcN hrcA
    · rw [fcAddr]; exact wbuf sv sv_dmem sv_sp _ _ hfc hfcN hfcA
    · exact wbuf sv sv_dmem sv_sp _ _ hpkB (by rw [hpkL]; native_decide) (by rw [hpkL]; native_decide)
    · exact wbuf sv sv_dmem sv_sp _ _ hmsgB (by rw [hmsgL]; native_decide) (by rw [hmsgL]; native_decide)
    · exact wbuf sv sv_dmem sv_sp _ _ hsigB (by rw [hsigL]; native_decide) (by rw [hsigL]; native_decide)
  · exact ⟨si, 2, hret si rfl _ (by simp), by decide⟩
  · refine ⟨pkV, msgV, sigV, sc, hret sc rfl _ (by simp), by native_decide,
      stackOk sc sc_dmem sc_sp _ (Nat.le_refl _), ?_, ?_, ?_, ?_, ?_⟩
    · rw [rcAddr]; exact wbuf sc sc_dmem sc_sp _ _ hrc hrcN hrcA
    · rw [fcAddr]; exact wbuf sc sc_dmem sc_sp _ _ hfc hfcN hfcA
    · exact wbuf sc sc_dmem sc_sp _ _ hpkB (by rw [hpkL]; native_decide) (by rw [hpkL]; native_decide)
    · exact wbuf sc sc_dmem sc_sp _ _ hmsgB (by rw [hmsgL]; native_decide) (by rw [hmsgL]; native_decide)
    · exact wbuf sc sc_dmem sc_sp _ _ hsigB (by rw [hsigL]; native_decide) (by rw [hsigL]; native_decide)

/-- **Every end theorem applies on the host.** Each field of `XmssAsm.Arm.theorems_hold`, including
`WrapperCheckedInvalid` and `WrapperCheckedInvalidCorrect` on the rejected arguments, applies to the
entry states of `hypotheses_hold_together` and gives its conclusion. -/
theorem theorems_apply : True := by
  obtain ⟨kV, kMc, kMs, kK, kU, kF, kH, kB, kC, hV, hMc, hMs, hK, hU, hF, hH, hB, hC,
    ⟨pk1, msg1, sig1, s1, a0, a1, a2, a3, a4, a5, a6⟩,
    ⟨pk2, msg2, sig2, s2, b0, b1, b2, b3, b4, b5, b6⟩,
    ⟨s3, errCode, c0, c1⟩,
    ⟨pk4, msg4, sig4, s4, d0, dv, d1, d2, d3, d4, d5, d6⟩⟩ := hypotheses_hold_together
  have t := _root_.XmssAsm.Arm.theorems_hold
  have h1 := t.verifyCorrect hV hMc hMs hK hU hF hH pk1 msg1 sig1 s1 a0 a1 a2 a3 a4 a5 a6
  have ⟨_, h2⟩ := t.verifyConfined hV hMc hMs hK hU hF hH pk1 msg1 sig1 s1 a0 a1 a2 a3 a4 a5 a6
  have h3 := t.wrapperBoolCorrect hB hV hMc hMs hK hU hF hH pk2 msg2 sig2 s2 b0 b1 b2 b3 b4 b5 b6
  have ⟨_, h4⟩ := t.wrapperBoolConfined hB hV hMc hMs hK hU hF hH pk2 msg2 sig2 s2 b0 b1 b2 b3 b4 b5 b6
  have ⟨_, h5⟩ := t.wrapperCheckedInvalid hC s3 c0 errCode c1
  have h6 := t.wrapperCheckedInvalidCorrect hC s3 c0 errCode c1
  have h7 := t.wrapperCheckedValidCorrect hC hV hMc hMs hK hU hF hH pk4 msg4 sig4 s4 d0 dv d1 d2 d3 d4 d5 d6
  have ⟨_, h8⟩ := t.wrapperCheckedValidConfined hC hV hMc hMs hK hU hF hH pk4 msg4 sig4 s4 d0 dv d1 d2 d3 d4 d5 d6
  trivial

end XmssAsm.Witness.Arm

end

/-- info: 'XmssAsm.Witness.Arm.hypotheses_hold_together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.Witness.Arm.hypotheses_hold_together

/-- info: 'XmssAsm.Witness.Arm.theorems_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.Witness.Arm.theorems_apply
