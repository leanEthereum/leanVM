module

public import SphincsAsm.Arm
public import SphincsAsm.Witness.Mem

/-!
# Non-vacuity witness for the AArch64 linked-ELF statement

`lay` is the layout that `checkLinkedElfArm` finds in an AArch64 build of `liblean_pq_native.so`
(an `lld` link of the pinned assembly `rustc/asm/{signatures,wrapper}-aarch64.s`), and `host` is the `Host` that `mkArmHost` builds from
it, the host of `LinkedElfVerifyConfined .all`.
`hypotheses_hold_together` shows that on this one host the hypotheses of `VerifyCorrect`,
`WrapperBoolCorrect` and `WrapperCheckedValidCorrect` (with their `Placed` hypotheses) all hold for
concrete entry states, so none of these theorems is vacuous there.
-/

public section

namespace SphincsAsm.Witness.Arm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge
open SphincsAsm.Statement SphincsAsm.Statement.Arm SphincsAsm.Statement.BinaryArm SphincsAsm.Witness

/-- The specification with both wrappers. -/
abbrev spec : ArmElfSpec := sphincsArmElfSpecFor .all

/-- The layout that `checkLinkedElfArm spec` finds in an AArch64 `liblean_pq_native.so`. -/
def lay : ArmElfLayout where
  codeAddrs := [2164688, 2164536, 2164612, 2175168, 2176316, 2176676, 2176080, 2177080, 2180584, 2180952, 2180980]
  rodataAddrs := [2097736, 2098019, 2097977]

/-- The layout passes the structural checks of `verifyArmElf`. -/
theorem lay_structuralOk : lay.structuralOk spec = true := by decide +kernel

/-- The host of `LinkedElfVerifyConfined .all` at `lay`. -/
instance host : NativeRustcArm.Host := mkArmHost spec lay lay_structuralOk

private theorem rcAddr : roundConstsAddr = (0x200248 : BitVec 64) :=
  (congrArg Int64.toBitVec ((ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).2 0 (by decide))).trans
    (by decide)

private theorem oneAddr : oneByteAddr = (0x200363 : BitVec 64) :=
  (congrArg Int64.toBitVec ((ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).2 1 (by decide))).trans
    (by decide)

private theorem frAddr : frameAddr = (0x200339 : BitVec 64) :=
  (congrArg Int64.toBitVec ((ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).2 2 (by decide))).trans
    (by decide)

private def sp : UInt64 := 0x70000000
private def pk : UInt64 := 0x10000000
private def msg : UInt64 := 0x10001000
private def sig : UInt64 := 0x10002000
private def pkV : Vector UInt8 pkSize := Vector.replicate pkSize 0
private def msgV : Vector UInt8 msgSize := Vector.replicate msgSize 0
private def sigV : Vector UInt8 sigSize := Vector.replicate sigSize 0

/-- The entry memory: the wrapper stack (zero) below `sp`, the three tables at their addresses in
`lay`, and zero inputs. -/
private def d1 : DataMem := storeBytes {} (sp.toBitVec - BitVec.ofNat 64 wrapperStackSize) (List.replicate wrapperStackSize 0)
private def d2 : DataMem := storeBytes d1 (0x200248 : BitVec 64) roundConstsBytes
private def d3 : DataMem := storeBytes d2 (0x200363 : BitVec 64) oneByteBytes
private def d4 : DataMem := storeBytes d3 (0x200339 : BitVec 64) frameBytes
private def d5 : DataMem := storeBytes d4 pk.toBitVec pkV.toList
private def d6 : DataMem := storeBytes d5 msg.toBitVec msgV.toList
private def dm : DataMem := storeBytes d6 sig.toBitVec sigV.toList

/-- A return address after the program's last directive, outside the code of every function. -/
private def retEnd : UInt64 :=
  UInt64.ofBitVec (BitVec.ofInt 64 (NativeRustcArm.Host.addrOf NativeRustcArm.Host.prog.length).toInt)

set_option maxRecDepth 100000 in
/-- A state with the return address `retEnd` meets `RetOutside` for the nine core functions and both
wrappers, each of which ends in an instruction. -/
private theorem retOutside (s : MachineData) (h : s.regs.X30 = retEnd) :
    RetOutside s (Wrapper.Bool.code :: Wrapper.Checked.code :: verifyCodes) := by
  refine SphincsAsm.Arm.retOutside_of_end (retOf_ofInt _ s h) ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- Entry state of `sphincs_verify`. -/
private def sv : MachineData :=
  { regs := { SP := sp, X0 := pk, X1 := msg, X2 := sig, X30 := retEnd },
    dmem := dm }
/-- Entry state of `sphincs_verify_bool`. -/
private def sb : MachineData :=
  { regs := { SP := sp, X0 := pk, X1 := msg, X2 := sig, X30 := retEnd },
    dmem := dm }
/-- Entry state of `sphincs_verify_checked` with valid arguments. -/
private def sc : MachineData :=
  { regs := { SP := sp, X0 := pk, X1 := 36, X2 := msg, X3 := 36, X4 := sig, X5 := 9930, X30 := retEnd },
    dmem := dm }

private theorem sv_dmem : sv.dmem = dm := by simp only [sv]
private theorem sv_sp : sv.regs.SP = sp := by simp only [sv]
private theorem sb_dmem : sb.dmem = dm := by simp only [sb]
private theorem sb_sp : sb.regs.SP = sp := by simp only [sb]
private theorem sc_dmem : sc.dmem = dm := by simp only [sc]
private theorem sc_sp : sc.regs.SP = sp := by simp only [sc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem bytes :
    HoldsAt dm (sp.toBitVec - BitVec.ofNat 64 wrapperStackSize) (List.replicate wrapperStackSize 0) ∧
    HoldsAt dm (0x200248 : BitVec 64) roundConstsBytes ∧
    HoldsAt dm (0x200363 : BitVec 64) oneByteBytes ∧
    HoldsAt dm (0x200339 : BitVec 64) frameBytes ∧
    HoldsAt dm pk.toBitVec pkV.toList ∧ HoldsAt dm msg.toBitVec msgV.toList ∧
    HoldsAt dm sig.toBitVec sigV.toList := by
  have hrcLen : roundConstsBytes.length = 192 := by decide
  have honeLen : oneByteBytes.length = 1 := by decide
  have hfrLen : frameBytes.length = 42 := by decide
  have hpkL : pkV.toList.length = 36 := by simp [pkV]
  have hmsgL : msgV.toList.length = 36 := by simp [msgV]
  have hsigL : sigV.toList.length = 9930 := by simp [sigV]
  have hz : (List.replicate wrapperStackSize (0 : UInt8)).length = 30032 := List.length_replicate
  have hstk : (sp.toBitVec - BitVec.ofNat 64 wrapperStackSize).toNat = 0x70000000 - 30032 := by decide
  have hpk : pk.toBitVec.toNat = 0x10000000 := rfl
  have hmsg : msg.toBitVec.toNat = 0x10001000 := rfl
  have hsig : sig.toBitVec.toNat = 0x10002000 := rfl
  have a1 : (0x200248 : BitVec 64).toNat = 0x200248 := rfl
  have a2 : (0x200363 : BitVec 64).toNat = 0x200363 := rfl
  have a3 : (0x200339 : BitVec 64).toNat = 0x200339 := rfl
  -- Each fact: written by one store, kept by every later store to a disjoint range.
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have b : HoldsAt d1 _ _ := holdsAt_storeBytes _ _ _ (by omega)
    have b : HoldsAt d2 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d3 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d4 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d5 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d6 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
  · have b : HoldsAt d2 _ _ := holdsAt_storeBytes _ _ _ (by omega)
    have b : HoldsAt d3 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d4 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d5 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d6 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
  · have b : HoldsAt d3 _ _ := holdsAt_storeBytes _ _ _ (by omega)
    have b : HoldsAt d4 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d5 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d6 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
  · have b : HoldsAt d4 _ _ := holdsAt_storeBytes _ _ _ (by omega)
    have b : HoldsAt d5 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    have b : HoldsAt d6 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
  · have b : HoldsAt d5 _ _ := holdsAt_storeBytes _ _ _ (by omega)
    have b : HoldsAt d6 _ _ := holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
  · have b : HoldsAt d6 _ _ := holdsAt_storeBytes _ _ _ (by omega)
    exact holdsAt_storeBytes_other b (by omega) (by omega) (by omega)
  · exact holdsAt_storeBytes _ _ _ (by omega)

private theorem hspv : sp.toBitVec = (0x70000000 : BitVec 64) := rfl

/-- `sp` is 16-byte aligned and the `n` bytes below it are data memory, for every `n` up to the
wrapper stack. -/
private theorem stackOk (s : MachineData) (hd : s.dmem = dm) (hr : s.regs.SP = sp) (n : Nat)
    (hn : n ≤ wrapperStackSize) : StackOk s n := by
  obtain ⟨hlowB, -⟩ := bytes
  have hn' : n ≤ 30032 := hn
  refine ⟨by rw [hr]; decide, by rw [hr]; change n ≤ 0x70000000; omega, fun i hi => ?_⟩
  rw [hr, hd]
  have hk : wrapperStackSize - n + i < (List.replicate wrapperStackSize (0 : UInt8)).length := by
    rw [List.length_replicate]; omega
  have heq : sp.toBitVec - BitVec.ofNat 64 n + BitVec.ofNat 64 i =
      (sp.toBitVec - BitVec.ofNat 64 wrapperStackSize) + BitVec.ofNat 64 (wrapperStackSize - n + i) := by
    rw [hspv, show wrapperStackSize = 30032 from rfl]; bv_omega
  rw [heq, hlowB _ hk]; rfl

/-- A range below the wrapper stack or from `sp` up is apart from the `n` bytes below `sp`. -/
private theorem apart (s : MachineData) (hr : s.regs.SP = sp) (a : BitVec 64) (len n : Nat)
    (hn : n ≤ wrapperStackSize)
    (hap : a.toNat + len ≤ 0x70000000 - 30032 ∨ 0x70000000 ≤ a.toNat) :
    Apart a len (stackBottom s n) n := by
  have hn' : n ≤ 30032 := hn
  have h : (sp.toBitVec - BitVec.ofNat 64 n).toNat = 0x70000000 - n := by
    rw [hspv]; bv_omega
  unfold stackBottom; rw [hr]; unfold Apart; rw [h]; omega

/-- A buffer of the entry memory below the wrapper stack or from `sp` up is a read-only buffer for
`sphincs_verify`. -/
private theorem rbuf (s : MachineData) (hd : s.dmem = dm) (hr : s.regs.SP = sp) (a : BitVec 64)
    (bs : List UInt8) (hb : HoldsAt dm a bs) (hno : a.toNat + bs.length ≤ 2 ^ 64)
    (hap : a.toNat + bs.length ≤ 0x70000000 - 30032 ∨ 0x70000000 ≤ a.toNat) :
    ReadOnlyBuf s.dmem a bs s sphincsStackSize :=
  ⟨by rw [hd]; exact hb, hno, apart s hr a bs.length sphincsStackSize (by decide) hap⟩

/-- The same buffer is a read-only buffer for a wrapper. -/
private theorem wbuf (s : MachineData) (hd : s.dmem = dm) (hr : s.regs.SP = sp) (a : BitVec 64)
    (bs : List UInt8) (hb : HoldsAt dm a bs) (hno : a.toNat + bs.length ≤ 2 ^ 64)
    (hap : a.toNat + bs.length ≤ 0x70000000 - 30032 ∨ 0x70000000 ≤ a.toNat) :
    WrapperReadOnlyBuf s.dmem a bs s :=
  ⟨by rw [hd]; exact hb, hno, apart s hr a bs.length wrapperStackSize (Nat.le_refl _) hap⟩

set_option maxRecDepth 100000 in
private theorem rcLen : roundConstsBytes.length = 192 := by decide
private theorem oneLen : oneByteBytes.length = 1 := by decide
private theorem frLen : frameBytes.length = 42 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **The hypotheses of the AArch64 theorems hold together on a host from a linked ELF.** On
`host`, built by `mkArmHost` from the layout of a linked `liblean_pq_native.so`, the nine core
functions and both wrappers are placed, and concrete entry states meet every hypothesis of
`VerifyCorrect`, of `WrapperBoolCorrect` and of `WrapperCheckedValidCorrect` (the last on valid
arguments). -/
theorem hypotheses_hold_together :
    ∃ (kV kMc kMs kK kU kF kH kW kT kB kC : Nat),
      Placed Sphincs.SphincsVerify.code kV ∧ Placed Common.Memcpy.code kMc ∧
      Placed Common.Memset.code kMs ∧ Placed Common.KeccakF.code kK ∧
      Placed Common.Update.code kU ∧ Placed Common.Finalize.code kF ∧
      Placed Common.Hash.code kH ∧ Placed Sphincs.WotsLeaf.code kW ∧
      Placed Sphincs.TreeFold.code kT ∧ Placed Wrapper.Bool.code kB ∧ Placed Wrapper.Checked.code kC ∧
      (∃ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
          (sigBytes : Vector UInt8 sigSize) (s : MachineData),
        RetOutside s verifyCodes ∧ StackOk s sphincsStackSize ∧
        ReadOnlyBuf s.dmem roundConstsAddr roundConstsBytes s sphincsStackSize ∧
        ReadOnlyBuf s.dmem oneByteAddr oneByteBytes s sphincsStackSize ∧
        ReadOnlyBuf s.dmem frameAddr frameBytes s sphincsStackSize ∧
        ReadOnlyBuf s.dmem s.regs.X0.toBitVec pkBytes.toList s sphincsStackSize ∧
        ReadOnlyBuf s.dmem s.regs.X1.toBitVec msgBytes.toList s sphincsStackSize ∧
        ReadOnlyBuf s.dmem s.regs.X2.toBitVec sigBytes.toList s sphincsStackSize) ∧
      (∃ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
          (sigBytes : Vector UInt8 sigSize) (s : MachineData),
        RetOutside s (Wrapper.Bool.code :: verifyCodes) ∧ StackOk s wrapperStackSize ∧
        WrapperReadOnlyBuf s.dmem roundConstsAddr roundConstsBytes s ∧
        WrapperReadOnlyBuf s.dmem oneByteAddr oneByteBytes s ∧
        WrapperReadOnlyBuf s.dmem frameAddr frameBytes s ∧
        WrapperReadOnlyBuf s.dmem s.regs.X0.toBitVec pkBytes.toList s ∧
        WrapperReadOnlyBuf s.dmem s.regs.X1.toBitVec msgBytes.toList s ∧
        WrapperReadOnlyBuf s.dmem s.regs.X2.toBitVec sigBytes.toList s) ∧
      (∃ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
          (sigBytes : Vector UInt8 sigSize) (s : MachineData),
        RetOutside s (Wrapper.Checked.code :: verifyCodes) ∧
        Native.SphincsVerifier.checkedErrorCode s.regs.X0.toBitVec s.regs.X1.toBitVec
          s.regs.X2.toBitVec s.regs.X3.toBitVec s.regs.X4.toBitVec s.regs.X5.toBitVec = none ∧
        StackOk s wrapperStackSize ∧
        WrapperReadOnlyBuf s.dmem roundConstsAddr roundConstsBytes s ∧
        WrapperReadOnlyBuf s.dmem oneByteAddr oneByteBytes s ∧
        WrapperReadOnlyBuf s.dmem frameAddr frameBytes s ∧
        WrapperReadOnlyBuf s.dmem s.regs.X0.toBitVec pkBytes.toList s ∧
        WrapperReadOnlyBuf s.dmem s.regs.X2.toBitVec msgBytes.toList s ∧
        WrapperReadOnlyBuf s.dmem s.regs.X4.toBitVec sigBytes.toList s) := by
  obtain ⟨_, hV⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 0 (by decide)
  obtain ⟨_, hMc⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 1 (by decide)
  obtain ⟨_, hMs⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 2 (by decide)
  obtain ⟨_, hK⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 3 (by decide)
  obtain ⟨_, hU⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 4 (by decide)
  obtain ⟨_, hF⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 5 (by decide)
  obtain ⟨_, hH⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 6 (by decide)
  obtain ⟨_, hW⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 7 (by decide)
  obtain ⟨_, hT⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 8 (by decide)
  obtain ⟨_, hB⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 9 (by decide)
  obtain ⟨_, hC⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 10 (by decide)
  obtain ⟨-, hrc, hone, hfr, hpkB, hmsgB, hsigB⟩ := bytes
  have hpkL : pkV.toList.length = 36 := by simp [pkV]
  have hmsgL : msgV.toList.length = 36 := by simp [msgV]
  have hsigL : sigV.toList.length = 9930 := by simp [sigV]
  have hrcN : (0x200248 : BitVec 64).toNat + roundConstsBytes.length ≤ 2 ^ 64 := by rw [rcLen]; decide
  have hrcA : (0x200248 : BitVec 64).toNat + roundConstsBytes.length ≤ 0x70000000 - 30032 ∨
      0x70000000 ≤ (0x200248 : BitVec 64).toNat := by rw [rcLen]; decide
  have honeN : (0x200363 : BitVec 64).toNat + oneByteBytes.length ≤ 2 ^ 64 := by rw [oneLen]; decide
  have honeA : (0x200363 : BitVec 64).toNat + oneByteBytes.length ≤ 0x70000000 - 30032 ∨
      0x70000000 ≤ (0x200363 : BitVec 64).toNat := by rw [oneLen]; decide
  have hfrN : (0x200339 : BitVec 64).toNat + frameBytes.length ≤ 2 ^ 64 := by rw [frLen]; decide
  have hfrA : (0x200339 : BitVec 64).toNat + frameBytes.length ≤ 0x70000000 - 30032 ∨
      0x70000000 ≤ (0x200339 : BitVec 64).toNat := by rw [frLen]; decide
  have hretV : RetOutside sv verifyCodes := fun F hF =>
    retOutside sv rfl F (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hF))
  have hretB : RetOutside sb (Wrapper.Bool.code :: verifyCodes) := fun F hF =>
    retOutside sb rfl F ((List.mem_cons.mp hF).elim (fun h => h ▸ List.mem_cons_self)
      fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have hretC : RetOutside sc (Wrapper.Checked.code :: verifyCodes) := fun F hF =>
    retOutside sc rfl F (List.mem_cons_of_mem _ hF)
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, hV, hMc, hMs, hK, hU, hF, hH, hW, hT, hB, hC, ?_, ?_, ?_⟩
  · refine ⟨pkV, msgV, sigV, sv, hretV, stackOk sv sv_dmem sv_sp _ (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rcAddr]; exact rbuf sv sv_dmem sv_sp _ _ hrc hrcN hrcA
    · rw [oneAddr]; exact rbuf sv sv_dmem sv_sp _ _ hone honeN honeA
    · rw [frAddr]; exact rbuf sv sv_dmem sv_sp _ _ hfr hfrN hfrA
    · exact rbuf sv sv_dmem sv_sp _ _ hpkB (by rw [hpkL]; decide) (by rw [hpkL]; decide)
    · exact rbuf sv sv_dmem sv_sp _ _ hmsgB (by rw [hmsgL]; decide) (by rw [hmsgL]; decide)
    · exact rbuf sv sv_dmem sv_sp _ _ hsigB (by rw [hsigL]; decide) (by rw [hsigL]; decide)
  · refine ⟨pkV, msgV, sigV, sb, hretB, stackOk sb sb_dmem sb_sp _ (Nat.le_refl _), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rcAddr]; exact wbuf sb sb_dmem sb_sp _ _ hrc hrcN hrcA
    · rw [oneAddr]; exact wbuf sb sb_dmem sb_sp _ _ hone honeN honeA
    · rw [frAddr]; exact wbuf sb sb_dmem sb_sp _ _ hfr hfrN hfrA
    · exact wbuf sb sb_dmem sb_sp _ _ hpkB (by rw [hpkL]; decide) (by rw [hpkL]; decide)
    · exact wbuf sb sb_dmem sb_sp _ _ hmsgB (by rw [hmsgL]; decide) (by rw [hmsgL]; decide)
    · exact wbuf sb sb_dmem sb_sp _ _ hsigB (by rw [hsigL]; decide) (by rw [hsigL]; decide)
  · refine ⟨pkV, msgV, sigV, sc, hretC, by decide, stackOk sc sc_dmem sc_sp _ (Nat.le_refl _), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rcAddr]; exact wbuf sc sc_dmem sc_sp _ _ hrc hrcN hrcA
    · rw [oneAddr]; exact wbuf sc sc_dmem sc_sp _ _ hone honeN honeA
    · rw [frAddr]; exact wbuf sc sc_dmem sc_sp _ _ hfr hfrN hfrA
    · exact wbuf sc sc_dmem sc_sp _ _ hpkB (by rw [hpkL]; decide) (by rw [hpkL]; decide)
    · exact wbuf sc sc_dmem sc_sp _ _ hmsgB (by rw [hmsgL]; decide) (by rw [hmsgL]; decide)
    · exact wbuf sc sc_dmem sc_sp _ _ hsigB (by rw [hsigL]; decide) (by rw [hsigL]; decide)

end SphincsAsm.Witness.Arm

end

/-- info: 'SphincsAsm.Witness.Arm.hypotheses_hold_together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.Witness.Arm.hypotheses_hold_together
