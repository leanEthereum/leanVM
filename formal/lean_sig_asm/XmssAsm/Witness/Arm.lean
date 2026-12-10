module

public import XmssAsm.Arm
public import XmssAsm.Witness.Mem

/-!
# Non-vacuity witness for the AArch64 linked-ELF statement of leanXMSS

`lay` is the layout that `checkLinkedElfArm` finds in the static AArch64 ELF that
`run/xmss-check.sh` links from the pinned assembly (`check-linked-elf-xmss-arm` prints it), and
`host` is the `Host` that `mkArmHost` builds from it, the host of `LinkedElfVerifyConfined .none`.
`hypotheses_hold_together` shows that on this one host the seven `Placed` hypotheses of
`VerifyCorrect` and its hypotheses on the entry state all hold for a concrete entry state, so the
theorem is not vacuous there.
-/

public section

namespace XmssAsm.Witness.Arm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge
open XmssAsm.Statement XmssAsm.Statement.Arm XmssAsm.Statement.BinaryArm XmssAsm.Witness

/-- The specification of `LinkedElfVerifyConfined .none`: `xmss_verify` and its callees, no wrapper. -/
abbrev spec : ArmElfSpec := xmssArmElfSpecFor .none

/-- The layout that `checkLinkedElfArm spec` finds in the static AArch64 ELF of the pinned
assembly. -/
def lay : ArmElfLayout where
  codeAddrs := [0x211e7c, 0x2106ac, 0x2106f8, 0x212f60, 0x2133dc, 0x213544, 0x2132f0]
  rodataAddrs := [0x200248, 0x200364]

/-- The layout passes the structural checks of `verifyArmElf`. -/
theorem lay_structuralOk : lay.structuralOk spec = true := by decide +kernel

/-- The host of `LinkedElfVerifyConfined .none` at `lay`. -/
instance host : NativeRustcArm.Host := mkArmHost spec lay lay_structuralOk

private theorem rcAddr : roundConstsAddr = (0x200248 : BitVec 64) :=
  (congrArg Int64.toBitVec ((ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).2 0 (by decide))).trans
    (by decide)

private theorem fcAddr : framedContextAddr = (0x200364 : BitVec 64) :=
  (congrArg Int64.toBitVec ((ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).2 1 (by decide))).trans
    (by decide)

private def sp : UInt64 := 0x70000000
private def pk : UInt64 := 0x10000000
private def msg : UInt64 := 0x10001000
private def sig : UInt64 := 0x10002000
private def pkV : Vector UInt8 pkSize := Vector.replicate pkSize 0
private def msgV : Vector UInt8 msgSize := Vector.replicate msgSize 0
private def sigV : Vector UInt8 sigSize := Vector.replicate sigSize 0

/-- The entry memory: the stack (zero) below `sp`, the two tables at their addresses in `lay`, and
zero inputs. -/
private def d1 : DataMem := storeBytes {} (sp.toBitVec - BitVec.ofNat 64 xmssStackSize) (List.replicate xmssStackSize 0)
private def d2 : DataMem := storeBytes d1 (0x200248 : BitVec 64) roundConstsBytes
private def d3 : DataMem := storeBytes d2 (0x200364 : BitVec 64) framedContextBytes
private def d4 : DataMem := storeBytes d3 pk.toBitVec pkV.toList
private def d5 : DataMem := storeBytes d4 msg.toBitVec msgV.toList
private def dm : DataMem := storeBytes d5 sig.toBitVec sigV.toList

/-- A return address after the program's last directive. -/
private def retEnd : UInt64 :=
  UInt64.ofBitVec (BitVec.ofInt 64 (NativeRustcArm.Host.addrOf NativeRustcArm.Host.prog.length).toInt)

/-- Entry state of `xmss_verify`: it returns to the address after the program's last directive. -/
private def sv : MachineData :=
  { regs := { SP := sp, X0 := pk, X1 := msg, X2 := sig, X30 := retEnd },
    dmem := dm }

private theorem sv_dmem : sv.dmem = dm := by simp only [sv]
private theorem sv_sp : sv.regs.SP = sp := by simp only [sv]

private theorem rcLen : roundConstsBytes.length = 192 := by decide +kernel
private theorem fcLen : framedContextBytes.length = 28 := by decide +kernel

private theorem bytes :
    HoldsAt dm (sp.toBitVec - BitVec.ofNat 64 xmssStackSize) (List.replicate xmssStackSize 0) ∧
    HoldsAt dm (0x200248 : BitVec 64) roundConstsBytes ∧
    HoldsAt dm (0x200364 : BitVec 64) framedContextBytes ∧
    HoldsAt dm pk.toBitVec pkV.toList ∧ HoldsAt dm msg.toBitVec msgV.toList ∧
    HoldsAt dm sig.toBitVec sigV.toList := by
  have hrcLen := rcLen
  have hfcLen := fcLen
  have hpkL : pkV.toList.length = 36 := by simp [pkV]
  have hmsgL : msgV.toList.length = 36 := by simp [msgV]
  have hsigL : sigV.toList.length = 1894 := by simp [sigV]
  have hz : (List.replicate xmssStackSize (0 : UInt8)).length = 5776 := List.length_replicate
  have hstk : (sp.toBitVec - BitVec.ofNat 64 xmssStackSize).toNat = 0x70000000 - 5776 := by decide
  have hpk : pk.toBitVec.toNat = 0x10000000 := rfl
  have hmsg : msg.toBitVec.toNat = 0x10001000 := rfl
  have hsig : sig.toBitVec.toNat = 0x10002000 := rfl
  have a1 : (0x200248 : BitVec 64).toNat = 0x200248 := rfl
  have a2 : (0x200364 : BitVec 64).toNat = 0x200364 := rfl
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

/-- `sp` is 16-byte aligned and the `xmssStackSize` bytes below it are data memory. -/
private theorem stackOk : StackOk sv xmssStackSize := by
  obtain ⟨hlowB, -⟩ := bytes
  refine ⟨by rw [sv_sp]; decide, by rw [sv_sp]; decide, fun i hi => ?_⟩
  rw [sv_sp, sv_dmem]
  have hk : i < (List.replicate xmssStackSize (0 : UInt8)).length := by
    rw [List.length_replicate]; exact hi
  rw [hlowB _ hk]; rfl

/-- A range below the stack or from `sp` up is apart from the stack. -/
private theorem apart (a : BitVec 64) (len : Nat)
    (hap : a.toNat + len ≤ 0x70000000 - 5776 ∨ 0x70000000 ≤ a.toNat) :
    Apart a len (stackBottom sv xmssStackSize) xmssStackSize := by
  have h : (sp.toBitVec - BitVec.ofNat 64 xmssStackSize).toNat = 0x70000000 - 5776 := by decide
  unfold stackBottom; rw [sv_sp]; unfold Apart; rw [h]; omega

/-- A buffer of the entry memory below the stack or from `sp` up is a read-only buffer for
`xmss_verify`. -/
private theorem rbuf (a : BitVec 64) (bs : List UInt8) (hb : HoldsAt dm a bs)
    (hno : a.toNat + bs.length ≤ 2 ^ 64)
    (hap : a.toNat + bs.length ≤ 0x70000000 - 5776 ∨ 0x70000000 ≤ a.toNat) :
    ReadOnlyBuf sv.dmem a bs sv xmssStackSize :=
  ⟨by rw [sv_dmem]; exact hb, hno, apart a bs.length hap⟩

/-- The address after the program's last directive is not the address of a directive of a placed
function that ends in an instruction. -/
private theorem addrOf_end_ne {F : List Directive} {k j : Nat} {i : Instr} (hF : Placed F k)
    (hj : j < F.length) (hi : F.getLast? = some (.instr i)) :
    NativeRustcArm.Host.addrOf NativeRustcArm.Host.prog.length ≠ NativeRustcArm.Host.addrOf (k + j) := by
  intro heq
  obtain ⟨⟨t, ht⟩, _⟩ := hF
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

private theorem codeLen : 0 < Xmss.XmssVerify.code.length := by decide +kernel

/-- `xmss_verify`'s code starts at its entry label. -/
private theorem codeHead : Xmss.XmssVerify.code[0]'codeLen = .label Xmss.XmssVerify.entryLabel := by
  decide +kernel

/-- `xmss_verify`'s code ends in an instruction, the call of `slice_index_fail`. -/
private theorem codeLast : Xmss.XmssVerify.code.getLast? =
    some (.instr { operation_size := .W64, operation := .BL (.label Xmss.Symbols.trap1Label) }) := by
  decide +kernel

/-- **The hypotheses of the AArch64 theorem hold together on a host from a linked ELF.** On `host`,
built by `mkArmHost` from the layout of the static ELF of the pinned assembly, `xmss_verify` and
its six callees are placed, and a concrete entry state meets every hypothesis of `VerifyCorrect`. -/
theorem hypotheses_hold_together :
    ∃ (kV kMc kMs kK kU kF kH : Nat),
      Placed Xmss.XmssVerify.code kV ∧ Placed Common.Memcpy.code kMc ∧
      Placed Common.Memset.code kMs ∧ Placed Common.KeccakF.code kK ∧
      Placed Common.Update.code kU ∧ Placed Common.Finalize.code kF ∧
      Placed Common.Hash.code kH ∧
      (∃ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
          (sigBytes : Vector UInt8 sigSize) (s : MachineData),
        retOf s ≠ label Xmss.XmssVerify.entryLabel ∧ StackOk s xmssStackSize ∧
        ReadOnlyBuf s.dmem roundConstsAddr roundConstsBytes s xmssStackSize ∧
        ReadOnlyBuf s.dmem framedContextAddr framedContextBytes s xmssStackSize ∧
        ReadOnlyBuf s.dmem s.regs.X0.toBitVec pkBytes.toList s xmssStackSize ∧
        ReadOnlyBuf s.dmem s.regs.X1.toBitVec msgBytes.toList s xmssStackSize ∧
        ReadOnlyBuf s.dmem s.regs.X2.toBitVec sigBytes.toList s xmssStackSize) := by
  obtain ⟨_, hV⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 0 (by decide)
  obtain ⟨_, hMc⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 1 (by decide)
  obtain ⟨_, hMs⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 2 (by decide)
  obtain ⟨_, hK⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 3 (by decide)
  obtain ⟨_, hU⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 4 (by decide)
  obtain ⟨_, hF⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 5 (by decide)
  obtain ⟨_, hH⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 6 (by decide)
  obtain ⟨-, hrc, hfc, hpkB, hmsgB, hsigB⟩ := bytes
  have hpkL : pkV.toList.length = 36 := by simp [pkV]
  have hmsgL : msgV.toList.length = 36 := by simp [msgV]
  have hsigL : sigV.toList.length = 1894 := by simp [sigV]
  have hret : retOf sv ≠ label Xmss.XmssVerify.entryLabel := by
    have hV' : Placed Xmss.XmssVerify.code _ := hV
    have h0 := hV'.2 0 codeLen
    rw [codeHead] at h0
    rw [label_eq_addrOf h0, retOf_ofInt _ sv rfl]
    exact addrOf_end_ne hV' codeLen codeLast
  refine ⟨_, _, _, _, _, _, _, hV, hMc, hMs, hK, hU, hF, hH, pkV, msgV, sigV, sv, hret, stackOk,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [rcAddr]; exact rbuf _ _ hrc (by rw [rcLen]; decide) (by rw [rcLen]; decide)
  · rw [fcAddr]; exact rbuf _ _ hfc (by rw [fcLen]; decide) (by rw [fcLen]; decide)
  · exact rbuf _ _ hpkB (by rw [hpkL]; decide) (by rw [hpkL]; decide)
  · exact rbuf _ _ hmsgB (by rw [hmsgL]; decide) (by rw [hmsgL]; decide)
  · exact rbuf _ _ hsigB (by rw [hsigL]; decide) (by rw [hsigL]; decide)

end XmssAsm.Witness.Arm

end

/-- info: 'XmssAsm.Witness.Arm.hypotheses_hold_together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.Witness.Arm.hypotheses_hold_together
