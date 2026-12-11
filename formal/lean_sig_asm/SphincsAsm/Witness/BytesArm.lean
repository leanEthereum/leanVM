module

public import SphincsAsm.Witness.BytesArm.F0
public import SphincsAsm.Witness.BytesArm.F1
public import SphincsAsm.Witness.BytesArm.F2
public import SphincsAsm.Witness.BytesArm.F3
public import SphincsAsm.Witness.BytesArm.F4
public import SphincsAsm.Witness.BytesArm.F5
public import SphincsAsm.Witness.BytesArm.F6
public import SphincsAsm.Witness.BytesArm.F7
public import SphincsAsm.Witness.BytesArm.F8
public import SphincsAsm.Witness.Mem

/-!
# Non-vacuity witness for the byte-machine statement of AArch64 `sphincs_verify`

`lay` (`SphincsAsm.Witness.BytesArm.Layout`) is the layout of a static AArch64 link of
`sphincs_verify` (the pinned `rustc/asm/signatures-aarch64.s`, assembled and linked with `rust-lld
--no-relax` as `run/empirical-check.sh` does; `run/bytes_arm_witness.py` wrote the files `Layout`,
`Elf` and `F0` to `F8` from it). The linked file is not in the repository: its bytes are `elfBytes`
(`BytesArm.Elf`), and its hash is in `run/enc_objdump_arm.report.txt`. The bytes outside the loaded
segments depend on the versions of `clang` and `rust-lld`, so the same steps on another machine may
give another file; `run/empirical-check.sh` runs the checks of this witness, compiled, on the link
it makes (`run-bytes-arm`). This file is written by hand, and the three table addresses in it are
those of `lay`. `code` is the code memory that holds the bytes of that file's nine functions
at their addresses. `loaded` shows that `code` is loaded in the sense of `ByteMachine.Loaded`: the
Lean kernel runs `matchArmProgram`'s checks on every instruction of the file (in chunks, files
`F0` to `F8`). `hypotheses_hold_together` adds a concrete entry state that meets every hypothesis of
`VerifyConfinedBytesOn code`, so neither `ByteMachine.run_of_loaded` nor `LoadedVerifyConfined` is
vacuous on this file, and `verifyConfinedBytesOn` is the contract on it.
-/

public section

namespace SphincsAsm.Witness.BytesArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcArm.ByteMachine
open NativeRustc.Binary.Arm
open SphincsAsm.Statement SphincsAsm.Statement.Arm SphincsAsm.Statement.BinaryArm SphincsAsm.Witness
open SphincsAsm.Statement.BytesArm

/-- The code memory that holds each byte array of `segs` at its address and nothing elsewhere; an
earlier array wins where two overlap. -/
def segMem : List (Nat × ByteArray) → CodeMem
  | [] => fun _ => none
  | (v, b) :: r => fun a =>
    if h : v ≤ a ∧ a - v < b.size then some (b.get (a - v) h.2) else segMem r a

private theorem holds_head (v : Nat) (b : ByteArray) (r : List (Nat × ByteArray)) :
    Holds (segMem ((v, b) :: r)) v b := by
  intro i h
  simp only [segMem, Nat.add_sub_cancel_left]
  split
  · rfl
  · rename_i hn
    exact absurd ⟨by omega, h⟩ hn

private theorem holds_tail {v v' : Nat} {b b' : ByteArray} {r : List (Nat × ByteArray)}
    (h : Holds (segMem r) v' b') (hd : v' + b'.size ≤ v ∨ v + b.size ≤ v') :
    Holds (segMem ((v, b) :: r)) v' b' := by
  intro i hi
  have hc : ¬ (v ≤ v' + i ∧ v' + i - v < b.size) := by omega
  simp only [segMem]
  split
  · rename_i hp
    exact absurd hp hc
  · exact h i hi

/-- The code memory of the file: the bytes of the nine functions at their addresses. -/
def code : CodeMem :=
  segMem [(verifyAddr, verifyBytes), (memcpyAddr, memcpyBytes), (memsetAddr, memsetBytes), (keccakFAddr, keccakFBytes), (updateAddr, updateBytes), (finalizeAddr, finalizeBytes), (hashAddr, hashBytes), (wotsAddr, wotsBytes), (treeAddr, treeBytes)]

theorem verify_holds : Holds code verifyAddr verifyBytes :=
  holds_head _ _ _

theorem memcpy_holds : Holds code memcpyAddr memcpyBytes :=
  holds_tail (holds_head _ _ _)
    (by rw [memcpy_size, verify_size]; decide)

theorem memset_holds : Holds code memsetAddr memsetBytes :=
  holds_tail (holds_tail (holds_head _ _ _)
    (by rw [memset_size, memcpy_size]; decide))
    (by rw [memset_size, verify_size]; decide)

theorem keccakF_holds : Holds code keccakFAddr keccakFBytes :=
  holds_tail (holds_tail (holds_tail (holds_head _ _ _)
    (by rw [keccakF_size, memset_size]; decide))
    (by rw [keccakF_size, memcpy_size]; decide))
    (by rw [keccakF_size, verify_size]; decide)

theorem update_holds : Holds code updateAddr updateBytes :=
  holds_tail (holds_tail (holds_tail (holds_tail (holds_head _ _ _)
    (by rw [update_size, keccakF_size]; decide))
    (by rw [update_size, memset_size]; decide))
    (by rw [update_size, memcpy_size]; decide))
    (by rw [update_size, verify_size]; decide)

theorem finalize_holds : Holds code finalizeAddr finalizeBytes :=
  holds_tail (holds_tail (holds_tail (holds_tail (holds_tail (holds_head _ _ _)
    (by rw [finalize_size, update_size]; decide))
    (by rw [finalize_size, keccakF_size]; decide))
    (by rw [finalize_size, memset_size]; decide))
    (by rw [finalize_size, memcpy_size]; decide))
    (by rw [finalize_size, verify_size]; decide)

theorem hash_holds : Holds code hashAddr hashBytes :=
  holds_tail (holds_tail (holds_tail (holds_tail (holds_tail (holds_tail (holds_head _ _ _)
    (by rw [hash_size, finalize_size]; decide))
    (by rw [hash_size, update_size]; decide))
    (by rw [hash_size, keccakF_size]; decide))
    (by rw [hash_size, memset_size]; decide))
    (by rw [hash_size, memcpy_size]; decide))
    (by rw [hash_size, verify_size]; decide)

theorem wots_holds : Holds code wotsAddr wotsBytes :=
  holds_tail (holds_tail (holds_tail (holds_tail (holds_tail (holds_tail (holds_tail (holds_head _ _ _)
    (by rw [wots_size, hash_size]; decide))
    (by rw [wots_size, finalize_size]; decide))
    (by rw [wots_size, update_size]; decide))
    (by rw [wots_size, keccakF_size]; decide))
    (by rw [wots_size, memset_size]; decide))
    (by rw [wots_size, memcpy_size]; decide))
    (by rw [wots_size, verify_size]; decide)

theorem tree_holds : Holds code treeAddr treeBytes :=
  holds_tail (holds_tail (holds_tail (holds_tail (holds_tail (holds_tail (holds_tail (holds_tail (holds_head _ _ _)
    (by rw [tree_size, wots_size]; decide))
    (by rw [tree_size, hash_size]; decide))
    (by rw [tree_size, finalize_size]; decide))
    (by rw [tree_size, update_size]; decide))
    (by rw [tree_size, keccakF_size]; decide))
    (by rw [tree_size, memset_size]; decide))
    (by rw [tree_size, memcpy_size]; decide))
    (by rw [tree_size, verify_size]; decide)

private theorem placed_eq : lay.placedFns closedSpec =
    [(verifyAddr, Sphincs.SphincsVerify.code),
     (memcpyAddr, Common.Memcpy.code),
     (memsetAddr, Common.Memset.code),
     (keccakFAddr, Common.KeccakF.code),
     (updateAddr, Common.Update.code),
     (finalizeAddr, Common.Finalize.code),
     (hashAddr, Common.Hash.code),
     (wotsAddr, Sphincs.WotsLeaf.code),
     (treeAddr, Sphincs.TreeFold.code)] := by
  rfl

/-- **The file's code is loaded**: `code` holds, at the address `lay` gives each of the nine
functions, bytes that `matchArmProgram` accepts for it under the label table of `lay`. -/
theorem loaded : Loaded code (tableLookup (lay.labelTable closedSpec)) (lay.placedFns closedSpec) := by
  rw [placed_eq]
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨verifyBytes, verify_holds, verify_ok⟩
  · exact ⟨memcpyBytes, memcpy_holds, memcpy_ok⟩
  · exact ⟨memsetBytes, memset_holds, memset_ok⟩
  · exact ⟨keccakFBytes, keccakF_holds, keccakF_ok⟩
  · exact ⟨updateBytes, update_holds, update_ok⟩
  · exact ⟨finalizeBytes, finalize_holds, finalize_ok⟩
  · exact ⟨hashBytes, hash_holds, hash_ok⟩
  · exact ⟨wotsBytes, wots_holds, wots_ok⟩
  · exact ⟨treeBytes, tree_holds, tree_ok⟩

/-- The host of `LoadedVerifyConfined` at `lay`. -/
instance host : NativeRustcArm.Host := mkArmHost closedSpec lay lay_structuralOk

private theorem rcAddr : roundConstsAddr = (0x200248 : BitVec 64) :=
  (congrArg Int64.toBitVec ((ArmElfLayout.structuralOk_layout closedSpec lay lay_structuralOk).2 0 (by decide))).trans
    (by decide)

private theorem oneAddr : oneByteAddr = (0x200363 : BitVec 64) :=
  (congrArg Int64.toBitVec ((ArmElfLayout.structuralOk_layout closedSpec lay lay_structuralOk).2 1 (by decide))).trans
    (by decide)

private theorem frAddr : frameAddr = (0x200339 : BitVec 64) :=
  (congrArg Int64.toBitVec ((ArmElfLayout.structuralOk_layout closedSpec lay lay_structuralOk).2 2 (by decide))).trans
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
/-- A state with the return address `retEnd` meets `RetOutside` for the nine functions, each of
which ends in an instruction. -/
private theorem retOutside (s : MachineData) (h : s.regs.X30 = retEnd) :
    RetOutside s verifyCodes := by
  refine SphincsAsm.Arm.retOutside_of_end (retOf_ofInt _ s h) ?_
  simp only [verifyCodes, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- Entry state of `sphincs_verify`. -/
private def sv : MachineData :=
  { regs := { SP := sp, X0 := pk, X1 := msg, X2 := sig, X30 := retEnd },
    dmem := dm }

private theorem sv_dmem : sv.dmem = dm := by simp only [sv]
private theorem sv_sp : sv.regs.SP = sp := by simp only [sv]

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

set_option maxRecDepth 100000 in
private theorem rcLen : roundConstsBytes.length = 192 := by decide
private theorem oneLen : oneByteBytes.length = 1 := by decide
private theorem frLen : frameBytes.length = 42 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **The hypotheses of the byte-machine theorems hold together on a linked file.** For the layout
`lay` and the code memory `code` of a static AArch64 link of `sphincs_verify`: the layout passes the
structural checks, no PC-relative instruction of the nine functions has a literal operand, `code` is
loaded, and a concrete entry state meets every hypothesis of `VerifyConfinedBytesOn code` on the host
of `lay`. These are the hypotheses of `ByteMachine.run_of_loaded` and of `LoadedVerifyConfined`. -/
theorem hypotheses_hold_together :
    lay.structuralOk closedSpec = true ∧
    (∀ fn ∈ closedSpec.codeFns, symbolicTargets fn.2 = true) ∧
    Loaded code (tableLookup (lay.labelTable closedSpec)) (lay.placedFns closedSpec) ∧
    ∃ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
        (sigBytes : Vector UInt8 sigSize) (s : MachineData),
      RetOutside s verifyCodes ∧ StackOk s sphincsStackSize ∧
      ReadOnlyBuf s.dmem roundConstsAddr roundConstsBytes s sphincsStackSize ∧
      ReadOnlyBuf s.dmem oneByteAddr oneByteBytes s sphincsStackSize ∧
      ReadOnlyBuf s.dmem frameAddr frameBytes s sphincsStackSize ∧
      ReadOnlyBuf s.dmem s.regs.X0.toBitVec pkBytes.toList s sphincsStackSize ∧
      ReadOnlyBuf s.dmem s.regs.X1.toBitVec msgBytes.toList s sphincsStackSize ∧
      ReadOnlyBuf s.dmem s.regs.X2.toBitVec sigBytes.toList s sphincsStackSize := by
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
  refine ⟨lay_structuralOk, SphincsAsm.BytesArm.closedSpec_symbolic, loaded, pkV, msgV, sigV, sv,
    retOutside sv rfl, stackOk sv sv_dmem sv_sp _ (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rcAddr]; exact rbuf sv sv_dmem sv_sp _ _ hrc hrcN hrcA
  · rw [oneAddr]; exact rbuf sv sv_dmem sv_sp _ _ hone honeN honeA
  · rw [frAddr]; exact rbuf sv sv_dmem sv_sp _ _ hfr hfrN hfrA
  · exact rbuf sv sv_dmem sv_sp _ _ hpkB (by rw [hpkL]; decide) (by rw [hpkL]; decide)
  · exact rbuf sv sv_dmem sv_sp _ _ hmsgB (by rw [hmsgL]; decide) (by rw [hmsgL]; decide)
  · exact rbuf sv sv_dmem sv_sp _ _ hsigB (by rw [hsigL]; decide) (by rw [hsigL]; decide)

/-- **The contract of `sphincs_verify` on the bytes of the file**: every run of the byte machine
over `code` from the entry of `sphincs_verify` returns the verdict of `Sphincs.verifyWithKeccak`. -/
theorem verifyConfinedBytesOn : VerifyConfinedBytesOn code :=
  (SphincsAsm.BytesArm.loadedVerifyConfined lay lay_structuralOk code loaded).2.2.2.2

end SphincsAsm.Witness.BytesArm

end

/-- info: 'SphincsAsm.Witness.BytesArm.hypotheses_hold_together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.Witness.BytesArm.hypotheses_hold_together

/-- info: 'SphincsAsm.Witness.BytesArm.verifyConfinedBytesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsAsm.Witness.BytesArm.verifyConfinedBytesOn
