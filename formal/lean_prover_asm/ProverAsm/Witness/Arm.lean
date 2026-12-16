module

public import ProverAsm.Transcript.Arm
public import Elf.Arm.BinaryBridge
public import XmssAsm.Arm
public import XmssAsm.Witness.Mem

/-!
# Non-vacuity witness for the AArch64 statements of the prover's transcript

`host` is the `Host` that `mkArmHost` builds from `spec`, the four entry points with `keccak_f`,
`memcpy` and the round constants, at `lay`. `lay` is no linked file's layout: it gives each
function an address of its own, which is all the statements read of a host (`Placed` and the round
constants' address).
`new_hypotheses_hold_together`, `observe_hypotheses_hold_together`,
`sample_hypotheses_hold_together` and `absorb_nonce_hypotheses_hold_together` show that on this one
host the programs of each entry point are placed and a concrete entry state meets its hypotheses
(`NewHyps`, `ObserveHyps`, `SampleHyps`, `AbsorbNonceHyps`), so no statement of
`ProverAsm.Statement.Transcript.Arm` is vacuous there. The state the last three start from is a
state of the sponge `transcript_new` leaves.
`theorems_apply` applies every field of `ProverAsm.Transcript.Arm.theorems_hold` to those hypotheses.
-/

public section

namespace ProverAsm.Witness.Arm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge NativeRustcProverArm
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash
open ProverAsm.Statement.Transcript ProverAsm.Statement.Transcript.Arm XmssAsm.Witness
open NativeProver.Transcript (length_digestBytes)
open NativeRustcProverArm.Transcript (roundConstsSize_eq)

/-- The four entry points, the functions they call and the round constants. -/
def spec : ArmElfSpec where
  codeFns :=
    [ (Transcript.New.entryLabel, Transcript.New.code),
      (Transcript.Observe.entryLabel, Transcript.Observe.code),
      (Transcript.Sample.entryLabel, Transcript.Sample.code),
      (Transcript.AbsorbNonce.entryLabel, Transcript.AbsorbNonce.code),
      (Common.KeccakF.entryLabel, Common.KeccakF.code),
      (Common.Memcpy.entryLabel, Common.Memcpy.code) ]
  rodataSecs := [ (NativeRustcArm.roundConstantsLabel, roundConstsBytes) ]
  hiddenSyms := []

/-- A layout of `spec`: the functions at multiples of `0x10000`, the round constants at
`0x1000`. -/
def lay : ArmElfLayout where
  codeAddrs := [0x10000, 0x20000, 0x30000, 0x40000, 0x50000, 0x60000]
  rodataAddrs := [0x1000]

/-- The layout passes the structural checks of `mkArmHost`. -/
theorem lay_structuralOk : lay.structuralOk spec = true := by decide +kernel

/-- The host of `spec` at `lay`. -/
instance host : NativeRustcArm.Host := mkArmHost spec lay lay_structuralOk

private theorem rcAddr : roundConstsAddr = (0x1000 : BitVec 64) :=
  (congrArg Int64.toBitVec ((ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).2 0 (by decide))).trans
    (by decide)

private def sp : UInt64 := 0x70000000
private def fs : UInt64 := 0x10000000
private def ivA : UInt64 := 0x10001000
private def inputA : UInt64 := 0x10002000
private def scalarA : UInt64 := 0x10003000
private def outA : UInt64 := 0x10004000
private def ivV : Digest256 := Vector.replicate 4 0
private def inputV : Digest256 := Vector.replicate 4 0
private def scalarV : E := 0
private def nonceV : UInt64 := 7

/-- The sponge `transcript_new` leaves on `ivV` and `inputV`. -/
private def sponge : Sponge := seeded ivV inputV

/-- A state of `sponge`, its spare bytes zero. -/
private def stateV : List UInt8 :=
  groundBytes sponge.ground (List.replicate scalarSize 0) ++ lanesBytes (duplexInput sponge) ++
    wordBytes sponge.pending.length.toUInt64

private theorem stateV_stateBytes : StateBytes stateV sponge :=
  ⟨Nat.zero_le _, List.replicate scalarSize 0, List.length_replicate, rfl⟩

private theorem length_stateV : stateV.length = 240 :=
  NativeProver.Transcript.length_stateBytes stateV_stateBytes

/-- The entry memory: the stack of `transcript_new` (zero) below `sp`, the round constants at
their address in `lay`, a state of `sponge`, zero digests, a zero scalar and three zero words to
write a challenge to. -/
private def d1 : DataMem := storeBytes {} (sp.toBitVec - BitVec.ofNat 64 newStackSize) (List.replicate newStackSize 0)
private def d2 : DataMem := storeBytes d1 (0x1000 : BitVec 64) roundConstsBytes
private def d3 : DataMem := storeBytes d2 fs.toBitVec stateV
private def d4 : DataMem := storeBytes d3 ivA.toBitVec (digestBytes ivV)
private def d5 : DataMem := storeBytes d4 inputA.toBitVec (digestBytes inputV)
private def d6 : DataMem := storeBytes d5 scalarA.toBitVec scalarV.toBytes
private def dm : DataMem := storeBytes d6 outA.toBitVec (List.replicate scalarSize 0)

/-- A return address after the program's last directive, outside the code of every function. -/
private def retEnd : UInt64 :=
  UInt64.ofBitVec (BitVec.ofInt 64 (NativeRustcArm.Host.addrOf NativeRustcArm.Host.prog.length).toInt)

-- Unfolding the six functions' programs to their last directive needs the deeper recursion.
set_option maxRecDepth 100000 in
/-- A state with the return address `retEnd` meets `RetOutside` for the four entry points,
`keccak_f` and `memcpy`, each of which ends in an instruction. -/
private theorem retOutside (s : MachineData) (h : s.regs.X30 = retEnd) :
    RetOutside s [Transcript.New.code, Transcript.Observe.code, Transcript.Sample.code,
      Transcript.AbsorbNonce.code, Common.KeccakF.code, Common.Memcpy.code] := by
  refine XmssAsm.Arm.retOutside_of_end (retOf_ofInt _ s h) ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- Entry state of `transcript_new`. -/
private def sn : MachineData :=
  { regs := { SP := sp, X0 := fs, X1 := ivA, X2 := inputA, X30 := retEnd }, dmem := dm }
/-- Entry state of `transcript_observe`. -/
private def so : MachineData := { regs := { SP := sp, X0 := fs, X1 := scalarA, X30 := retEnd }, dmem := dm }
/-- Entry state of `transcript_sample`. -/
private def ss : MachineData := { regs := { SP := sp, X0 := fs, X1 := outA, X30 := retEnd }, dmem := dm }
/-- Entry state of `transcript_absorb_nonce`. -/
private def sa : MachineData := { regs := { SP := sp, X0 := fs, X1 := nonceV, X30 := retEnd }, dmem := dm }

private theorem rcLen : roundConstsBytes.length = 192 := roundConstsSize_eq

private theorem bytes :
    HoldsAt dm (sp.toBitVec - BitVec.ofNat 64 newStackSize) (List.replicate newStackSize 0) ∧
    HoldsAt dm (0x1000 : BitVec 64) roundConstsBytes ∧
    HoldsAt dm fs.toBitVec stateV ∧
    HoldsAt dm ivA.toBitVec (digestBytes ivV) ∧ HoldsAt dm inputA.toBitVec (digestBytes inputV) ∧
    HoldsAt dm scalarA.toBitVec scalarV.toBytes ∧ HoldsAt dm outA.toBitVec (List.replicate scalarSize 0) := by
  have hrcLen := rcLen
  have hstateL := length_stateV
  have hivL : (digestBytes ivV).length = 32 := length_digestBytes ivV
  have hinputL : (digestBytes inputV).length = 32 := length_digestBytes inputV
  have hscalarL : scalarV.toBytes.length = 24 := NativeProver.Transcript.length_toBytes scalarV
  have houtL : (List.replicate scalarSize (0 : UInt8)).length = 24 := List.length_replicate
  have hz : (List.replicate newStackSize (0 : UInt8)).length = 528 := List.length_replicate
  have hstk : (sp.toBitVec - BitVec.ofNat 64 newStackSize).toNat = 0x70000000 - 528 := by decide
  have hfs : fs.toBitVec.toNat = 0x10000000 := rfl
  have hiv : ivA.toBitVec.toNat = 0x10001000 := rfl
  have hinput : inputA.toBitVec.toNat = 0x10002000 := rfl
  have hscalar : scalarA.toBitVec.toNat = 0x10003000 := rfl
  have hout : outA.toBitVec.toNat = 0x10004000 := rfl
  have a1 : (0x1000 : BitVec 64).toNat = 0x1000 := rfl
  -- Each fact: written by one store, kept by every later store to a disjoint range.
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · iterate 6 refine holdsAt_storeBytes_other ?_ (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes _ _ _ (by omega)
  · iterate 5 refine holdsAt_storeBytes_other ?_ (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes _ _ _ (by omega)
  · iterate 4 refine holdsAt_storeBytes_other ?_ (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes _ _ _ (by omega)
  · iterate 3 refine holdsAt_storeBytes_other ?_ (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes _ _ _ (by omega)
  · iterate 2 refine holdsAt_storeBytes_other ?_ (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes _ _ _ (by omega)
  · iterate 1 refine holdsAt_storeBytes_other ?_ (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes _ _ _ (by omega)
  · exact holdsAt_storeBytes _ _ _ (by omega)

private theorem hspv : sp.toBitVec = (0x70000000 : BitVec 64) := rfl

/-- The first `n` bytes of a buffer the memory holds are data memory. -/
private theorem mapped {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : HoldsAt d a bs) {n : Nat}
    (hn : n ≤ bs.length) : Mapped d a n :=
  fun i hi => by rw [h i (Nat.lt_of_lt_of_le hi hn)]; rfl

/-- `sp` is 16-byte aligned and the `n` bytes below it are data memory, for every `n` up to the
stack of `transcript_new`. -/
private theorem stackOk (s : MachineData) (hd : s.dmem = dm) (hr : s.regs.SP = sp) (n : Nat)
    (hn : n ≤ newStackSize) : StackOk s n := by
  obtain ⟨hlowB, -⟩ := bytes
  have hn' : n ≤ 528 := hn
  refine ⟨by rw [hr]; decide, by rw [hr]; change n ≤ 0x70000000; omega, fun i hi => ?_⟩
  rw [hr, hd]
  have hk : newStackSize - n + i < (List.replicate newStackSize (0 : UInt8)).length := by
    rw [List.length_replicate]; omega
  have heq : sp.toBitVec - BitVec.ofNat 64 n + BitVec.ofNat 64 i =
      (sp.toBitVec - BitVec.ofNat 64 newStackSize) + BitVec.ofNat 64 (newStackSize - n + i) := by
    rw [hspv, show newStackSize = 528 from rfl]; bv_omega
  rw [heq, hlowB _ hk]; rfl

/-- A range below the stack of `transcript_new` or from `sp` up is apart from the `n` bytes below
`sp`. -/
private theorem apart (s : MachineData) (hr : s.regs.SP = sp) (a : BitVec 64) (len n : Nat)
    (hn : n ≤ newStackSize)
    (hap : a.toNat + len ≤ 0x70000000 - 528 ∨ 0x70000000 ≤ a.toNat) :
    Apart a len (stackBottom s n) n := by
  have hn' : n ≤ 528 := hn
  have h : (sp.toBitVec - BitVec.ofNat 64 n).toNat = 0x70000000 - n := by
    rw [hspv]; bv_omega
  unfold stackBottom; rw [hr]; unfold Apart; rw [h]; omega

/-- The stack, the return address and the round constants of a call from the entry memory that
runs functions of `host`. -/
private theorem callHyps (s : MachineData) (hd : s.dmem = dm) (hr : s.regs.SP = sp)
    (hret : s.regs.X30 = retEnd) (Fs : List (List Directive))
    (hFs : ∀ F ∈ Fs, F ∈ [Transcript.New.code, Transcript.Observe.code, Transcript.Sample.code,
      Transcript.AbsorbNonce.code, Common.KeccakF.code, Common.Memcpy.code])
    (n : Nat) (hn : n ≤ newStackSize) : CallHyps s Fs n := by
  obtain ⟨-, hrc, -⟩ := bytes
  refine ⟨fun F hF => retOutside s hret F (hFs F hF), stackOk s hd hr n hn, ?_⟩
  rw [rcAddr]
  exact ⟨by rw [hd]; exact hrc, by unfold NoWrap; rw [rcLen]; decide, apart s hr _ _ n hn (by rw [rcLen]; decide)⟩

/-- The state at `fs` is writable in a call from the entry memory. -/
private theorem stateBuf (s : MachineData) (hd : s.dmem = dm) (hr : s.regs.SP = sp) (n : Nat)
    (hn : n ≤ newStackSize) : WritableBuf s n fs.toBitVec stateSize := by
  obtain ⟨-, -, hst, -⟩ := bytes
  refine ⟨by rw [hd]; exact mapped hst (Nat.le_of_eq length_stateV.symm), by unfold NoWrap; decide,
    apart s hr _ _ n hn (by decide), ?_⟩
  rw [rcAddr]; unfold Apart; rw [show roundConstsSize = 192 from rcLen]; decide

/-- The state at `fs` is a state of `sponge`. -/
private theorem stateAt : StateAt dm fs.toBitVec sponge :=
  ⟨stateV, stateV_stateBytes, bytes.2.2.1⟩

/-- A buffer of the entry memory below the stack is read-only in a call from it. -/
private theorem readOnlyBuf (s : MachineData) (hd : s.dmem = dm) (hr : s.regs.SP = sp) (n : Nat)
    (hn : n ≤ newStackSize) (a : BitVec 64) (bs : List UInt8) (hb : HoldsAt dm a bs)
    (hap : a.toNat + bs.length ≤ 0x70000000 - 528) : ReadOnlyBuf s n a bs :=
  ⟨by rw [hd]; exact hb, by unfold NoWrap; omega, apart s hr a bs.length n hn (Or.inl hap)⟩

/-- **The hypotheses of `NewCorrect` and `NewConfined` hold together.** On `host` the programs of
`transcript_new` are placed, and an entry state meets `NewHyps`. -/
theorem new_hypotheses_hold_together :
    ∃ (kNew kKeccakF kMemcpy : Nat),
      Placed Transcript.New.code kNew ∧ Placed Common.KeccakF.code kKeccakF ∧
      Placed Common.Memcpy.code kMemcpy ∧
      ∃ (iv publicInput : Digest256) (s : MachineData), NewHyps iv publicInput s := by
  obtain ⟨_, hNew⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 0 (by decide)
  obtain ⟨_, hKeccakF⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 4 (by decide)
  obtain ⟨_, hMemcpy⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 5 (by decide)
  obtain ⟨-, -, -, hivB, hinputB, -⟩ := bytes
  exact ⟨_, _, _, hNew, hKeccakF, hMemcpy, ivV, inputV, sn,
    callHyps sn rfl rfl rfl _ (by simp) _ (Nat.le_refl _), stateBuf sn rfl rfl _ (Nat.le_refl _),
    readOnlyBuf sn rfl rfl _ (Nat.le_refl _) _ _ hivB (by rw [length_digestBytes]; decide),
    readOnlyBuf sn rfl rfl _ (Nat.le_refl _) _ _ hinputB (by rw [length_digestBytes]; decide),
    by unfold Apart; decide, by unfold Apart; decide⟩

/-- **The hypotheses of `ObserveCorrect` and `ObserveConfined` hold together.** On `host` the
programs of `transcript_observe` are placed, and an entry state meets `ObserveHyps`. -/
theorem observe_hypotheses_hold_together :
    ∃ (kObserve kKeccakF : Nat),
      Placed Transcript.Observe.code kObserve ∧ Placed Common.KeccakF.code kKeccakF ∧
      ∃ (sponge : Sponge) (x : E) (s : MachineData), ObserveHyps sponge x s := by
  obtain ⟨_, hObserve⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 1 (by decide)
  obtain ⟨_, hKeccakF⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 4 (by decide)
  exact ⟨_, _, hObserve, hKeccakF, sponge, scalarV, so,
    callHyps so rfl rfl rfl _ (by simp) _ (by decide), stateBuf so rfl rfl _ (by decide), stateAt, rfl,
    readOnlyBuf so rfl rfl _ (by decide) _ _ bytes.2.2.2.2.2.1 (by rw [NativeProver.Transcript.length_toBytes]; decide),
    by unfold Apart; decide⟩

/-- **The hypotheses of `SampleCorrect` and `SampleConfined` hold together.** On `host` the
programs of `transcript_sample` are placed, and an entry state meets `SampleHyps`. -/
theorem sample_hypotheses_hold_together :
    ∃ (kSample kKeccakF : Nat),
      Placed Transcript.Sample.code kSample ∧ Placed Common.KeccakF.code kKeccakF ∧
      ∃ (sponge : Sponge) (s : MachineData), SampleHyps sponge s := by
  obtain ⟨_, hSample⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 2 (by decide)
  obtain ⟨_, hKeccakF⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 4 (by decide)
  refine ⟨_, _, hSample, hKeccakF, sponge, ss,
    callHyps ss rfl rfl rfl _ (by simp) _ (by decide), stateBuf ss rfl rfl _ (by decide), stateAt,
    ⟨mapped bytes.2.2.2.2.2.2 (Nat.le_of_eq List.length_replicate.symm), by unfold NoWrap; decide,
      apart ss rfl _ _ _ (by decide) (by decide), ?_⟩,
    by unfold Apart; decide⟩
  rw [rcAddr]; unfold Apart; rw [show roundConstsSize = 192 from rcLen]; decide

/-- **The hypotheses of `AbsorbNonceCorrect` and `AbsorbNonceConfined` hold together.** On `host`
the programs of `transcript_absorb_nonce` are placed, and an entry state meets
`AbsorbNonceHyps`. -/
theorem absorb_nonce_hypotheses_hold_together :
    ∃ (kAbsorbNonce kKeccakF : Nat),
      Placed Transcript.AbsorbNonce.code kAbsorbNonce ∧ Placed Common.KeccakF.code kKeccakF ∧
      ∃ (sponge : Sponge) (nonce : UInt64) (s : MachineData), AbsorbNonceHyps sponge nonce s := by
  obtain ⟨_, hAbsorbNonce⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 3 (by decide)
  obtain ⟨_, hKeccakF⟩ := (ArmElfLayout.structuralOk_layout spec lay lay_structuralOk).1 4 (by decide)
  exact ⟨_, _, hAbsorbNonce, hKeccakF, sponge, nonceV, sa,
    callHyps sa rfl rfl rfl _ (by simp) _ (by decide), stateBuf sa rfl rfl _ (by decide), stateAt, rfl, rfl⟩

/-- **Every end theorem applies on the host.** Each field of `ProverAsm.Transcript.Arm.theorems_hold`
applies to the entry states of `new_hypotheses_hold_together`, `observe_hypotheses_hold_together`,
`sample_hypotheses_hold_together` and `absorb_nonce_hypotheses_hold_together` and gives its
conclusion. -/
theorem theorems_apply : True := by
  obtain ⟨kN, kKn, kMc, hN, hKn, hMc, iv, publicInput, s1, a⟩ := new_hypotheses_hold_together
  obtain ⟨kO, kKo, hO, hKo, sponge2, x, s2, b⟩ := observe_hypotheses_hold_together
  obtain ⟨kS, kKs, hS, hKs, sponge3, s3, c⟩ := sample_hypotheses_hold_together
  obtain ⟨kA, kKa, hA, hKa, sponge4, nonce, s4, d⟩ := absorb_nonce_hypotheses_hold_together
  have t := _root_.ProverAsm.Transcript.Arm.theorems_hold
  have h1 := t.newCorrect hN hKn hMc iv publicInput s1 a
  have ⟨_, h2⟩ := t.newConfined hN hKn hMc iv publicInput s1 a
  have h3 := t.observeCorrect hO hKo sponge2 x s2 b
  have ⟨_, h4⟩ := t.observeConfined hO hKo sponge2 x s2 b
  have h5 := t.sampleCorrect hS hKs sponge3 s3 c
  have ⟨_, h6⟩ := t.sampleConfined hS hKs sponge3 s3 c
  have h7 := t.absorbNonceCorrect hA hKa sponge4 nonce s4 d
  have ⟨_, h8⟩ := t.absorbNonceConfined hA hKa sponge4 nonce s4 d
  trivial

end ProverAsm.Witness.Arm

end

/-- info: 'ProverAsm.Witness.Arm.new_hypotheses_hold_together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProverAsm.Witness.Arm.new_hypotheses_hold_together

/-- info: 'ProverAsm.Witness.Arm.observe_hypotheses_hold_together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProverAsm.Witness.Arm.observe_hypotheses_hold_together

/-- info: 'ProverAsm.Witness.Arm.sample_hypotheses_hold_together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProverAsm.Witness.Arm.sample_hypotheses_hold_together

/-- info: 'ProverAsm.Witness.Arm.absorb_nonce_hypotheses_hold_together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProverAsm.Witness.Arm.absorb_nonce_hypotheses_hold_together

/-- info: 'ProverAsm.Witness.Arm.theorems_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProverAsm.Witness.Arm.theorems_apply
