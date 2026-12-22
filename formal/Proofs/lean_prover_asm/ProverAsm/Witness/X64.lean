module

public import ProverAsm.Transcript.X64
public import Bridge.Elf.X64.BinaryBridge
public import XmssAsm.Witness.Mem

/-!
# Non-vacuity witness for the x86-64 statements of the prover's transcript

`host` is the `Host` that `mkX64Host` builds from `spec`, the four entry points with `keccak_f`,
`memcpy`, `memset` and the round constants, at `lay`. `lay` is no linked file's layout: it gives
every instruction `instrBytes` bytes and each function an address of its own, which is all the
statements read of a host (`Placed`, the round constants' address and the GOT slots').
`new_hypotheses_hold_together`, `observe_hypotheses_hold_together`,
`sample_hypotheses_hold_together` and `absorb_nonce_hypotheses_hold_together` show that on this one
host the programs of each entry point are placed and a concrete entry state meets its hypotheses
(`NewHyps`, `ObserveHyps`, `SampleHyps`, `AbsorbNonceHyps`), so no statement of
`ProverAsm.Statement.Transcript.X64` is vacuous there. The state the last three start from is a
state of the sponge `transcript_new` leaves. `theorems_apply` applies every field of
`ProverAsm.Transcript.X64.theorems_hold` to these entry states.
-/

public section

namespace ProverAsm.Witness.X64

open NativeRustc NativeRustcX64 NativeRustcX64.BinaryBridge NativeRustcProverX64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash
open ProverAsm.Statement.Transcript ProverAsm.Statement.Transcript.X64 XmssAsm.Witness

/-- The four entry points, the functions they call, the round constants and the GOT slots of
`transcript_new`. -/
def spec : X64ElfSpec where
  codeFns :=
    [ (Transcript.New.entryLabel, Transcript.New.code),
      (Transcript.Observe.entryLabel, Transcript.Observe.code),
      (Transcript.Sample.entryLabel, Transcript.Sample.code),
      (Transcript.AbsorbNonce.entryLabel, Transcript.AbsorbNonce.code),
      (Common.KeccakF.entryLabel, Common.KeccakF.code),
      (Common.Memcpy.entryLabel, Common.Memcpy.code),
      (Common.Memset.entryLabel, Common.Memset.code) ]
  rodataSecs := [ (NativeRustcX64.roundConstantsLabel, roundConstsBytes) ]
  gotSyms := [ Common.Memset.entryLabel, Common.Memcpy.entryLabel ]
  hiddenSyms := []

/-- Byte length `lay` gives every instruction. -/
abbrev instrBytes : Nat := 4

/-- A layout of `spec`: every instruction, alignment and no-op `instrBytes` bytes (`sizedByLayout`),
the functions at multiples of `0x10000`, the round constants at `0x1000`, the GOT slots at `0x80000` and `0x80008`. -/
def lay : X64ElfLayout where
  codeAddrs := [0x10000, 0x20000, 0x30000, 0x40000, 0x50000, 0x60000, 0x70000]
  instrSizes := spec.codeFns.map fun f ↦ (f.2.filter ElfWitness.sizedByLayout).map fun _ ↦ instrBytes
  rodataAddrs := [0x1000]
  gotAddrs := [("memset", 0x80000), ("memcpy", 0x80008)]

/-- The layout passes the structural checks of `mkX64Host`. -/
theorem lay_structuralOk : lay.structuralOk spec = true := by decide +kernel

/-- The host of `spec` at `lay`. -/
instance host : Host := mkX64Host spec lay lay_structuralOk

private theorem rcAddr : roundConstsAddr = (0x1000 : BitVec 64) :=
  (congrArg Int64.toBitVec ((X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.1 0 (by decide))).trans (by decide)

private theorem gotMemset : gotAddr "memset" = (0x80000 : BitVec 64) :=
  (congrArg Int64.toBitVec ((X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.2 "memset" 0x80000 (by decide))).trans (by decide)

private theorem gotMemcpy : gotAddr "memcpy" = (0x80008 : BitVec 64) :=
  (congrArg Int64.toBitVec ((X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.2 "memcpy" 0x80008 (by decide))).trans (by decide)

private def rsp : UInt64 := 0x70000000
private def ret : Int64 := Int64.ofBitVec (0x12345678 : UInt64).toBitVec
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

private theorem length_toBytes (x : E) : x.toBytes.length = 24 :=
  NativeProver.Transcript.length_toBytes x

/-- The entry memory: the stack of `transcript_new` (zero) below `rsp`, the return address at `rsp`,
the round constants and the two GOT slots at their addresses in `lay`, a state of `sponge`, zero
digests, a zero scalar and three zero words to write a challenge to. -/
private def d1 : DataMem := storeBytes {} (rsp.toBitVec - BitVec.ofNat 64 newStackSize) (List.replicate newStackSize 0)
private def d2 : DataMem := storeBytes d1 rsp.toBitVec (wordBytes (UInt64.ofBitVec ret.toBitVec))
private def d3 : DataMem := storeBytes d2 (0x1000 : BitVec 64) roundConstsBytes
private def d4 : DataMem := storeBytes d3 fs.toBitVec stateV
private def d5 : DataMem := storeBytes d4 ivA.toBitVec (digestBytes ivV)
private def d6 : DataMem := storeBytes d5 inputA.toBitVec (digestBytes inputV)
private def d7 : DataMem := storeBytes d6 scalarA.toBitVec scalarV.toBytes
private def d8 : DataMem := storeBytes d7 outA.toBitVec (List.replicate scalarSize 0)
private def d9 : DataMem := storeBytes d8 (0x80000 : BitVec 64) (Int.toBytes 8 (Kraken.Labels.label! "memset").toBitVec.toInt)
private def dm : DataMem := storeBytes d9 (0x80008 : BitVec 64) (Int.toBytes 8 (Kraken.Labels.label! "memcpy").toBitVec.toInt)

/-- Entry state of `transcript_new`. -/
private def sn : MachineData := { regs := { rsp := rsp, rdi := fs, rsi := ivA, rdx := inputA }, dmem := dm }
/-- Entry state of `transcript_observe`. -/
private def so : MachineData := { regs := { rsp := rsp, rdi := fs, rsi := scalarA }, dmem := dm }
/-- Entry state of `transcript_sample`. -/
private def ss : MachineData := { regs := { rsp := rsp, rdi := fs, rsi := outA }, dmem := dm }
/-- Entry state of `transcript_absorb_nonce`. -/
private def sa : MachineData := { regs := { rsp := rsp, rdi := fs, rsi := nonceV }, dmem := dm }

private theorem rcLen : roundConstsBytes.length = 192 := Transcript.roundConstsSize_eq

private theorem bytes :
    HoldsAt dm rsp.toBitVec (wordBytes (UInt64.ofBitVec ret.toBitVec)) ∧
    HoldsAt dm (rsp.toBitVec - BitVec.ofNat 64 newStackSize) (List.replicate newStackSize 0) ∧
    HoldsAt dm (0x1000 : BitVec 64) roundConstsBytes ∧
    HoldsAt dm fs.toBitVec stateV ∧
    HoldsAt dm ivA.toBitVec (digestBytes ivV) ∧ HoldsAt dm inputA.toBitVec (digestBytes inputV) ∧
    HoldsAt dm scalarA.toBitVec scalarV.toBytes ∧ HoldsAt dm outA.toBitVec (List.replicate scalarSize 0) ∧
    HoldsAt dm (0x80000 : BitVec 64) (Int.toBytes 8 (Kraken.Labels.label! "memset").toBitVec.toInt) ∧
    HoldsAt dm (0x80008 : BitVec 64) (Int.toBytes 8 (Kraken.Labels.label! "memcpy").toBitVec.toInt) := by
  have hrcLen := rcLen
  have g1 : (Int.toBytes 8 (Kraken.Labels.label! "memset").toBitVec.toInt).length = 8 := Int.toBytes_length _ _
  have g2 : (Int.toBytes 8 (Kraken.Labels.label! "memcpy").toBitVec.toInt).length = 8 := Int.toBytes_length _ _
  have hretLen : (wordBytes (UInt64.ofBitVec ret.toBitVec)).length = 8 := length_wordBytes _
  have hstateL := length_stateV
  have hivL : (digestBytes ivV).length = 32 := NativeProver.Transcript.length_digestBytes ivV
  have hinputL : (digestBytes inputV).length = 32 := NativeProver.Transcript.length_digestBytes inputV
  have hscalarL := length_toBytes scalarV
  have houtL : (List.replicate scalarSize (0 : UInt8)).length = 24 := List.length_replicate
  have hz : (List.replicate newStackSize (0 : UInt8)).length = 624 := List.length_replicate
  have hstk : (rsp.toBitVec - BitVec.ofNat 64 newStackSize).toNat = 0x70000000 - 624 := by decide
  have hrsp : rsp.toBitVec.toNat = 0x70000000 := rfl
  have hfs : fs.toBitVec.toNat = 0x10000000 := rfl
  have hiv : ivA.toBitVec.toNat = 0x10001000 := rfl
  have hinput : inputA.toBitVec.toNat = 0x10002000 := rfl
  have hscalar : scalarA.toBitVec.toNat = 0x10003000 := rfl
  have hout : outA.toBitVec.toNat = 0x10004000 := rfl
  have a1 : (0x1000 : BitVec 64).toNat = 0x1000 := rfl
  have a2 : (0x80000 : BitVec 64).toNat = 0x80000 := rfl
  have a3 : (0x80008 : BitVec 64).toNat = 0x80008 := rfl
  -- Each fact: written by one store, kept by every later store to a disjoint range.
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · iterate 8 refine holdsAt_storeBytes_other ?_ (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes _ _ _ (by omega)
  · iterate 9 refine holdsAt_storeBytes_other ?_ (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes _ _ _ (by omega)
  · iterate 7 refine holdsAt_storeBytes_other ?_ (by omega) (by omega) (by omega)
    exact holdsAt_storeBytes _ _ _ (by omega)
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

private theorem hrspv : rsp.toBitVec = (0x70000000 : BitVec 64) := rfl

/-- The first `n` bytes of a buffer the memory holds are data memory. -/
private theorem mapped {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : HoldsAt d a bs) {n : Nat}
    (hn : n ≤ bs.length) : Mapped d a n :=
  fun i hi => by rw [h i (Nat.lt_of_lt_of_le hi hn)]; rfl

/-- Below and at `rsp`, `n + 8` bytes are data memory for every `n` up to the stack of
`transcript_new`. -/
private theorem stackOk (s : MachineData) (hd : s.dmem = dm) (hr : rspOf s = rsp.toBitVec) (n : Nat)
    (hn : n ≤ newStackSize) : StackOk s n := by
  obtain ⟨hretB, hlowB, -⟩ := bytes
  have hretLen : (wordBytes (UInt64.ofBitVec ret.toBitVec)).length = 8 := length_wordBytes _
  have hW : newStackSize = 624 := rfl
  refine ⟨by rw [hr, hrspv]; change n ≤ 0x70000000; omega, by rw [hr]; decide, fun i hi => ?_⟩
  rw [hr, hd]
  by_cases hlt : i < n
  · have hk : newStackSize - n + i < (List.replicate newStackSize (0 : UInt8)).length := by
      rw [List.length_replicate]; omega
    have hn' : n ≤ 624 := hn
    have heq : rsp.toBitVec - BitVec.ofNat 64 n + BitVec.ofNat 64 i =
        (rsp.toBitVec - BitVec.ofNat 64 newStackSize) + BitVec.ofNat 64 (newStackSize - n + i) := by
      rw [hrspv, hW]; bv_omega
    rw [heq, hlowB _ hk]; rfl
  · have hk : i - n < (wordBytes (UInt64.ofBitVec ret.toBitVec)).length := by rw [hretLen]; omega
    have heq : rsp.toBitVec - BitVec.ofNat 64 n + BitVec.ofNat 64 i = rsp.toBitVec + BitVec.ofNat 64 (i - n) := by
      have hn' : n ≤ 624 := hn
      rw [hrspv]; bv_omega
    rw [heq, hretB _ hk]; rfl

/-- A range below the stack of `transcript_new` or above the return address is apart from the
`n + 8` bytes from `rsp - n`. -/
private theorem apart (s : MachineData) (hr : rspOf s = rsp.toBitVec) (a : BitVec 64) (len n : Nat)
    (hn : n ≤ newStackSize)
    (hap : a.toNat + len ≤ 0x70000000 - 624 ∨ 0x70000000 + 8 ≤ a.toNat) :
    Apart a len (rspOf s - BitVec.ofNat 64 n) (n + 8) := by
  have hn' : n ≤ 624 := hn
  have h : (rsp.toBitVec - BitVec.ofNat 64 n).toNat = 0x70000000 - n := by
    rw [hrspv]; bv_omega
  rw [hr]; unfold Apart; rw [h]; omega

/-- The stack, the return address and the round constants of a call from the entry memory. -/
private theorem callHyps (s : MachineData) (hd : s.dmem = dm) (hr : rspOf s = rsp.toBitVec) (n : Nat)
    (hn : n ≤ newStackSize) : CallHyps s ret n := by
  obtain ⟨hretB, -, hrc, -⟩ := bytes
  refine ⟨stackOk s hd hr n hn, by rw [hd, hr]; exact hretB, ?_⟩
  rw [rcAddr]
  exact ⟨by rw [hd]; exact hrc, by unfold NoWrap; rw [rcLen]; decide, apart s hr _ _ n hn (by rw [rcLen]; decide)⟩

/-- The state at `fs` is writable in a call from the entry memory. -/
private theorem stateBuf (s : MachineData) (hd : s.dmem = dm) (hr : rspOf s = rsp.toBitVec) (n : Nat)
    (hn : n ≤ newStackSize) : WritableBuf s n fs.toBitVec stateSize := by
  obtain ⟨-, -, -, hst, -⟩ := bytes
  refine ⟨by rw [hd]; exact mapped hst (Nat.le_of_eq length_stateV.symm), by unfold NoWrap; decide,
    apart s hr _ _ n hn (by decide), ?_⟩
  rw [rcAddr]; unfold Apart; rw [show roundConstsSize = 192 from rcLen]; decide

/-- The state at `fs` is a state of `sponge`. -/
private theorem stateAt : StateAt dm fs.toBitVec sponge :=
  ⟨stateV, stateV_stateBytes, bytes.2.2.2.1⟩

/-- A buffer of the entry memory below the stack is read-only in a call from it. -/
private theorem readOnlyBuf (s : MachineData) (hd : s.dmem = dm) (hr : rspOf s = rsp.toBitVec) (n : Nat)
    (hn : n ≤ newStackSize) (a : BitVec 64) (bs : List UInt8) (hb : HoldsAt dm a bs)
    (hap : a.toNat + bs.length ≤ 0x70000000 - 624) : ReadOnlyBuf s n a bs :=
  ⟨by rw [hd]; exact hb, by unfold NoWrap; omega, apart s hr a bs.length n hn (Or.inl hap)⟩

/-- **The hypotheses of `NewCorrect` and `NewConfined` hold together.** On `host` the programs of
`transcript_new` are placed, and an entry state meets `NewHyps`. -/
theorem new_hypotheses_hold_together :
    ∃ (kNew kKeccakF kMemcpy kMemset : Nat),
      Placed Transcript.New.code kNew ∧ Placed Common.KeccakF.code kKeccakF ∧
      Placed Common.Memcpy.code kMemcpy ∧ Placed Common.Memset.code kMemset ∧
      ∃ (iv publicInput : Digest256) (s : MachineData) (r : Int64), NewHyps iv publicInput s r := by
  obtain ⟨_, hNew⟩ := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 0 (by decide)
  obtain ⟨_, hKeccakF⟩ := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 4 (by decide)
  obtain ⟨_, hMemcpy⟩ := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 5 (by decide)
  obtain ⟨_, hMemset⟩ := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 6 (by decide)
  obtain ⟨-, -, -, -, hivB, hinputB, -, -, g1, g2⟩ := bytes
  refine ⟨_, _, _, _, hNew, hKeccakF, hMemcpy, hMemset, ivV, inputV, sn, ret,
    callHyps sn rfl rfl _ (Nat.le_refl _), stateBuf sn rfl rfl _ (Nat.le_refl _),
    readOnlyBuf sn rfl rfl _ (Nat.le_refl _) _ _ hivB (by rw [NativeProver.Transcript.length_digestBytes]; decide),
    readOnlyBuf sn rfl rfl _ (Nat.le_refl _) _ _ hinputB (by rw [NativeProver.Transcript.length_digestBytes]; decide),
    ?_, ?_⟩
  · intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · rw [gotMemset]
      exact ⟨g1, by unfold NoWrap; decide, apart sn rfl _ 8 _ (Nat.le_refl _) (by decide),
        fun a ha => by rw [List.mem_singleton.mp ha]; unfold Apart; decide⟩
    · rw [gotMemcpy]
      exact ⟨g2, by unfold NoWrap; decide, apart sn rfl _ 8 _ (Nat.le_refl _) (by decide),
        fun a ha => by rw [List.mem_singleton.mp ha]; unfold Apart; decide⟩
  · refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil)
    intro l' hl'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    subst hl'
    rw [gotMemset, gotMemcpy]; unfold Apart; decide

/-- **The hypotheses of `ObserveCorrect` and `ObserveConfined` hold together.** On `host` the
programs of `transcript_observe` are placed, and an entry state meets `ObserveHyps`. -/
theorem observe_hypotheses_hold_together :
    ∃ (kObserve kKeccakF : Nat),
      Placed Transcript.Observe.code kObserve ∧ Placed Common.KeccakF.code kKeccakF ∧
      ∃ (sponge : Sponge) (x : E) (s : MachineData) (r : Int64), ObserveHyps sponge x s r := by
  obtain ⟨_, hObserve⟩ := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 1 (by decide)
  obtain ⟨_, hKeccakF⟩ := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 4 (by decide)
  exact ⟨_, _, hObserve, hKeccakF, sponge, scalarV, so, ret,
    callHyps so rfl rfl _ (by decide), stateBuf so rfl rfl _ (by decide), stateAt, rfl,
    readOnlyBuf so rfl rfl _ (by decide) _ _ bytes.2.2.2.2.2.2.1 (by rw [length_toBytes]; decide),
    by unfold Apart; decide⟩

/-- **The hypotheses of `SampleCorrect` and `SampleConfined` hold together.** On `host` the
programs of `transcript_sample` are placed, and an entry state meets `SampleHyps`. -/
theorem sample_hypotheses_hold_together :
    ∃ (kSample kKeccakF : Nat),
      Placed Transcript.Sample.code kSample ∧ Placed Common.KeccakF.code kKeccakF ∧
      ∃ (sponge : Sponge) (s : MachineData) (r : Int64), SampleHyps sponge s r := by
  obtain ⟨_, hSample⟩ := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 2 (by decide)
  obtain ⟨_, hKeccakF⟩ := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 4 (by decide)
  refine ⟨_, _, hSample, hKeccakF, sponge, ss, ret,
    callHyps ss rfl rfl _ (by decide), stateBuf ss rfl rfl _ (by decide), stateAt,
    ⟨mapped bytes.2.2.2.2.2.2.2.1 (Nat.le_of_eq List.length_replicate.symm), by unfold NoWrap; decide,
      apart ss rfl _ _ _ (by decide) (by decide), ?_⟩,
    by unfold Apart; decide⟩
  rw [rcAddr]; unfold Apart; rw [show roundConstsSize = 192 from rcLen]; decide

/-- **The hypotheses of `AbsorbNonceCorrect` and `AbsorbNonceConfined` hold together.** On `host`
the programs of `transcript_absorb_nonce` are placed, and an entry state meets
`AbsorbNonceHyps`. -/
theorem absorb_nonce_hypotheses_hold_together :
    ∃ (kAbsorbNonce kKeccakF : Nat),
      Placed Transcript.AbsorbNonce.code kAbsorbNonce ∧ Placed Common.KeccakF.code kKeccakF ∧
      ∃ (sponge : Sponge) (nonce : UInt64) (s : MachineData) (r : Int64),
        AbsorbNonceHyps sponge nonce s r := by
  obtain ⟨_, hAbsorbNonce⟩ := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 3 (by decide)
  obtain ⟨_, hKeccakF⟩ := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 4 (by decide)
  exact ⟨_, _, hAbsorbNonce, hKeccakF, sponge, nonceV, sa, ret,
    callHyps sa rfl rfl _ (by decide), stateBuf sa rfl rfl _ (by decide), stateAt, rfl, rfl⟩

/-- **Every end theorem applies on the host.** Each field of
`ProverAsm.Transcript.X64.theorems_hold` applies to the entry state of its entry point's
`*_hypotheses_hold_together` lemma and gives its conclusion. -/
theorem theorems_apply : True := by
  obtain ⟨kNew, kKeccakF1, kMemcpy, kMemset, hNew, hKeccakF1, hMemcpy, hMemset, iv, publicInput,
    s1, r1, a⟩ := new_hypotheses_hold_together
  obtain ⟨kObserve, kKeccakF2, hObserve, hKeccakF2, sponge2, x, s2, r2, b⟩ :=
    observe_hypotheses_hold_together
  obtain ⟨kSample, kKeccakF3, hSample, hKeccakF3, sponge3, s3, r3, c⟩ :=
    sample_hypotheses_hold_together
  obtain ⟨kAbsorbNonce, kKeccakF4, hAbsorbNonce, hKeccakF4, sponge4, nonce, s4, r4, d⟩ :=
    absorb_nonce_hypotheses_hold_together
  have t := _root_.ProverAsm.Transcript.X64.theorems_hold
  have h1 := t.newCorrect hNew hKeccakF1 hMemcpy hMemset iv publicInput s1 r1 a
  have ⟨_, h2⟩ := t.newConfined hNew hKeccakF1 hMemcpy hMemset iv publicInput s1 r1 a
  have h3 := t.observeCorrect hObserve hKeccakF2 sponge2 x s2 r2 b
  have ⟨_, h4⟩ := t.observeConfined hObserve hKeccakF2 sponge2 x s2 r2 b
  have h5 := t.sampleCorrect hSample hKeccakF3 sponge3 s3 r3 c
  have ⟨_, h6⟩ := t.sampleConfined hSample hKeccakF3 sponge3 s3 r3 c
  have h7 := t.absorbNonceCorrect hAbsorbNonce hKeccakF4 sponge4 nonce s4 r4 d
  have ⟨_, h8⟩ := t.absorbNonceConfined hAbsorbNonce hKeccakF4 sponge4 nonce s4 r4 d
  trivial

end ProverAsm.Witness.X64

end

/-- info: 'ProverAsm.Witness.X64.new_hypotheses_hold_together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProverAsm.Witness.X64.new_hypotheses_hold_together

/-- info: 'ProverAsm.Witness.X64.observe_hypotheses_hold_together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProverAsm.Witness.X64.observe_hypotheses_hold_together

/-- info: 'ProverAsm.Witness.X64.sample_hypotheses_hold_together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProverAsm.Witness.X64.sample_hypotheses_hold_together

/-- info: 'ProverAsm.Witness.X64.absorb_nonce_hypotheses_hold_together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProverAsm.Witness.X64.absorb_nonce_hypotheses_hold_together

/-- info: 'ProverAsm.Witness.X64.theorems_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProverAsm.Witness.X64.theorems_apply
