module

public import ProverAsm.Statement.Transcript.X64
public import NativeRustcX64.Callees
public import NativeRustc.Bytes
public import NativeRustc.Keccak.Sponge
public import Elf.X64.Frame
public import Elf.X64.Restrict
public import Elf.X64.Sym.Bytes

/-!
# The frame of a transcript call on x86-64

What every entry point's end lemmas share, so that `{e}_confined` and `{e}_correct` follow from
its contract `{e}_spec : Spec (label entry) {E}Pre {E}Post` in a few lines.

- `New.code_noZmmsDf`, `Observe.code_noZmmsDf`, `Sample.code_noZmmsDf`,
  `AbsorbNonce.code_noZmmsDf`: no entry point writes the vector registers or the direction flag,
  so its `Placed` fact moves to `stripZmmsDfHost` (`Placed.toStripZmmsDf`).
- `callHyps_confine`, `readOnlyBuf_confine`, `writableBuf_confine`, `stateAt_confine`,
  `gotAt_confine`: a hypothesis on `m` holds of `confine m regions` when its region is one of
  `regions`. `unmapped_confine`: every byte outside `regions` is unmapped there.
- `returns_of_post`: a contract proved in `stripZmmsDfHost`, whose postcondition gives `Q`,
  `SameOutside` and `Saved`, gives the run to `Returns`. `{e}_confined` is this on the confined
  state, with the `*_confine` lemmas for the precondition; the contract's labels are the host's
  by `stripZmmsDfHost_labels`, as in `NativeRustcX64.callees_keepZmmsDf`.
- `returns_of_frame`: a run to `Returns` from `confine m regions` gives the run from `m`, for a
  `Q` that a larger memory keeps (`stateAt_of_memSub`, `bytesAt_of_memSub`). `{e}_correct` is
  this on `{e}_confined`.
-/

public section

namespace NativeRustcProverX64.Transcript

open NativeRustc NativeRustcX64 ProverAsm.Statement.Transcript ProverAsm.Statement.Transcript.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

/-! ## No entry point writes `zmms` or `df` -/

theorem New.code_noZmmsDf : New.code.all noZmmsDf = true := by decide +kernel

theorem Observe.code_noZmmsDf : Observe.code.all noZmmsDf = true := by decide +kernel

theorem Sample.code_noZmmsDf : Sample.code.all noZmmsDf = true := by decide +kernel

theorem AbsorbNonce.code_noZmmsDf : AbsorbNonce.code.all noZmmsDf = true := by decide +kernel

/-! ## The hypotheses on the confined state -/

/-- Every byte outside `regions` is unmapped in `confine m regions`. -/
theorem unmapped_confine (m : MachineData) (regions : List (BitVec 64 × Nat)) :
    Unmapped (confine m regions) regions :=
  fun _ hOut ↦ restrictMemory_outside m.dmem hOut

/-- A read-only buffer of `m` is one of `confine m regions` when it is one of `regions`. -/
theorem readOnlyBuf_confine {m : MachineData} {stackSize : Nat} {addr : BitVec 64}
    {bytes : List UInt8} {regions : List (BitVec 64 × Nat)}
    (h : ReadOnlyBuf m stackSize addr bytes) (ha : (addr, bytes.length) ∈ regions) :
    ReadOnlyBuf (confine m regions) stackSize addr bytes :=
  ⟨h.1.restrict ha, h.2.1, h.2.2⟩

/-- A writable buffer of `m` is one of `confine m regions` when it is one of `regions`. -/
theorem writableBuf_confine [Labels] {m : MachineData} {stackSize : Nat} {addr : BitVec 64}
    {n : Nat} {regions : List (BitVec 64 × Nat)}
    (h : WritableBuf m stackSize addr n) (ha : (addr, n) ∈ regions) :
    WritableBuf (confine m regions) stackSize addr n :=
  ⟨h.1.restrict ha, h.2.1, h.2.2.1, h.2.2.2⟩

private theorem length_of_stateBytes {bytes : List UInt8} {sponge : Sponge}
    (h : StateBytes bytes sponge) : bytes.length = stateSize := by
  obtain ⟨_, spare, hspare, rfl⟩ := h
  have hspare : spare.length = 24 := hspare
  have hlanes : (lanesBytes (duplexInput sponge)).length = 200 := Keccak.length_stateBytes _
  have hground : (groundBytes sponge.ground spare).length = 32 := by
    unfold groundBytes
    split <;> simp [E.toBytes, K.toBytes, length_wordBytes, hspare]
  simp only [List.length_append, hlanes, hground, length_wordBytes]

/-- A state at `addr` in `m` is one in `confine m regions` when its bytes are one of `regions`. -/
theorem stateAt_confine {m : MachineData} {addr : BitVec 64} {sponge : Sponge}
    {regions : List (BitVec 64 × Nat)}
    (h : StateAt m.dmem addr sponge) (ha : (addr, stateSize) ∈ regions) :
    StateAt (confine m regions).dmem addr sponge := by
  obtain ⟨bytes, hb, hat⟩ := h
  exact ⟨bytes, hb, hat.restrict (length_of_stateBytes hb ▸ ha)⟩

/-- The GOT slots of `m` are those of `confine m regions` when each is one of `regions`. -/
theorem gotAt_confine [Labels] {m : MachineData} {stackSize : Nat}
    {areas regions : List (BitVec 64 × Nat)} {symbols : List Label}
    (h : GotAt m stackSize areas symbols)
    (hs : ∀ l ∈ symbols, (gotAddr l, gotSlotSize) ∈ regions) :
    GotAt (confine m regions) stackSize areas symbols := by
  refine ⟨fun l hl ↦ ?_, h.2⟩
  obtain ⟨hb, hn, hst, ha⟩ := h.1 l hl
  exact ⟨hb.restrict (by simpa only [Int.toBytes_length] using hs l hl), hn, hst, ha⟩

/-- The stack, the return address and the round constants of a call from `m` are those of the call
from `confine m regions` when the stack with its return address and the round constants are two
of `regions`. -/
theorem callHyps_confine [Labels] {m : MachineData} {retAddr : Int64} {stackSize : Nat}
    {regions : List (BitVec 64 × Nat)} (h : CallHyps m retAddr stackSize)
    (hStack : (stackBottom m stackSize, stackSize + retAddrSize) ∈ regions)
    (hRc : (roundConstsAddr, roundConstsSize) ∈ regions) :
    CallHyps (confine m regions) retAddr stackSize where
  stackOk := ⟨h.stackOk.1, h.stackOk.2.1, h.stackOk.2.2.restrict hStack⟩
  retAddr := by
    intro i hi
    have hi8 : i < 8 := by simpa only [length_wordBytes] using hi
    have haddr : rspOf m + BitVec.ofNat 64 i =
        stackBottom m stackSize + BitVec.ofNat 64 (stackSize + i) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    show (restrictMemory m.dmem regions).get? (rspOf m + BitVec.ofNat 64 i) = _
    rw [haddr, restrictMemory_inside m.dmem hStack (show stackSize + i < stackSize + 8 by omega),
      ← haddr]
    exact h.retAddr i hi
  roundConsts := readOnlyBuf_confine h.roundConsts hRc

/-! ## From a contract to `Returns` -/

private theorem wordBytes_getElem_eq_byteOf (x : BitVec 64) {i : Nat} (hi : i < 8) :
    (wordBytes (UInt64.ofBitVec x))[i]'(by simp [wordBytes, hi]) = Sym.byteOf x i := by
  rw [Sym.byteOf_mod]
  simp only [wordBytes, List.getElem_map, List.getElem_range]
  apply UInt8.toNat_inj.mp
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofBitVec,
    UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  have hmod : (8 * i) % 64 = 8 * i := Nat.mod_eq_of_lt (by omega)
  simp [hmod]

/-- `ret` goes to the return address a call's hypotheses place at RSP. -/
theorem retOf_of_callHyps [Labels] {m : MachineData} {retAddr : Int64} {stackSize : Nat}
    (h : CallHyps m retAddr stackSize) : retOf m = retAddr := by
  have hload : Mem.loadInt m.dmem (rspOf m) 8 = some (retAddr.toBitVec.toNat : Int) := by
    have h1 := Sym.loadInt_of_get? m.dmem (rspOf m) 8 (fun i => Sym.byteOf retAddr.toBitVec i) (by
      intro i hi
      have hb := h.retAddr i (by simp [wordBytes, hi])
      rwa [wordBytes_getElem_eq_byteOf retAddr.toBitVec hi] at hb)
    have h2 := Sym.ofBytes_byteOf retAddr.toBitVec 0 8
    simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt retAddr.toBitVec.isLt] at h2
    rw [h1, h2]
  rw [retOf_of_loadInt hload, Int64.ofBitVec_toBitVec]

/-- **A contract gives the return of a call**: a contract at `entry` proved in `stripZmmsDfHost`,
whose precondition holds of `m` and whose postcondition gives `Q`, no write outside `written` and
the stack, and `Saved`, gives the run from `entry` in `m` to `Returns`. -/
theorem returns_of_post [h : Host] {entry : Int64} {P : MachineData → Prop}
    {Post : MachineData → MachineData → Prop} {m : MachineData} {retAddr : Int64}
    {stackSize : Nat} {written : BitVec 64 → Prop} {Q : MachineData → Prop}
    (hspec : @Spec (stripZmmsDfHost h) entry P Post) (hcall : CallHyps m retAddr stackSize)
    (hpre : P m)
    (hpost : ∀ m', Post m m' → Q m' ∧
      SameOutside m.dmem m'.dmem
        (fun p ↦ written p ∨ InRange (stackBottom m stackSize) stackSize p) ∧ Saved m m') :
    Eventually (step1 Host.exe)
      (fun fin ↦ Returns m retAddr stackSize written Q fin.pc fin.data) ⟨m, entry⟩ :=
  NativeRustcX64.Eventually.mono (hspec.keepZmmsDf m hpre) fun _ ⟨hpc, hrsp, hq, hzmms, hdf⟩ ↦
    have ⟨hQ, hsame, hsaved⟩ := hpost _ hq
    ⟨hpc.trans (retOf_of_callHyps hcall), hrsp, hQ, hsame, hsaved, hzmms, hdf⟩

/-! ## From the confined state to the whole memory -/

/-- Bytes at `a` in a memory are there in a larger one. -/
theorem bytesAt_of_memSub {d d' : DataMem} {a : BitVec 64} {bs : List UInt8}
    (hsub : MemSub d d') (h : BytesAt d a bs) : BytesAt d' a bs :=
  fun i hi ↦ hsub _ _ (h i hi)

/-- A state at `addr` in a memory is one in a larger memory. -/
theorem stateAt_of_memSub {d d' : DataMem} {addr : BitVec 64} {sponge : Sponge}
    (hsub : MemSub d d') (h : StateAt d addr sponge) : StateAt d' addr sponge :=
  have ⟨bytes, hb, hat⟩ := h
  ⟨bytes, hb, bytesAt_of_memSub hsub hat⟩

private theorem frame_sameOutside {d d₁' d₂ : DataMem} {regions : List (BitVec 64 × Nat)}
    {R : BitVec 64 → Prop} (hframe : MemFrame (restrictMemory d regions) d d₁' d₂)
    (hsame : SameOutside (restrictMemory d regions) d₁' R) : SameOutside d d₂ R := by
  intro p hp
  cases hd0 : (restrictMemory d regions).get? p with
  | none => exact hframe.out p hd0
  | some b =>
    have hs := hsame p hp
    rw [hd0] at hs
    rw [hframe.sub p b hs, restrictMemory_sub d regions p b hd0]

private theorem frame_kept {d d₁' d₂ : DataMem} {regions : List (BitVec 64 × Nat)}
    (hframe : MemFrame (restrictMemory d regions) d d₁' d₂) : Kept d d₂ := by
  intro p hp
  cases hd0 : (restrictMemory d regions).get? p with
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

/-- **The frame of a confined run**: a run from `confine m regions` to `Returns` gives the run from
`m` to `Returns`, when a larger memory keeps `Q`. -/
theorem returns_of_frame [Host] {m : MachineData} {retAddr : Int64} {stackSize : Nat}
    {written : BitVec 64 → Prop} {Q : MachineData → Prop} {regions : List (BitVec 64 × Nat)}
    {entry : Int64}
    (hQ : ∀ (m' : MachineData) (d : DataMem), MemSub d m'.dmem → Q { m' with dmem := d } → Q m')
    (hev : Eventually (step1 Host.exe)
      (fun fin ↦ Returns (confine m regions) retAddr stackSize written Q fin.pc fin.data)
      ⟨confine m regions, entry⟩) :
    Eventually (step1 Host.exe)
      (fun fin ↦ Returns m retAddr stackSize written Q fin.pc fin.data) ⟨m, entry⟩ := by
  refine NativeRustcX64.Eventually.mono (Eventually.frame_restrict hev) ?_
  intro st ⟨d₁', hframe, hpc, hrsp, hq, hsame, ⟨hregs, _⟩, hzmms, hdf⟩
  exact ⟨hpc, hrsp, hQ _ _ hframe.sub hq, frame_sameOutside hframe hsame,
    ⟨hregs, frame_kept hframe⟩, hzmms, hdf⟩

end NativeRustcProverX64.Transcript

end
