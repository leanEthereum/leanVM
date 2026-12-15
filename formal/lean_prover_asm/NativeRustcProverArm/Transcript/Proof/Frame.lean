module

public import ProverAsm.Statement.Transcript.Arm
public import Elf.Arm.Frame
public import Elf.Arm.Restrict

/-!
# The frame of a transcript call on AArch64

Each entry point has two end statements: `Confined`, its run from the entry state with every byte
outside its regions unmapped (`confine`), and `Correct`, its run from the entry state itself.

- The hypotheses of a call hold of the confined state when their regions are among those kept:
  `callHyps_confine`, `readOnlyBuf_confine`, `writableBuf_confine`, `stateAt_confine`. The
  confined state has no byte outside the regions (`unmapped_confine`).
- `returns_of_post`: a callee-style postcondition (`SameOutside` over an output and the stack, and
  `Saved`) is a `Returns`, and `returns_of_spec` is the run of a `Spec` that has one.
- `returns_of_frame`: a run from the confined state that `Returns` is a run from the entry state
  that does, when what it proves of the final state holds of every memory that extends it
  (`bytesAt_mono`, `stateAt_mono`). It is the step from every `Confined` to its `Correct`.
-/

public section

namespace NativeRustcProverArm.Transcript

open NativeRustc NativeRustcArm ProverAsm.Statement.Transcript ProverAsm.Statement.Transcript.Arm
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

/-! ## The hypotheses of a call on the confined state -/

/-- The confined state has no byte outside its regions. -/
theorem unmapped_confine (m : MachineData) (regions : List (BitVec 64 × Nat)) :
    Unmapped (confine m regions) regions :=
  fun _ hOut ↦ restrictMemory_outside m.dmem hOut

/-- A read-only buffer of `n` bytes is one of the confined state when its region is kept. -/
theorem readOnlyBuf_confine {m : MachineData} {stackSize : Nat} {addr : BitVec 64}
    {bytes : List UInt8} {n : Nat} {regions : List (BitVec 64 × Nat)}
    (h : ReadOnlyBuf m stackSize addr bytes) (hlen : bytes.length = n)
    (hmem : (addr, n) ∈ regions) :
    ReadOnlyBuf (confine m regions) stackSize addr bytes :=
  ⟨h.1.restrict (hlen ▸ hmem), h.2⟩

/-- A writable buffer is one of the confined state when its region is kept. -/
theorem writableBuf_confine [Labels] {m : MachineData} {stackSize : Nat} {addr : BitVec 64}
    {n : Nat} {regions : List (BitVec 64 × Nat)}
    (h : WritableBuf m stackSize addr n) (hmem : (addr, n) ∈ regions) :
    WritableBuf (confine m regions) stackSize addr n :=
  ⟨h.1.restrict hmem, h.2⟩

/-- The stack, the return address and the round constants of a call are those of the confined
state when the stack and the round constants are kept. -/
theorem callHyps_confine [Host] {m : MachineData} {Fs : List (List Directive)} {stackSize : Nat}
    {regions : List (BitVec 64 × Nat)} (h : CallHyps m Fs stackSize)
    (hstack : (stackBottom m stackSize, stackSize) ∈ regions)
    (hrc : (roundConstsAddr, roundConstsSize) ∈ regions) :
    CallHyps (confine m regions) Fs stackSize where
  ret := h.ret
  stackOk := ⟨h.stackOk.1, h.stackOk.2.1, h.stackOk.2.2.restrict hstack⟩
  roundConsts := readOnlyBuf_confine h.roundConsts rfl hrc

/-- A state of a sponge has `stateSize` bytes. -/
private theorem length_of_stateBytes {bytes : List UInt8} {sponge : Sponge}
    (h : StateBytes bytes sponge) : bytes.length = stateSize := by
  obtain ⟨-, spare, hspare, rfl⟩ := h
  have hword (w : UInt64) : (wordBytes w).length = 8 := by simp [wordBytes]
  have hground : (groundBytes sponge.ground spare).length = 32 := by
    cases hg : sponge.ground with
    | none => simp [groundBytes, hword, hspare, scalarSize]
    | some c => simp [groundBytes, hword, E.toBytes, K.toBytes]
  have hlanes (a : KeccakState) : (lanesBytes a).length = 200 := by
    simp [lanesBytes, List.length_flatMap, hword, List.map_const']
  simp [hground, hlanes, hword]

/-- A state of a sponge at `addr` is one in the confined state when its region is kept. -/
theorem stateAt_confine {m : MachineData} {addr : BitVec 64} {sponge : Sponge}
    {regions : List (BitVec 64 × Nat)} (h : StateAt m.dmem addr sponge)
    (hmem : (addr, stateSize) ∈ regions) :
    StateAt (confine m regions).dmem addr sponge := by
  obtain ⟨bytes, hbytes, hat⟩ := h
  exact ⟨bytes, hbytes, hat.restrict (length_of_stateBytes hbytes ▸ hmem)⟩

/-! ## What holds of every memory that extends one -/

/-- Bytes of a memory are bytes of every memory that extends it. -/
theorem bytesAt_mono {d d' : DataMem} {addr : BitVec 64} {bytes : List UInt8}
    (hsub : MemSub d d') (h : BytesAt d addr bytes) : BytesAt d' addr bytes :=
  fun i hi ↦ hsub _ _ (h i hi)

/-- A state of a sponge in a memory is one in every memory that extends it. -/
theorem stateAt_mono {d d' : DataMem} {addr : BitVec 64} {sponge : Sponge}
    (hsub : MemSub d d') (h : StateAt d addr sponge) : StateAt d' addr sponge :=
  h.imp fun _ hb ↦ ⟨hb.1, bytesAt_mono hsub hb.2⟩

/-! ## The return of a call -/

/-- A callee-style postcondition is the return of a call: at the return address, `Q` of the final
state, every byte outside `written` and the stack as at entry, and what a procedure keeps. -/
theorem returns_of_post {m m' : MachineData} {stackSize : Nat} {written : BitVec 64 → Prop}
    {Q : MachineData → Prop} {pc : Int64} (hpc : pc = retOf m) (hQ : Q m')
    (hsame : SameOutside m.dmem m'.dmem
      (fun p ↦ written p ∨ InRange (stackBottom m stackSize) stackSize p))
    (hsaved : Saved m m') :
    Returns m stackSize written Q pc m' :=
  ⟨hpc, hQ, hsame, hsaved⟩

/-- The run of a contract whose postcondition gives `Q`, the bytes kept and what a procedure
keeps is a run that `Returns`. -/
theorem returns_of_spec [Host] {entry : Int64} {P : MachineData → Prop}
    {Post : MachineData → MachineData → Prop} (hspec : Spec entry P Post) {m : MachineData}
    {stackSize : Nat} {written : BitVec 64 → Prop} {Q : MachineData → Prop} (hP : P m)
    (hpost : ∀ m', Post m m' → Q m' ∧
      SameOutside m.dmem m'.dmem
        (fun p ↦ written p ∨ InRange (stackBottom m stackSize) stackSize p) ∧
      Saved m m') :
    Eventually (step1 Host.exe) (fun fin ↦ Returns m stackSize written Q fin.pc fin.data)
      ⟨m, entry⟩ :=
  (hspec m hP).mono fun fin ⟨hpc, h⟩ ↦
    returns_of_post hpc (hpost fin.data h).1 (hpost fin.data h).2.1 (hpost fin.data h).2.2

/-- A byte the confined run kept, outside what it may write, is as at entry in the whole
memory. -/
private theorem sameOutside_of_frame {d d₁ d₂ : DataMem} {regions : List (BitVec 64 × Nat)}
    {R : BitVec 64 → Prop} (hframe : MemFrame (restrictMemory d regions) d d₁ d₂)
    (hsame : SameOutside (restrictMemory d regions) d₁ R) : SameOutside d d₂ R := by
  intro p hp
  cases hd : (restrictMemory d regions).get? p with
  | none => exact hframe.out p hd
  | some b =>
    have hs := hsame p hp
    rw [hd] at hs
    rw [hframe.sub p b hs, restrictMemory_sub d regions p b hd]

/-- The whole memory keeps every byte it had: the confined run's bytes stay, and the others are
untouched. -/
private theorem kept_of_frame {d d₁ d₂ : DataMem} {regions : List (BitVec 64 × Nat)}
    (hframe : MemFrame (restrictMemory d regions) d d₁ d₂) : Kept d d₂ := by
  intro p hp
  cases hd : (restrictMemory d regions).get? p with
  | none => rwa [hframe.out p hd]
  | some b =>
    cases hd₁ : d₁.get? p with
    | none =>
      rw [(hframe.dom p).mp hd₁] at hd
      cases hd
    | some b' =>
      rw [hframe.sub p b' hd₁]
      rfl

/-- **The frame of a confined run**: a run from the confined state that `Returns` is a run from
the entry state that does, when `Q` of a state holds of it with every memory that extends its
own. -/
theorem returns_of_frame [Host] {m : MachineData} {regions : List (BitVec 64 × Nat)}
    {stackSize : Nat} {written : BitVec 64 → Prop} {Q : MachineData → Prop} {entry : Int64}
    (hQ : ∀ (m₁ : MachineData) (d₂ : DataMem), MemSub m₁.dmem d₂ → Q m₁ →
      Q { m₁ with dmem := d₂ })
    (hev : Eventually (step1 Host.exe)
      (fun fin ↦ Returns (confine m regions) stackSize written Q fin.pc fin.data)
      ⟨confine m regions, entry⟩) :
    Eventually (step1 Host.exe) (fun fin ↦ Returns m stackSize written Q fin.pc fin.data)
      ⟨m, entry⟩ := by
  refine (Eventually.frame_restrict hev).mono ?_
  intro fin ⟨d₁, hframe, hpc, hq, hsame, hregs, hsp, _⟩
  exact ⟨hpc, hQ { fin.data with dmem := d₁ } _ hframe.sub hq, sameOutside_of_frame hframe hsame, hregs, hsp,
    kept_of_frame hframe⟩

end NativeRustcProverArm.Transcript

end
