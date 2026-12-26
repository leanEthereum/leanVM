module

public import ProverAsm.Runtime.LibcWitness.Code
public import Elf.X64.Sym.Cfg.RtKeep
public import NativeRustcX64.Mem.Common
public import ProverAsm.Runtime.Bytes
public import Bridge.Elf.Infix

/-!
# What the witness's proofs share

Where a block of `libc` sits in the program (`blk`), the address of a label at a block's start
(`lbl`), the address after a block (`nxt`); the stack facts every routine needs (`stackOk_zero`,
`slot_apart`); and a contract proved without the scratch stack weakened to one with it
(`upToScratch_of`).
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

public section

theorem off_succ {i : Nat} {b : List Directive} (h : blocks[i]? = some b) :
    off (i + 1) = off i + b.length := by
  unfold off
  rw [List.take_add_one, h, List.map_append, List.sum_append]
  simp

section
variable [Host] {k : Nat}

/-- Block `i` of `libc`, placed at `k`, sits at `k + off i` in the program. -/
theorem blk (hp : Placed libc k) {i : Nat} {b : List Directive} (h : blocks[i]? = some b)
    (hne : b ≠ []) : b.IsInfixAt Host.prog (k + off i) :=
  (List.isInfixAt_flatten h).trans hp.1 hne

/-- A label opening block `i` is at the block's address. -/
theorem lbl (hp : Placed libc k) {i : Nat} {l : Label} {b : List Directive}
    (h : blocks[i]? = some (.label l :: b)) : Kraken.label! l = Host.addrOf (k + off i) :=
  hp.label (List.isInfixAt_flatten h).cons.1

/-- The address after block `i` is block `i + 1`'s. -/
theorem nxt {i : Nat} {b : List Directive} (h : blocks[i]? = some b) :
    Host.addrOf (k + off i + b.length) = Host.addrOf (k + off (i + 1)) := by
  rw [off_succ h, Nat.add_assoc]

end

/-- The return address's 8 bytes from a stack of `S` bytes. -/
theorem stackOk_zero {m : MachineData} {S : Nat} (h : StackOk m S) : StackOk m 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨Nat.zero_le _, h2, fun i hi => ?_⟩
  have := h3 (S + i) (by omega)
  rw [BitVec.sub_zero]
  rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S + i) = rspOf m + BitVec.ofNat 64 i by
    rw [BitVec.ofNat_add]; bv_omega] at this

/-! ## The runtime's state across a call -/

theorem scratch_scratchRet {m : MachineData} {S : Nat} {p : BitVec 64} (h : scratch m S p) :
    scratchRet m S p := by
  unfold scratch scratchRet InRange at *
  omega

/-- A run that keeps every mapped byte mapped keeps those outside `R`. -/
theorem savedOff_of_saved {R : BitVec 64 → Prop} {m m' : MachineData} (h : Saved m m') : SavedOff R m m' :=
  ⟨h.1, fun p _ hp => h.2 p hp⟩

/-- A runtime that took the state `σ` to `σ` without writing. -/
theorem rtPost_same [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {m m' : MachineData}
    (hpre : RtPre rt S σ m) (hs : Saved m m') (hd : m'.dmem = m.dmem) (G : BitVec 64 → Prop) :
    RtPost rt S σ σ G m m' := by
  obtain ⟨-, hinv, hla, -, hg, -⟩ := hpre
  refine ⟨savedOff_of_saved hs, by rw [hd]; exact hinv, by rw [hd]; exact hla, fun _ _ => by rw [hd],
    fun _ h => .inl h, by rw [hd]; exact hg, rfl, rfl⟩

/-- The live blocks stay mapped in memory that keeps the mapped bytes mapped. -/
theorem LiveApart.kept {σ : RtState} {d d' : DataMem} (h : LiveApart σ d) (hk : Kept d d') :
    LiveApart σ d' :=
  ⟨h.1, h.2.1, fun b hb => ⟨fun i hi => hk _ ((h.2.2 b hb).1 i hi), (h.2.2 b hb).2⟩⟩

/-- Bytes the runtime owns are not a GOT slot's. -/
theorem gotApart_of_own [Kraken.Labels] {σ : RtState} {d : DataMem} {q : BitVec 64} {n : Nat}
    (hg : GotSlots σ d) (h : ∀ i < n, σ.own (q + BitVec.ofNat 64 i)) : GotApart q n := by
  intro l hl i hi hr
  apply (hg.1 l hl).2.2 i hi
  have e : gotAddr l + BitVec.ofNat 64 i =
      q + BitVec.ofNat 64 (gotAddr l + BitVec.ofNat 64 i - q).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  rw [e]
  exact h _ hr

/-- The GOT slots survive a change of memory that leaves their bytes alone. -/
theorem GotSlots.frame [Kraken.Labels] {σ : RtState} {d d' : DataMem} (h : GotSlots σ d)
    (he : ∀ l ∈ runtimeSyms, ∀ i < 8,
      d'.get? (gotAddr l + BitVec.ofNat 64 i) = d.get? (gotAddr l + BitVec.ofNat 64 i)) :
    GotSlots σ d' :=
  ⟨fun l hl => ⟨(h.1 l hl).1.of_agree (he l hl), (h.1 l hl).2⟩, h.2⟩

/-- A routine that leaves the runtime at `σ` and writes only the runtime's memory, its scratch
stack, `G` apart from the GOT slots, and unmapped bytes, keeping mapped bytes mapped: its
`RtPost`. -/
theorem rtPost_frame [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {m m' : MachineData}
    {G : BitVec 64 → Prop} (hpre : RtPre rt S σ m) (hs : Saved m m') (hk : Kept m.dmem m'.dmem)
    (hinv : rt.Inv σ m'.dmem)
    (hso : SameOutside m.dmem m'.dmem
      (fun p ↦ σ.own p ∨ scratch m S p ∨ G p ∨ (m.dmem.get? p).isNone))
    (hG : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ G (gotAddr l + BitVec.ofNat 64 i)) :
    RtPost rt S σ σ G m m' := by
  obtain ⟨-, -, hla, -, hg, hgo⟩ := hpre
  refine ⟨savedOff_of_saved hs, hinv, LiveApart.kept hla hk, hso, fun _ h => .inl h,
    GotSlots.frame hg fun l hl i hi => hso _ ?_, rfl, rfl⟩
  rintro (h | h | h | h)
  · exact (hg.1 l hl).2.2 i hi h
  · exact hgo l hl i hi (scratch_scratchRet h)
  · exact hG l hl i hi h
  · have hm := (hg.1 l hl).1.1 i hi
    rw [Option.isNone_iff_eq_none.mp h] at hm
    cases hm

/-- `rtPost_frame` of a run that may have released the runtime's own memory. -/
theorem rtPost_frame_rt [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {m m' : MachineData}
    {G : BitVec 64 → Prop} (hpre : RtPre rt S σ m) (hs : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r)
    (hk : KeptRel (NativeRustcX64.Sym.Cfg.rtRel σ.own) m.dmem m'.dmem) (hinv : rt.Inv σ m'.dmem)
    (hso : SameOutside m.dmem m'.dmem
      (fun p ↦ σ.own p ∨ scratch m S p ∨ G p ∨ (m.dmem.get? p).isNone))
    (hG : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ G (gotAddr l + BitVec.ofNat 64 i)) :
    RtPost rt S σ σ G m m' := by
  obtain ⟨-, -, hla, -, hg, hgo⟩ := hpre
  refine ⟨⟨hs, fun p hp => hk.getRt fun h => hp (.inl h)⟩, hinv, hla.kept_rt hk, hso, fun _ h => .inl h,
    GotSlots.frame hg fun l hl i hi => hso _ ?_, rfl, rfl⟩
  rintro (h | h | h | h)
  · exact (hg.1 l hl).2.2 i hi h
  · exact hgo l hl i hi (scratch_scratchRet h)
  · exact hG l hl i hi h
  · have hm := (hg.1 l hl).1.1 i hi
    rw [Option.isNone_iff_eq_none.mp h] at hm
    cases hm

/-- **The GOT slots across a call into the runtime**: the call writes only the runtime's memory,
its scratch stack, `G` apart from the slots, and unmapped bytes; the runtime takes no slot byte,
and the live blocks after it are apart from the slots. -/
theorem gotSlots_post [Kraken.Labels] {σ σ' : RtState} {m m' : MachineData} {S : Nat}
    {G : BitVec 64 → Prop} (hg : GotSlots σ m.dmem) (hoff : GotOffStack m S)
    (hsame : SameOutside m.dmem m'.dmem
      (fun p ↦ σ.own p ∨ scratch m S p ∨ G p ∨ (m.dmem.get? p).isNone))
    (hG : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ G (gotAddr l + BitVec.ofNat 64 i))
    (hown : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ G p)
    (hlive : ∀ b ∈ σ'.live, GotApart b.1 b.2) : GotSlots σ' m'.dmem := by
  have hnn : ∀ o : Option UInt8, o.isSome = true → ¬ o.isNone = true := by
    intro o; cases o <;> simp
  refine ⟨fun l hl => ?_, hlive, hg.2.2⟩
  obtain ⟨hw, hnw, hno⟩ := hg.1 l hl
  refine ⟨hw.of_agree fun i hi => hsame _ ?_, hnw, fun i hi ho => ?_⟩
  · rintro (h | h | h | h)
    · exact hno i hi h
    · exact hoff l hl i hi (scratch_scratchRet h)
    · exact hG l hl i hi h
    · exact hnn _ (hw.1 i hi) h
  · rcases hown _ ho with h | h | h
    · exact hno i hi h
    · exact hnn _ (hw.1 i hi) h
    · exact hG l hl i hi h

/-- A contract that writes no scratch byte meets its form up to the scratch stack. -/
theorem upToScratch_of {S : Nat} {Q : MachineData → MachineData → Prop} {m m' : MachineData}
    (h : Q m m') (hk : Kept m.dmem m'.dmem) : UpToScratch S Q m m' :=
  ⟨⟨m'.dmem, h, fun _ _ => rfl⟩, hk⟩

end

end ProverAsm.Runtime.LibcWitness
