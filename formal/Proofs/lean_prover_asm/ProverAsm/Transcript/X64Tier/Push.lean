module

public import Elf.X64.Sym.Cfg.RtPost
public import ProverAsm.Transcript.X64Tier.Common

/-!
# Bytes pushed onto the proof

A `ProverState` method that appends `nb` bytes to the proof (`send`; the tail of `add_scalar` and
`add_root`) tests the proof's room, calls `do_reserve_and_handle` when fewer than `nb` bytes are
free, stores the bytes after the proof's and adds `nb` to its length. Its return is
`ProofGrown`. The steps, independent of the method's code and frame:

- `PsCallPre`'s facts by name (`PsCallPre.psNO`, `PsCallPre.clear_stk`, ...), as each method's
  `Entry` has them;
- `PushMidRt`: the run with room for the bytes, the runtime at `σ'`, the proof in the `Vec` `pv`;
- `push_room`: with room, at the entry's runtime state and proof's `Vec`;
- `reserve_pre`, `push_grow_rt`: without room, the call of `do_reserve_and_handle` and its return;
- `PushMidRt.done`: the bytes stored and the length increased, `ProofGrown`.
-/

namespace ProverAsm.Transcript.X64Tier

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Hasher ProverAsm.Runtime
open NativeProver.Transcript LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Commit.X64 (Apart.symm Apart.sub InRange.exists)

@[expose] public section

variable [Kraken.Labels]

/-- `PsCallPre` of the call `c`, with `n` bytes of stack and the regions `extra`. -/
abbrev PsPre (c : PsCall) (n : Nat) (extra : List Region) : Prop :=
  PsCallPre c.rt n c.σ c.ps c.sponge c.proof c.openings c.h extra c.m0

namespace PsPre

variable {c : PsCall} {n : Nat} {extra : List Region} (he : PsPre c n extra)
include he

/-- The stack region. -/
abbrev stk (_ : PsPre c n extra) : Region := stackRegion c.m0 n

theorem df : c.m0.df = false := he.1

theorem stack : StackOk c.m0 n := he.2.2.1.1

theorem ps : ProverStateAt c.σ c.m0.dmem c.ps c.sponge c.proof c.openings c.h := he.2.2.2.1

theorem disj : Disjoint (stackRegion c.m0 n :: extra ++ (c.ps, psSize) :: c.h.blocks) := he.2.2.2.2.1

/-- The stack does not wrap around and is apart from `extra`, the `ProverState` and its blocks. -/
theorem stk_apart : NoWrap (stackRegion c.m0 n).1 (stackRegion c.m0 n).2 ∧
    ∀ r ∈ extra ++ (c.ps, psSize) :: c.h.blocks,
      Apart (stackRegion c.m0 n).1 (stackRegion c.m0 n).2 r.1 r.2 :=
  ⟨he.disj.1 _ List.mem_cons_self, Disjoint.head_apart he.disj⟩

/-- A region of `extra` does not wrap around and is apart from the `ProverState` and its blocks. -/
theorem extra_apart {q : Region} (hq : q ∈ extra) :
    NoWrap q.1 q.2 ∧ ∀ r ∈ (c.ps, psSize) :: c.h.blocks, Apart q.1 q.2 r.1 r.2 := by
  have h := he.disj
  rw [List.cons_append] at h
  have h' : Disjoint (extra ++ (c.ps, psSize) :: c.h.blocks) := Disjoint.sublist (List.sublist_cons_self _ _) h
  refine ⟨h'.1 q (List.mem_append_left _ hq), fun r hr => ?_⟩
  exact (List.pairwise_append.mp h'.2).2.2 q hq r hr

theorem nP : NoWrap c.ps psSize :=
  he.disj.1 _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))

theorem aSP : Apart (stackRegion c.m0 n).1 (stackRegion c.m0 n).2 c.ps psSize :=
  he.stk_apart.2 _ (List.mem_append_right _ List.mem_cons_self)

theorem aSB : ∀ b ∈ c.h.blocks, Apart (stackRegion c.m0 n).1 (stackRegion c.m0 n).2 b.1 b.2 :=
  fun _ hb => he.stk_apart.2 _ (List.mem_append_right _ (List.mem_cons_of_mem _ hb))

/-- The `ProverState`'s bytes are none of the runtime's. -/
theorem psNO : ∀ i < psSize, ¬c.σ.own (c.ps + BitVec.ofNat 64 i) := fun _ hi =>
  he.2.2.2.2.2.1 _ ⟨_, List.mem_cons_self, inRange_add c.ps hi⟩

/-- The bytes of a region of `extra` are none of the runtime's. -/
theorem extraNO {q : Region} (hq : q ∈ extra) : ∀ i < q.2, ¬c.σ.own (q.1 + BitVec.ofNat 64 i) :=
  fun _ hi => he.2.2.2.2.2.1 _ ⟨_, List.mem_cons_of_mem _ hq, inRange_add q.1 hi⟩

theorem gotPs : GotApart c.ps psSize := he.2.2.2.2.2.2

/-- The `ProverState`'s blocks are apart from it. -/
theorem psBlocks : ∀ b ∈ c.h.blocks, Apart c.ps psSize b.1 b.2 ∧ NoWrap b.1 b.2 := fun b hb =>
  ⟨Disjoint.head_apart he.ps.2.2.2.2.2.2 b hb,
    Disjoint.noWrap he.ps.2.2.2.2.2.2 b (List.mem_cons_of_mem _ hb)⟩

omit [Kraken.Labels] he in
/-- The proof's block at the entry is one of the `ProverState`'s blocks. -/
theorem old_mem : ∀ b ∈ c.old, b ∈ c.h.blocks := fun b hb => by
  simp only [PsHeap.blocks, List.mem_append]
  exact .inl (.inl hb)

/-- The `ProverState`'s bytes are mapped. -/
theorem psMap : Mapped c.m0.dmem c.ps psSize := fun i hi => by
  obtain ⟨hfs, ⟨⟨h0, h8, h16, -⟩, -⟩, ⟨o0, o8, o16, -⟩, -⟩ := he.ps
  have hPO : proofOff = 240 := rfl
  have hOO : openingsOff = 264 := rfl
  have hPS : psSize = 288 := rfl
  have e8 : ∀ (a : BitVec 64) (j : Nat), a + 8#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (8 + j) :=
    fun a j => by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
  have e16 : ∀ (a : BitVec 64) (j : Nat),
      a + 16#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (16 + j) :=
    fun a j => by rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
  by_cases h1 : i < 240
  · exact FsAt.mapped hfs i h1
  by_cases h2 : i < 248
  · have := h0.1 (i - 240) (by omega)
    rwa [addr_add, hPO, show 240 + (i - 240) = i by omega] at this
  by_cases h3 : i < 256
  · have := h8.1 (i - 248) (by omega)
    rwa [e8, addr_add, hPO, show 240 + (8 + (i - 248)) = i by omega] at this
  by_cases h4 : i < 264
  · have := h16.1 (i - 256) (by omega)
    rwa [e16, addr_add, hPO, show 240 + (16 + (i - 256)) = i by omega] at this
  by_cases h5 : i < 272
  · have := o0.1 (i - 264) (by omega)
    rwa [addr_add, hOO, show 264 + (i - 264) = i by omega] at this
  by_cases h6 : i < 280
  · have := o8.1 (i - 272) (by omega)
    rwa [e8, addr_add, hOO, show 264 + (8 + (i - 272)) = i by omega] at this
  · have := o16.1 (i - 280) (by omega)
    rwa [e16, addr_add, hOO, show 264 + (16 + (i - 280)) = i by omega] at this

/-- The stack's bytes, the return address's included, are none of the runtime's. -/
theorem stkNO : ∀ p, InRange (stackRegion c.m0 n).1 (stackRegion c.m0 n).2 p → ¬c.σ.own p :=
  he.2.2.1.2.2.2.1

/-- The stack's bytes are mapped. -/
theorem stk_mapped {p : BitVec 64} (h : InRange (stackRegion c.m0 n).1 (stackRegion c.m0 n).2 p) :
    (c.m0.dmem.get? p).isSome := by
  obtain ⟨j, hj, rfl⟩ := InRange.exists h
  exact he.stack.2.2 j hj

/-- The stack holds no byte of the runtime's GOT slots. -/
theorem stkGot : ∀ l ∈ runtimeSyms, ∀ i < 8,
    ¬InRange (stackRegion c.m0 n).1 (stackRegion c.m0 n).2 (gotAddr l + BitVec.ofNat 64 i) :=
  he.2.2.1.2.2.2.2.2

/-- The stack's base. -/
theorem stk_toNat : (stackRegion c.m0 n).1.toNat = (rspOf c.m0).toNat - n := by
  have := he.stack.1
  have := he.stack.2.1
  simp only [stackRegion, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [Kraken.Labels] he in
/-- A byte of the scratch stack is one of the stack's. -/
theorem scratch_stk {p : BitVec 64} (h : scratch c.m0 n p) :
    InRange (stackRegion c.m0 n).1 (stackRegion c.m0 n).2 p :=
  InRange.mono h (by simp only [stackRegion]; omega)

/-- **The GOT slots kept**: memory changed only on the stack and in the `ProverState` keeps them. -/
theorem got_keep {σ : RtState} {d d' : DataMem} (hg : GotSlots σ d)
    (hs : SameOutside d d' fun a =>
      InRange (stackRegion c.m0 n).1 (stackRegion c.m0 n).2 a ∨ InRange c.ps psSize a) :
    GotSlots σ d' :=
  LibcWitness.GotSlots.frame hg fun l hl i hi => hs _ fun h => h.elim (he.stkGot l hl i hi)
    fun h => he.gotPs l hl i hi h

/-- A byte the runtime owned, unmapped after a run that kept the entry's memory mapped, or of the
proof's old block, is in no region clear of the runtime. -/
theorem out {d : DataMem} (hk : Kept c.m0.dmem d) {q : Region} (hq : Clear c q) {p : BitVec 64}
    (hp : c.σ.own p ∨ (d.get? p).isNone ∨ InRegions c.old p) : ¬InRange q.1 q.2 p := by
  intro h
  obtain ⟨hnw, hmap, hno, hold⟩ := hq
  obtain ⟨i, hi, rfl⟩ := InRange.exists h
  rcases hp with hp | hp | ⟨r, hr, hp⟩
  · exact hno i hi hp
  · have := hk _ (hmap i hi)
    rw [Option.isNone_iff_eq_none] at hp
    rw [hp] at this
    exact absurd this (by decide)
  · exact not_inRange_of_apart (hold r hr) hnw (he.psBlocks r (old_mem r hr)).2 hi hp

/-- **A block handed out** of the runtime's bytes, unmapped bytes or the old block is apart from
a region clear of the runtime. -/
theorem apart {d : DataMem} (hk : Kept c.m0.dmem d) {q : Region} (hq : Clear c q)
    (hq0 : 0 < q.2) {b : Region} (hb0 : 0 < b.2) (hnw : NoWrap b.1 b.2)
    (hby : ∀ i < b.2, c.σ.own (b.1 + BitVec.ofNat 64 i) ∨
      (d.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨ InRegions c.old (b.1 + BitVec.ofNat 64 i)) :
    Apart b.1 b.2 q.1 q.2 :=
  apart_of_bytes hb0 hq0 hnw fun i hi => he.out hk hq (hby i hi)

/-- The `ProverState`'s blocks, the proof's old block first. -/
theorem disj0 : Disjoint ((c.ps, psSize) :: (c.old ++ c.oblocks)) := by
  simpa only [PsHeap.blocks, List.append_assoc] using he.ps.2.2.2.2.2.2

/-- The openings, at the entry. -/
theorem open0 : OpenAt c c.σ c.m0.dmem := ⟨he.ps.2.2.1, he.ps.2.2.2.1, he.ps.2.2.2.2.2.1⟩

/-- The stack is clear of the runtime. -/
theorem clear_stk : Clear c (stackRegion c.m0 n) :=
  ⟨he.stk_apart.1, he.stack.2.2, fun _ hi => he.stkNO _ (inRange_add _ hi),
    fun r hr => he.aSB r (old_mem r hr)⟩

/-- The `ProverState` is clear of the runtime. -/
theorem clear_ps : Clear c (c.ps, psSize) :=
  ⟨he.nP, he.psMap, he.psNO, fun r hr => (he.psBlocks r (old_mem r hr)).1⟩

/-- A mapped region of `extra` is clear of the runtime. -/
theorem clear_extra {q : Region} (hq : q ∈ extra) (hm : Mapped c.m0.dmem q.1 q.2) : Clear c q :=
  ⟨(he.extra_apart hq).1, hm, he.extraNO hq,
    fun r hr => (he.extra_apart hq).2 r (List.mem_cons_of_mem _ (old_mem r hr))⟩

/-- The openings' blocks are clear of the runtime. -/
theorem clear_oblock {q : Region} (hq : q ∈ c.oblocks) : Clear c q := by
  obtain ⟨hl, hmap, hnw⟩ := he.open0.live he.ps.2.2.2.2.1 q hq
  exact ⟨hnw, hmap, he.2.2.1.2.2.1.1 q hl, fun r hr =>
    (Disjoint.append_apart he.disj0 r hr q hq).symm⟩

/-- The openings' blocks are not the proof's. -/
theorem oblock_not_old {q : Region} (hq : q ∈ c.oblocks) : q ∉ c.old := fun ho => by
  have h := Disjoint.append_apart he.disj0 q ho q hq
  have := PsCall.oblock_pos hq
  unfold Apart at h
  omega

end PsPre

/-! ## The run with room for the bytes -/

/-- What a run on the `ProverState` may change (`ProofGrown`'s `RtPost`, giving nothing): the
runtime's bytes, the scratch stack, the `ProverState`, the proof's old block, unmapped bytes. -/
abbrev PsX (c : PsCall) (n : Nat) (p : BitVec 64) : Prop :=
  c.σ.own p ∨ scratch c.m0 n p ∨ (InRange c.ps psSize p ∨ InRegions c.old p ∨ False) ∨
    (c.m0.dmem.get? p).isNone

/-- **The run with room for `nb` bytes**, with `n` bytes of stack: the runtime at `σ'`, the proof's
`Vec` (capacity and pointer `pv`) holding the proof with `nb` bytes free, the state of `s'`, the
rest of the `ProverState` as at the entry; the runtime's GOT slots in place, its threads the
entry's, the proof's header none of the runtime's, the proof's block apart from the stack. -/
structure PushMid (c : PsCall) (n : Nat) (s' : Sponge) (nb : Nat) (σ' : RtState) (pv : VecHdr)
    (d : MachineData) : Prop where
  kept : Kept c.m0.dmem d.dmem
  frame : SameOutside c.m0.dmem d.dmem (PsX c n)
  inv : c.rt.Inv σ' d.dmem
  liveApart : LiveApart σ' d.dmem
  got : GotSlots σ' d.dmem
  threads : SameThreads c.σ σ'
  vecNO : NotOwned σ' [(c.ps + BitVec.ofNat 64 proofOff, 16)]
  own : ∀ p, σ'.own p → c.σ.own p ∨ (c.m0.dmem.get? p).isNone ∨
    InRange (c.ps + BitVec.ofNat 64 proofOff) 16 p ∨ InRegions c.old p
  swap : LiveSwap c.σ σ' c.old (pv.block 1)
  moved : Moved n c.σ σ' c.m0 d c.old (pv.block 1)
  fs : FsAt d.dmem c.ps s'
  vec : BytesVecAt σ' d.dmem (c.ps + BitVec.ofNat 64 proofOff) pv c.proof
  room : c.proof.length + nb ≤ pv.cap.toNat
  openings : OpenAt c σ' d.dmem
  slotsLen : c.h.slots.length = c.openings.length
  disj : Disjoint ((c.ps, psSize) :: { c.h with proof := pv }.blocks)
  stkApart : ∀ b ∈ pv.block 1, Apart (stackRegion c.m0 n).1 (stackRegion c.m0 n).2 b.1 b.2

omit [Kraken.Labels] in
/-- `PushMid` reads the machine state's memory only. -/
theorem PushMid.congr [Kraken.Labels] {c : PsCall} {n : Nat} {s' : Sponge} {nb : Nat} {σ' : RtState}
    {pv : VecHdr} {d d' : MachineData} (h : d'.dmem = d.dmem) (hm : PushMid c n s' nb σ' pv d) :
    PushMid c n s' nb σ' pv d' where
  kept := by rw [h]; exact hm.kept
  frame := by rw [h]; exact hm.frame
  inv := by rw [h]; exact hm.inv
  liveApart := by rw [h]; exact hm.liveApart
  got := by rw [h]; exact hm.got
  threads := hm.threads
  vecNO := hm.vecNO
  own := hm.own
  swap := hm.swap
  moved := hm.moved.imp id fun hh b hb => ⟨by rw [h]; exact (hh b hb).1, (hh b hb).2⟩
  fs := by rw [h]; exact hm.fs
  vec := by rw [h]; exact hm.vec
  room := hm.room
  openings := by rw [h]; exact hm.openings
  slotsLen := hm.slotsLen
  disj := hm.disj
  stkApart := hm.stkApart

/-- What a run may write before the proof grows: the scratch stack and the Fiat-Shamir state. -/
abbrev Fine (c : PsCall) (n : Nat) (p : BitVec 64) : Prop := scratch c.m0 n p ∨ InRange c.ps stateSize p

section
variable {c : PsCall} {n : Nat} {extra : List Region} {s' : Sponge} {nb : Nat}

omit [Kraken.Labels] in
/-- Part of a range is apart from what the range is apart from. -/
theorem Apart.off {a b : BitVec 64} {n m o k : Nat} (h : Apart a n b m) (hnw : NoWrap b m)
    (hle : o + k ≤ m) (hk : 0 < k) : Apart a n (b + BitVec.ofNat 64 o) k := by
  unfold Apart NoWrap at *
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

omit [Kraken.Labels] in
/-- The openings' blocks are among the `ProverState`'s. -/
theorem PsCall.oblock_mem {c : PsCall} {q : Region} (hq : q ∈ c.oblocks) : q ∈ c.h.blocks := by
  simp only [PsCall.oblocks, PsHeap.blocks, List.mem_append] at hq ⊢
  rcases hq with hq | hq
  · exact .inl (.inr hq)
  · exact .inr hq

/-- What `Fine` covers is neither of the `ProverState`'s two `Vec` headers nor in its blocks. -/
theorem PsPre.not_fine (he : PsPre c n extra) {p : BitVec 64} (hp : Fine c n p) :
    ¬InRange (c.ps + BitVec.ofNat 64 proofOff) vecSize p ∧
      ¬InRange (c.ps + BitVec.ofNat 64 openingsOff) vecSize p ∧
      ∀ b ∈ c.h.blocks, ¬InRange b.1 b.2 p := by
  have nP := he.nP
  have nS := he.stk_apart.1
  have aSP := he.aSP
  have hPS : psSize = 288 := rfl
  have hVS : vecSize = 24 := rfl
  have hSS : stateSize = 240 := rfl
  have hPO : proofOff = 240 := rfl
  have hOO : openingsOff = 264 := rfl
  have nO : ∀ o, o + vecSize ≤ psSize → NoWrap (c.ps + BitVec.ofNat 64 o) vecSize := fun o ho =>
    NoWrap.shift nP ho (by decide)
  rcases hp with hp | hp
  · obtain ⟨j, hj, rfl⟩ := InRange.exists (PsPre.scratch_stk hp)
    exact ⟨not_inRange_of_apart (Apart.off aSP nP (by decide) (by decide)) nS (nO _ (by decide)) hj,
      not_inRange_of_apart (Apart.off aSP nP (by decide) (by decide)) nS (nO _ (by decide)) hj,
      fun b hb => not_inRange_of_apart (he.aSB b hb) nS (he.psBlocks b hb).2 hj⟩
  · obtain ⟨j, hj, rfl⟩ := InRange.exists hp
    exact ⟨not_inRange_off nP (by omega) (by decide) (.inl (by omega)),
      not_inRange_off nP (by omega) (by decide) (.inl (by omega)),
      fun b hb => not_inRange_of_apart (he.psBlocks b hb).1 nP (he.psBlocks b hb).2 (by omega)⟩

/-- **Before the proof grows**: where memory changed only where `Fine`, the runtime at the entry's
state, the proof's `Vec` and the openings as at the entry. -/
theorem PsPre.fine (he : PsPre c n extra) {d : DataMem} (hk : Kept c.m0.dmem d)
    (hso : SameOutside c.m0.dmem d (Fine c n)) :
    c.rt.Inv c.σ d ∧ LiveApart c.σ d ∧ GotSlots c.σ d ∧
      BytesVecAt c.σ d (c.ps + BitVec.ofNat 64 proofOff) c.h.proof c.proof ∧ OpenAt c c.σ d := by
  have hrt := he.2.2.1
  have hnf := fun p (hp : Fine c n p) => he.not_fine hp
  refine ⟨c.rt.inv_frame c.σ _ _ hrt.2.1 fun p hp => hso p fun h => ?_,
    LibcWitness.LiveApart.kept hrt.2.2.1 hk,
    he.got_keep hrt.2.2.2.2.1 (hso.mono fun p hp =>
      hp.imp PsPre.scratch_stk fun h => InRange.mono h (by decide)),
    BytesVecAt.keep_proof he.ps.2.1 hk hso fun p hp =>
      ⟨(hnf p hp).1, fun b hb => (hnf p hp).2.2 b (PsPre.old_mem b hb)⟩,
    OpenAt.keep he.open0 hk hso fun p hp =>
      ⟨(hnf p hp).2.1, fun b hb => (hnf p hp).2.2 b (PsCall.oblock_mem hb)⟩⟩
  rcases h with h | h
  · exact he.stkNO p (PsPre.scratch_stk h) hp
  · obtain ⟨j, hj, rfl⟩ := InRange.exists h
    exact he.psNO j (by simp only [stateSize, psSize] at hj ⊢; omega) hp

/-- The proof's header is none of the runtime's. -/
theorem PsPre.vecNO (he : PsPre c n extra) : NotOwned c.σ [(c.ps + BitVec.ofNat 64 proofOff, 16)] :=
  fun p ⟨r, hr, hin⟩ hown => by
    rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨j, hj, rfl⟩ := InRange.exists hin
    rw [addr_add] at hown
    exact he.psNO _ (by simp only [proofOff, psSize] at hj ⊢; omega) hown

/-- **With room**: memory changed only where `Fine`, the state of `s'`, and `nb` bytes free; the
runtime and the proof's `Vec` as at the entry. -/
theorem push_room (he : PsPre c n extra) {d : MachineData} (hk : Kept c.m0.dmem d.dmem)
    (hso : SameOutside c.m0.dmem d.dmem (Fine c n)) (hfs : FsAt d.dmem c.ps s')
    (hroom : c.proof.length + nb ≤ c.h.proof.cap.toNat) :
    PushMid c n s' nb c.σ c.h.proof d := by
  obtain ⟨hinv, hla, hgot, hvec, hopen⟩ := he.fine hk hso
  exact {
    kept := hk
    frame := hso.mono fun p hp => hp.elim (fun h => .inr (.inl h))
      fun h => .inr (.inr (.inl (.inl (InRange.mono h (by decide)))))
    inv := hinv
    liveApart := hla
    got := hgot
    threads := ⟨rfl, rfl⟩
    vecNO := he.vecNO
    own := fun p hp => .inl hp
    swap := fun b => ⟨fun h => by
        by_cases hb : b ∈ c.old
        · exact .inr hb
        · exact .inl ⟨h, hb⟩,
      fun h => h.elim (·.1) fun hb => (he.ps.2.1.2.1 b hb).1⟩
    moved := .inl rfl
    fs := hfs
    vec := hvec
    room := hroom
    openings := hopen
    slotsLen := he.ps.2.2.2.2.1
    disj := by simpa using he.ps.2.2.2.2.2.2
    stkApart := fun b hb => he.aSB b (PsPre.old_mem b hb) }

/-- **The call of `do_reserve_and_handle`** on the proof's `Vec` (RDI its `RawVecInner`, RSI the
proof's length), from `d1`, where memory changed only where `Fine`, with `Sr` bytes of stack inside
the caller's: its precondition. -/
theorem reserve_pre (he : PsPre c n extra) {Sr : Nat} {d1 : MachineData}
    (hk : Kept c.m0.dmem d1.dmem) (hso : SameOutside c.m0.dmem d1.dmem (Fine c n))
    (hdf : d1.df = false) (h1 : Sr ≤ (rspOf d1).toNat) (h2 : (rspOf d1).toNat + 8 ≤ 2 ^ 64)
    (hin : ∀ p, scratchRet d1 Sr p → InRange (stackRegion c.m0 n).1 (stackRegion c.m0 n).2 p)
    (hrdi : reg d1 .rdi = c.ps + BitVec.ofNat 64 proofOff)
    (hrsi : (reg d1 .rsi).toNat = c.proof.length) :
    ReservePreFor 1 1 false c.rt Sr c.σ c.h.proof d1 := by
  obtain ⟨hinv, hla, hgot, hvec, -⟩ := he.fine hk hso
  have nP := he.nP
  have nS := he.stk_apart.1
  have aSP := he.aSP
  have hPO : proofOff = 240 := rfl
  have hPS : psSize = 288 := rfl
  have hstkN := he.stk_toNat
  -- the callee's stack is the caller's
  have hinS : (stackRegion c.m0 n).1.toNat ≤ (rspOf d1 - BitVec.ofNat 64 Sr).toNat ∧
      (rspOf d1 - BitVec.ofNat 64 Sr).toNat + (Sr + 8) ≤ (stackRegion c.m0 n).1.toNat +
        (stackRegion c.m0 n).2 := by
    have hr : (rspOf d1 - BitVec.ofNat 64 Sr).toNat = (rspOf d1).toNat - Sr := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hlo := hin (rspOf d1 - BitVec.ofNat 64 Sr) (by unfold scratchRet InRange; simp)
    have hhi := hin _ (inRange_add (rspOf d1 - BitVec.ofNat 64 Sr) (j := Sr + 7) (by omega))
    unfold NoWrap at nS
    rw [inRange_iff nS] at hlo hhi
    rw [toNat_add_ofNat _ _ (by omega), hr] at hhi
    rw [hr] at hlo ⊢
    omega
  refine ⟨hdf, ⟨⟨h1, h2, fun i hi => hk _ (he.stk_mapped (hin _ (inRange_add _ hi)))⟩, hinv, hla,
      fun p h => he.stkNO p (hin p h), hgot, fun l hl i hi h => he.stkGot l hl i hi (hin _ h)⟩,
    ?_, ?_, hvec.2.1, (fun h => nomatch h), ?_, ?_, ?_⟩
  · rw [hrdi]
    exact ⟨hvec.1.1, hvec.1.2.1⟩
  · rw [hrsi]
    exact hvec.1.2.2.2
  · rw [hrdi]
    have hpsN : (c.ps + BitVec.ofNat 64 proofOff).toNat = c.ps.toNat + 240 :=
      toNat_add_ofNat _ _ (by unfold NoWrap at nP; omega)
    have hold : Disjoint c.old := Disjoint.sublist ((List.sublist_append_left _ _).cons _) he.disj0
    have hP : ∀ b ∈ c.old, Apart c.ps psSize b.1 b.2 ∧ NoWrap b.1 b.2 :=
      fun b hb => he.psBlocks b (PsPre.old_mem b hb)
    have hSB : ∀ b ∈ c.old, Apart (stackRegion c.m0 n).1 (stackRegion c.m0 n).2 b.1 b.2 :=
      fun b hb => he.aSB b (PsPre.old_mem b hb)
    unfold Apart at aSP
    unfold NoWrap at nP nS
    simp only [stackRegion] at aSP nS hSB hinS
    refine Disjoint.cons ?_ (fun r hr => ?_) (Disjoint.cons ?_ (fun b hb => ?_) hold)
    · unfold NoWrap
      dsimp only
      omega
    · rcases List.mem_cons.mp hr with rfl | hr
      · unfold Apart
        simp only [stackRegion]
        omega
      · have := (hP r hr).1
        unfold Apart at this ⊢
        dsimp only
        omega
    · unfold NoWrap
      simp only [stackRegion]
      omega
    · have := hSB b hb
      unfold Apart at this ⊢
      simp only [stackRegion]
      omega
  · rw [hrdi]
    exact he.vecNO
  · intro l hl i hi h
    rw [hrdi] at h
    exact he.gotPs l hl i hi (InRange.of_off h (by decide) nP)

/-- The proof's capacity, pointer and length, as an environment over the `ProverState` (region 1)
loads them. -/
theorem vec_loads {c : PsCall} {σ : RtState} {hv : VecHdr} {E : Env}
    (h : BytesVecAt σ E.mem0 (c.ps + BitVec.ofNat 64 proofOff) hv c.proof) (hb : E.base 1 = c.ps) :
    E.load 1 240 8 = hv.cap ∧ E.load 1 248 8 = hv.ptr ∧
      E.load 1 256 8 = BitVec.ofNat 64 c.proof.length := by
  obtain ⟨⟨h0, h8, h16, -⟩, -⟩ := h
  have e0 : c.ps + BitVec.ofNat 64 proofOff = E.base 1 + BitVec.ofNat 64 240 := by rw [hb]
  have e8 : c.ps + BitVec.ofNat 64 proofOff + 8#64 = E.base 1 + BitVec.ofNat 64 248 := by
    rw [hb, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
  have e16 : c.ps + BitVec.ofNat 64 proofOff + 16#64 = E.base 1 + BitVec.ofNat 64 256 := by
    rw [hb, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
  rw [e0] at h0
  rw [e8] at h8
  rw [e16] at h16
  refine ⟨?_, ?_, load_of_wordAt h16⟩
  · rw [load_of_wordAt h0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [load_of_wordAt h8, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The proof's block after the run: the old block, or one handed out of the runtime's bytes,
unmapped bytes or the old block. -/
theorem PushMid.handed {σ' : RtState} {pv : VecHdr} {d : MachineData}
    (hm : PushMid c n s' nb σ' pv d) :
    ∀ b ∈ pv.block 1, ∀ i < b.2, c.σ.own (b.1 + BitVec.ofNat 64 i) ∨
      (c.m0.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨ InRegions c.old (b.1 + BitVec.ofNat 64 i) := by
  rcases hm.moved with heq | hh
  · exact fun b hb i hi => .inr (.inr ⟨b, by rw [← heq]; exact hb, inRange_add b.1 hi⟩)
  · exact fun b hb i hi => ((hh b hb).2.2 i hi).1

/-- **The proof's block after the run is apart from a region clear of the runtime.** -/
theorem PushMid.apart_clear (he : PsPre c n extra) {σ' : RtState} {pv : VecHdr} {d : MachineData}
    (hm : PushMid c n s' nb σ' pv d) {q : Region} (hq : Clear c q) (hq0 : 0 < q.2) :
    ∀ b ∈ pv.block 1, Apart b.1 b.2 q.1 q.2 := fun b hb => by
  have hnw : NoWrap b.1 b.2 := (hm.vec.2.1 b hb).2.2
  exact he.apart (Kept.refl _) hq hq0 (VecHdr.pos_of_mem hb (by decide)) hnw (hm.handed b hb)

/-- What the tail writes after the run with room for `bs`: the scratch stack, the proof's length,
the bytes after the proof's. -/
abbrev TailW (c : PsCall) (n : Nat) (pv : VecHdr) (nb : Nat) (p : BitVec 64) : Prop :=
  scratch c.m0 n p ∨ InRange (c.ps + BitVec.ofNat 64 (proofOff + 16)) 8 p ∨
    InRange (pv.ptr + BitVec.ofNat 64 c.proof.length) nb p

/-- **The bytes pushed**: from the run with room for `bs`, the tail stores `bs` after the proof's
bytes and the length increased by `|bs|`, writing only `TailW`, and returns with the callee-saved
registers: the proof grown by `bs` (`ProofGrown`). -/
theorem PushMid.done (he : PsPre c n extra) {bs : List UInt8} {σ' : RtState} {pv : VecHdr}
    {d d' : MachineData} (hm : PushMid c n s' bs.length σ' pv d) (hnb : 0 < bs.length)
    (hk : Kept d.dmem d'.dmem) (hso : SameOutside d.dmem d'.dmem (TailW c n pv bs.length))
    (hlen : WordAt d'.dmem (c.ps + BitVec.ofNat 64 proofOff + 16#64) 8 (c.proof ++ bs).length)
    (hbs : BytesAt d'.dmem (pv.ptr + BitVec.ofNat 64 c.proof.length) bs)
    (hreg : ∀ r, calleeSaved r = true → d'.regs.get64 r = c.m0.regs.get64 r)
    (hdf : d'.df = false) :
    ProofGrown c.rt n c.σ c.ps c.h (fun _ ↦ False) s' (c.proof ++ bs) c.openings c.m0 d' := by
  have nP := he.nP
  have nS := he.stk_apart.1
  have hPS : psSize = 288 := rfl
  have hPO : proofOff = 240 := rfl
  have hOO : openingsOff = 264 := rfl
  have hVS : vecSize = 24 := rfl
  have hSS : stateSize = 240 := rfl
  obtain ⟨hhdr, hblk, hbytes⟩ := hm.vec
  have hroom := hm.room
  have hpvb := VecHdr.block_of_lt (size := 1) (show c.proof.length < pv.cap.toNat by omega)
  have hpvL := hblk _ (by rw [hpvb]; exact List.mem_singleton_self _)
  have nwB : NoWrap pv.ptr pv.cap.toNat := by simpa using hpvL.2.2
  have hpvLive : (pv.ptr, 1 * pv.cap.toNat) ∈ σ'.live :=
    (hm.swap _).mpr (.inr (by rw [hpvb]; exact List.mem_singleton_self _))
  have hmemB : (pv.ptr, 1 * pv.cap.toNat) ∈ ({ c.h with proof := pv } : PsHeap).blocks := by
    simp [PsHeap.blocks, hpvb]
  have aPB : Apart c.ps psSize pv.ptr pv.cap.toNat := by
    simpa only [Nat.one_mul] using Disjoint.head_apart hm.disj _ hmemB
  have aSB : Apart (stackRegion c.m0 n).1 (stackRegion c.m0 n).2 pv.ptr pv.cap.toNat := by
    have := hm.stkApart _ (by rw [hpvb]; exact List.mem_singleton_self _)
    dsimp only at this
    rwa [Nat.one_mul] at this
  -- `TailW` lies in the stack, the `ProverState`'s length word, or the proof's block.
  have hW : ∀ p, TailW c n pv bs.length p →
      InRange (stackRegion c.m0 n).1 (stackRegion c.m0 n).2 p ∨
        (∃ j, 256 ≤ j ∧ j < 264 ∧ p = c.ps + BitVec.ofNat 64 j) ∨ InRange pv.ptr pv.cap.toNat p :=
    fun p hp => by
      rcases hp with h | h | h
      · exact .inl (PsPre.scratch_stk h)
      · obtain ⟨j, hj, rfl⟩ := InRange.exists h
        exact .inr (.inl ⟨256 + j, by omega, by omega, by rw [addr_add]⟩)
      · exact .inr (.inr (InRange.of_off h (by omega) nwB))
  -- A byte of the `ProverState` off its length word, of a region apart from the stack, the
  -- `ProverState` and the proof's block, is not written.
  have nWps : ∀ {j}, j < psSize → (j < 256 ∨ 264 ≤ j) →
      ¬TailW c n pv bs.length (c.ps + BitVec.ofNat 64 j) := fun hj hj' h => by
    rcases hW _ h with h | ⟨i, h1, h2, he'⟩ | h
    · exact not_inRange_of_apart (Apart.symm he.aSP) nP nS hj h
    · have := congrArg BitVec.toNat he'
      rw [toNat_add_ofNat _ _ (by unfold NoWrap at nP; omega),
        toNat_add_ofNat _ _ (by unfold NoWrap at nP; omega)] at this
      omega
    · exact not_inRange_of_apart aPB nP nwB hj h
  have nWB : ∀ {b : BitVec 64} {m : Nat}, NoWrap b m →
      Apart b m (stackRegion c.m0 n).1 (stackRegion c.m0 n).2 → Apart b m c.ps psSize →
      Apart b m pv.ptr pv.cap.toNat → ∀ i < m, ¬TailW c n pv bs.length (b + BitVec.ofNat 64 i) :=
    fun hnw h1 h2 h3 i hi h => by
      rcases hW _ h with h | ⟨j, -, hj, he'⟩ | h
      · exact not_inRange_of_apart h1 hnw nS hi h
      · exact not_inRange_of_apart h2 hnw nP hi (he' ▸ inRange_add c.ps (by omega))
      · exact not_inRange_of_apart h3 hnw nwB hi h
  -- The runtime's bytes are not written.
  have nOwn : ∀ p, σ'.own p → ¬TailW c n pv bs.length p := fun p ho h => by
    rcases hW p h with h | ⟨j, h1, h2, rfl⟩ | h
    · rcases hm.own p ho with h' | h' | h' | ⟨r, hr, h'⟩
      · exact he.stkNO p h h'
      · have := he.stk_mapped h
        rw [Option.isNone_iff_eq_none.mp h'] at this
        cases this
      · obtain ⟨i, hi, rfl⟩ := InRange.exists h
        exact not_inRange_of_apart (Apart.off he.aSP nP (by decide) (by decide)) nS
          (NoWrap.shift nP (by decide) (by decide)) hi h'
      · obtain ⟨i, hi, rfl⟩ := InRange.exists h
        exact not_inRange_of_apart (he.aSB r (PsPre.old_mem r hr)) nS
          (he.psBlocks r (PsPre.old_mem r hr)).2 hi h'
    · rcases hm.own _ ho with h' | h' | h' | ⟨r, hr, h'⟩
      · exact he.psNO j (by omega) h'
      · have := he.psMap j (by omega)
        rw [Option.isNone_iff_eq_none.mp h'] at this
        cases this
      · exact not_inRange_off nP (by omega) (by decide) (.inr (by omega)) h'
      · exact not_inRange_of_apart (he.psBlocks r (PsPre.old_mem r hr)).1 nP
          (he.psBlocks r (PsPre.old_mem r hr)).2 (by omega) h'
    · obtain ⟨i, hi, rfl⟩ := InRange.exists h
      exact hm.liveApart.1 _ hpvLive i (by simpa using hi) ho
  have hoB : ∀ q ∈ c.oblocks, Apart q.1 q.2 pv.ptr pv.cap.toNat := fun q hq => by
    have hq' : q ∈ ({ c.h with proof := pv } : PsHeap).blocks := by
      simp only [PsCall.oblocks, PsHeap.blocks, List.mem_append] at hq ⊢
      exact hq.elim (fun h => .inl (.inr h)) .inr
    have hpw := (List.pairwise_cons.mp hm.disj.2).2
    simp only [PsHeap.blocks, List.append_assoc] at hpw
    have := (List.pairwise_append.mp hpw).2.2 _ (by rw [hpvb]; exact List.mem_singleton_self _) q
      (by simpa [PsCall.oblocks] using hq)
    simpa only [Nat.one_mul] using Apart.symm this
  have hopen : OpenAt c σ' d'.dmem := OpenAt.keep hm.openings hk hso fun p hp => by
    refine ⟨fun h => ?_, fun q hq h => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := InRange.exists h
      rw [addr_add] at hp
      exact nWps (by omega) (.inr (by omega)) hp
    · obtain ⟨hnwq, -, -, -⟩ := he.clear_oblock hq
      obtain ⟨i, hi, rfl⟩ := InRange.exists h
      exact nWB hnwq (Apart.symm (he.aSB q (PsCall.oblock_mem hq)))
        (Apart.symm (he.psBlocks q (PsCall.oblock_mem hq)).1) (hoB q hq) i hi hp
  refine ⟨σ', pv, ⟨⟨hreg, fun p _ h => (hm.kept.trans hk) p h⟩,
    c.rt.inv_frame σ' _ _ hm.inv fun p hp => hso p (nOwn p hp),
    LibcWitness.LiveApart.kept hm.liveApart hk, (hm.frame.trans hso).mono fun p hp => ?_,
    fun p hp => ?_, ⟨LibcWitness.GotSlots.frame hm.got fun l hl i hi => hso _ fun h => ?_, hm.threads⟩⟩,
    ⟨FsAt.keep hm.fs hso fun i hi => nWps (by omega) (.inl (by omega)),
      ⟨⟨WordAt.keep hhdr.1 hso fun i hi => by
          rw [addr_add]; exact nWps (by omega) (.inl (by omega)),
        WordAt.keep hhdr.2.1 hso fun i hi => by
          rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add, addr_add]
          exact nWps (by omega) (.inl (by omega)),
        hlen, by rw [List.length_append]; exact hroom⟩, BlocksLive.keep hblk hk,
        BytesAt.append (BytesAt.keep hbytes hso fun i hi h => ?_) hbs⟩,
      hopen.1, hopen.2.1, hm.slotsLen, hopen.2.2, hm.disj⟩,
    hm.swap, hm.moved.imp id fun hh b hb => ⟨fun i hi => hk _ ((hh b hb).1 i hi), (hh b hb).2⟩,
    ?_, ?_, hdf⟩
  · -- what the run wrote
    rcases hp with hp | h | h | h
    · exact hp
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (.inl (InRange.of_off h (by omega) nP))))
    · obtain ⟨i, hi, rfl⟩ := InRange.exists (InRange.of_off h (by omega) nwB)
      rcases hm.moved with heq | hh
      · have hmem : (pv.ptr, 1 * pv.cap.toNat) ∈ c.old := by
          rw [← heq, hpvb]
          exact List.mem_singleton_self _
        exact .inr (.inr (.inl (.inr (.inl ⟨_, hmem, by simpa only [Nat.one_mul] using inRange_add pv.ptr hi⟩))))
      · rcases ((hh _ (by rw [hpvb]; exact List.mem_singleton_self _)).2.2 i (by simpa using hi)).1
          with h' | h' | h'
        · exact .inl h'
        · exact .inr (.inr (.inr h'))
        · exact .inr (.inr (.inl (.inr (.inl h'))))
  · rcases hm.own p hp with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (InRange.of_off h (by decide) nP)))
    · exact .inr (.inr (.inr (.inl h)))
  · rcases hW _ h with h | ⟨j, -, hj, he'⟩ | h
    · exact he.stkGot l hl i hi h
    · exact he.gotPs l hl i hi (he' ▸ inRange_add c.ps (by omega))
    · exact hm.got.2.1 _ hpvLive l hl i hi (by simpa only [Nat.one_mul] using h)
  · -- the proof's bytes are below the pushed ones
    have hiC : i < pv.cap.toNat := by omega
    change TailW c n pv bs.length (pv.ptr + BitVec.ofNat 64 i) at h
    rcases h with h | h | h
    · exact not_inRange_of_apart (Apart.symm aSB) nwB nS hiC (PsPre.scratch_stk h)
    · obtain ⟨j, hj, he'⟩ := InRange.exists h
      exact not_inRange_of_apart (Apart.symm aPB) nwB nP hiC
        (by rw [he', addr_add]; exact inRange_add c.ps (by omega))
    · change (pv.ptr + BitVec.ofNat 64 i - (pv.ptr + BitVec.ofNat 64 c.proof.length)).toNat < _ at h
      unfold NoWrap at nwB
      rw [BitVec.toNat_sub, toNat_add_ofNat _ i (by omega),
        toNat_add_ofNat _ c.proof.length (by omega)] at h
      omega
  · -- the runtime owns none of the `ProverState`
    rintro p ⟨r, hr, hin⟩ hown
    rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨j, hj, rfl⟩ := InRange.exists hin
    rcases hm.own _ hown with h | h | h | ⟨r, hr, h⟩
    · exact he.psNO j hj h
    · have := he.psMap j hj
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
    · exact hm.vecNO _ ⟨_, List.mem_singleton_self _, h⟩ hown
    · exact not_inRange_of_apart (he.psBlocks r (PsPre.old_mem r hr)).1 nP
        (he.psBlocks r (PsPre.old_mem r hr)).2 hj h
  · -- the stack apart from the `ProverState` and its blocks
    refine Disjoint.cons nS (fun r hr => ?_) hm.disj
    rcases List.mem_cons.mp hr with rfl | hr
    · exact he.aSP
    · simp only [PsHeap.blocks, List.append_assoc, List.mem_append] at hr
      rcases hr with hr | hr
      · exact hm.stkApart r hr
      · exact he.aSB r (by simp only [PsHeap.blocks, List.append_assoc, List.mem_append]; exact .inr hr)


/-! ## The same, for a run that may release the proof's old block -/

/-- What a run on the `ProverState` may release: the runtime's bytes and the proof's old block (`grow_one`
frees it when the proof grows). -/
abbrev PsRel (c : PsCall) : BitVec 64 → Prop := fun p => c.σ.own p ∨ InRegions c.old p


namespace PsPre

variable (he : PsPre c n extra)
include he

/-- A byte the runtime owned, unmapped after a run that kept the entry's memory mapped, or of the
proof's old block, is in no region clear of the runtime. -/
theorem out_rt {d : DataMem} (hk : KeptRel (rtRel (PsRel c)) c.m0.dmem d) {q : Region} (hq : Clear c q) {p : BitVec 64}
    (hp : c.σ.own p ∨ (d.get? p).isNone ∨ InRegions c.old p) : ¬InRange q.1 q.2 p := by
  intro h
  obtain ⟨hnw, hmap, hno, hold⟩ := hq
  obtain ⟨i, hi, rfl⟩ := InRange.exists h
  rcases hp with hp | hp | ⟨r, hr, hp⟩
  · exact hno i hi hp
  · rcases hk.isNoneRt hp with h | h
    · rcases h with h | ⟨r, hr, h⟩
      · exact hno i hi h
      · exact not_inRange_of_apart (hold r hr) hnw (he.psBlocks r (old_mem r hr)).2 hi h
    · have := hmap i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      exact absurd this (by decide)
  · exact not_inRange_of_apart (hold r hr) hnw (he.psBlocks r (old_mem r hr)).2 hi hp

/-- **A block handed out** of the runtime's bytes, unmapped bytes or the old block is apart from
a region clear of the runtime. -/
theorem apart_rt {d : DataMem} (hk : KeptRel (rtRel (PsRel c)) c.m0.dmem d) {q : Region} (hq : Clear c q)
    (hq0 : 0 < q.2) {b : Region} (hb0 : 0 < b.2) (hnw : NoWrap b.1 b.2)
    (hby : ∀ i < b.2, c.σ.own (b.1 + BitVec.ofNat 64 i) ∨
      (d.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨ InRegions c.old (b.1 + BitVec.ofNat 64 i)) :
    Apart b.1 b.2 q.1 q.2 :=
  apart_of_bytes hb0 hq0 hnw fun i hi => he.out_rt hk hq (hby i hi)

end PsPre

/-- **The run with room for `nb` bytes**, with `n` bytes of stack: the runtime at `σ'`, the proof's
`Vec` (capacity and pointer `pv`) holding the proof with `nb` bytes free, the state of `s'`, the
rest of the `ProverState` as at the entry; the runtime's GOT slots in place, its threads the
entry's, the proof's header none of the runtime's, the proof's block apart from the stack. -/
structure PushMidRt (c : PsCall) (n : Nat) (s' : Sponge) (nb : Nat) (σ' : RtState) (pv : VecHdr)
    (d : MachineData) : Prop where
  kept : KeptRel (rtRel (PsRel c)) c.m0.dmem d.dmem
  frame : SameOutside c.m0.dmem d.dmem (PsX c n)
  inv : c.rt.Inv σ' d.dmem
  liveApart : LiveApart σ' d.dmem
  got : GotSlots σ' d.dmem
  threads : SameThreads c.σ σ'
  vecNO : NotOwned σ' [(c.ps + BitVec.ofNat 64 proofOff, 16)]
  own : ∀ p, σ'.own p → c.σ.own p ∨ (c.m0.dmem.get? p).isNone ∨
    InRange (c.ps + BitVec.ofNat 64 proofOff) 16 p ∨ InRegions c.old p
  swap : LiveSwap c.σ σ' c.old (pv.block 1)
  moved : Moved n c.σ σ' c.m0 d c.old (pv.block 1)
  fs : FsAt d.dmem c.ps s'
  vec : BytesVecAt σ' d.dmem (c.ps + BitVec.ofNat 64 proofOff) pv c.proof
  room : c.proof.length + nb ≤ pv.cap.toNat
  openings : OpenAt c σ' d.dmem
  slotsLen : c.h.slots.length = c.openings.length
  disj : Disjoint ((c.ps, psSize) :: { c.h with proof := pv }.blocks)
  stkApart : ∀ b ∈ pv.block 1, Apart (stackRegion c.m0 n).1 (stackRegion c.m0 n).2 b.1 b.2

omit [Kraken.Labels] in
/-- `PushMidRt` reads the machine state's memory only. -/
theorem PushMidRt.congr [Kraken.Labels] {c : PsCall} {n : Nat} {s' : Sponge} {nb : Nat} {σ' : RtState}
    {pv : VecHdr} {d d' : MachineData} (h : d'.dmem = d.dmem) (hm : PushMidRt c n s' nb σ' pv d) :
    PushMidRt c n s' nb σ' pv d' where
  kept := by rw [h]; exact hm.kept
  frame := by rw [h]; exact hm.frame
  inv := by rw [h]; exact hm.inv
  liveApart := by rw [h]; exact hm.liveApart
  got := by rw [h]; exact hm.got
  threads := hm.threads
  vecNO := hm.vecNO
  own := hm.own
  swap := hm.swap
  moved := hm.moved.imp id fun hh b hb => ⟨by rw [h]; exact (hh b hb).1, (hh b hb).2⟩
  fs := by rw [h]; exact hm.fs
  vec := by rw [h]; exact hm.vec
  room := hm.room
  openings := by rw [h]; exact hm.openings
  slotsLen := hm.slotsLen
  disj := hm.disj
  stkApart := hm.stkApart


/-- The run with room, as one that may have released the proof's old block. -/
theorem PushMid.toRt {c : PsCall} {n : Nat} {s' : Sponge} {nb : Nat} {σ' : RtState} {pv : VecHdr}
    {d : MachineData} (h : PushMid c n s' nb σ' pv d) : PushMidRt c n s' nb σ' pv d :=
  { h with kept := h.kept.toRel }

/-- **After `do_reserve_and_handle`** (`ReservePostFor`) called as `reserve_pre` says, asked for
`nb` bytes (RDX), with the state of `s'`: the run with room for them. -/
theorem push_grow_rt (he : PsPre c n extra) {Sr : Nat} {d1 d2 : MachineData}
    (hk : Kept c.m0.dmem d1.dmem) (hso : SameOutside c.m0.dmem d1.dmem (Fine c n))
    (hfs : FsAt d1.dmem c.ps s')
    (hsc0 : ∀ p, scratch d1 Sr p → scratch c.m0 n p)
    (hrdi : reg d1 .rdi = c.ps + BitVec.ofNat 64 proofOff)
    (hrsi : (reg d1 .rsi).toNat = c.proof.length) (hrdx : (reg d1 .rdx).toNat = nb) (hnb : 0 < nb)
    (hpost : ReservePostFor 1 1 c.rt Sr c.σ c.h.proof d1 d2) :
    ∃ σ' pv, PushMidRt c n s' nb σ' pv d2 := by
  have hsc : ∀ p, scratch d1 Sr p → InRange (stackRegion c.m0 n).1 (stackRegion c.m0 n).2 p :=
    fun p h => PsPre.scratch_stk (hsc0 p h)
  obtain ⟨-, -, -, hvec1, hopen1⟩ := he.fine hk hso
  obtain ⟨σ', pv, hrp, hraw2, hroom, -, -, hbl2, hby2, hlive2, hmoved, hvno, -, -⟩ := hpost
  have hinv := hrp.inv
  have hla := hrp.apart
  have hso2 := hrp.frame
  have hown := hrp.owns
  have hgot := hrp.got
  have nP := he.nP
  have nS := he.stk_apart.1
  have hPO : proofOff = 240 := rfl
  have hPS : psSize = 288 := rfl
  have hso2' : SameOutside d1.dmem d2.dmem (fun p => c.σ.own p ∨ scratch d1 Sr p ∨
      (InRange (c.ps + BitVec.ofNat 64 proofOff) 16 p ∨ InRegions c.old p) ∨
      (d1.dmem.get? p).isNone) := by
    rw [← hrdi]
    exact hso2
  -- the bytes the call keeps
  have nR : ∀ p, (c.m0.dmem.get? p).isSome → ¬c.σ.own p →
      ¬InRange (stackRegion c.m0 n).1 (stackRegion c.m0 n).2 p →
      ¬InRange (c.ps + BitVec.ofNat 64 proofOff) 16 p → ¬InRegions c.old p →
      ¬(c.σ.own p ∨ scratch d1 Sr p ∨
        (InRange (c.ps + BitVec.ofNat 64 proofOff) 16 p ∨ InRegions c.old p) ∨
        (d1.dmem.get? p).isNone) := by
    intro p hmap hno hst hg hold h
    rcases h with h | h | (h | h) | h
    · exact hno h
    · exact hst (hsc p h)
    · exact hg h
    · exact hold h
    · have := hk p hmap
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at this
      exact absurd this (by decide)
  have nRps : ∀ j < psSize, (j < 240 ∨ 256 ≤ j) → ¬(c.σ.own (c.ps + BitVec.ofNat 64 j) ∨
      scratch d1 Sr (c.ps + BitVec.ofNat 64 j) ∨
      (InRange (c.ps + BitVec.ofNat 64 proofOff) 16 (c.ps + BitVec.ofNat 64 j) ∨
        InRegions c.old (c.ps + BitVec.ofNat 64 j)) ∨
      (d1.dmem.get? (c.ps + BitVec.ofNat 64 j)).isNone) :=
    fun j hj hj' => nR _ (he.psMap j hj) (he.psNO j hj)
      (fun h => not_inRange_of_apart (Apart.symm he.aSP) nP nS hj h)
      (not_inRange_off nP hj (by decide) (by omega))
      (fun ⟨r, hr, h⟩ => not_inRange_of_apart (he.psBlocks r (PsPre.old_mem r hr)).1 nP
        (he.psBlocks r (PsPre.old_mem r hr)).2 hj h)
  have hfs2 : FsAt d2.dmem c.ps s' :=
    FsAt.keep hfs hso2' fun i hi =>
      nRps i (by simp only [stateSize] at hi; omega) (.inl (by simp only [stateSize] at hi; omega))
  have hswap : LiveSwap c.σ σ' c.old (pv.block 1) := liveSwap_of_grown he.2.2.1.2.2.1.2.1 hlive2
  have hvec2 : BytesVecAt σ' d2.dmem (c.ps + BitVec.ofNat 64 proofOff) pv c.proof := by
    rw [hrsi] at hby2 hroom
    refine bytesVecAt_of_grown (by rw [← hrdi]; exact hraw2) hbl2 hby2 hvec1.2.2
      (WordAt.keep hvec1.1.2.2.1 hso2' fun i hi => ?_) (by omega)
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add, addr_add]
    exact nRps _ (by omega) (.inr (by omega))
  have hopen2 : OpenAt c σ' d2.dmem := by
    refine (OpenAt.keep_rt hopen1 hso2' fun p hp => ⟨fun h => ?_, fun q hq h => ?_⟩).relive
      fun q hq => (hswap q).mpr
        (.inl ⟨(hopen1.live he.ps.2.2.2.2.1 q hq).1, he.oblock_not_old hq⟩)
    · obtain ⟨j, hj, rfl⟩ := InRange.exists h
      rw [addr_add] at hp
      exact nRps _ (by simp only [openingsOff, vecSize] at hj ⊢; omega)
        (.inr (by simp only [openingsOff] at hj ⊢; omega)) hp
    · obtain ⟨i, hi, rfl⟩ := InRange.exists h
      obtain ⟨hnwq, hmapq, hnoq, holdq⟩ := he.clear_oblock hq
      have hqB := PsCall.oblock_mem hq
      exact nR _ (hmapq i hi) (hnoq i hi)
        (fun h => not_inRange_of_apart (Apart.symm (he.aSB q hqB)) hnwq nS hi h)
        (fun h => not_inRange_of_apart (Apart.symm (he.psBlocks q hqB).1) hnwq nP hi
          (InRange.of_off h (by decide) nP))
        (fun ⟨r, hr, h⟩ => not_inRange_of_apart (holdq r hr) hnwq
          (he.psBlocks r (PsPre.old_mem r hr)).2 hi h) hp
  -- the new block: room for the bytes, apart from what is clear of the runtime
  have hroom' : c.proof.length + nb ≤ pv.cap.toNat := by
    rw [hrdx, hrsi] at hroom
    exact hroom
  refine ⟨σ', pv, ?_⟩
  have hpvb := VecHdr.block_of_lt (size := 1) (show c.proof.length < pv.cap.toNat by omega)
  have hpvL := hvec2.2.1 _ (by rw [hpvb]; exact List.mem_singleton_self _)
  have nwB : NoWrap pv.ptr pv.cap.toNat := by simpa using hpvL.2.2
  have hby : ∀ b ∈ pv.block 1, ∀ i < b.2, c.σ.own (b.1 + BitVec.ofNat 64 i) ∨
      (d1.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨
      InRegions c.old (b.1 + BitVec.ofNat 64 i) := by
    rcases hmoved with heq | hh
    · exact fun b hb i hi => .inr (.inr ⟨b, show b ∈ c.h.proof.block 1 by rw [← heq]; exact hb,
        inRange_add b.1 hi⟩)
    · exact fun b hb i hi => ((hh b hb).2.2 i hi).1
  have hnew : ∀ {q : Region}, Clear c q → 0 < q.2 → Apart pv.ptr pv.cap.toNat q.1 q.2 :=
    fun hq hq0 => by
      have h := he.apart_rt hk.toRel hq hq0 (b := (pv.ptr, 1 * pv.cap.toNat)) (by simp only; omega)
        (by simpa using nwB) (hby _ (by rw [hpvb]; exact List.mem_singleton_self _))
      simpa only [Nat.one_mul] using h
  exact {
    kept := (hk.toRel : KeptRel (rtRel (PsRel c)) _ _).trans_rt
      (RtPostGive.keepGive (Gr := fun p => InRegions c.old p) hrp) (fun _ h => h) fun _ h => .inl h
    frame := (hso.trans hso2').mono fun p hp => by
      rcases hp with (h | h) | h | h | (h | h) | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl (.inl (InRange.mono h (by decide)))))
      · exact .inl h
      · exact .inr (.inl (hsc0 p h))
      · exact .inr (.inr (.inl (.inl (InRange.of_off h (by decide) nP))))
      · exact .inr (.inr (.inl (.inr (.inl h))))
      · exact .inr (.inr (.inr (none_of_kept hk h)))
    inv := hinv
    liveApart := hla
    got := hgot
    threads := hrp.threads
    vecNO := by rw [← hrdi]; exact hvno
    own := fun p hp => by
      rcases hown p hp with h | h | h | h
      · exact .inl h
      · exact .inr (.inl (none_of_kept hk h))
      · exact .inr (.inr (.inl (by rw [← hrdi]; exact h)))
      · exact .inr (.inr (.inr h))
    swap := hswap
    moved := hmoved.imp id fun hh b hb => ⟨(hh b hb).1, (hh b hb).2.1, fun i hi =>
      ⟨((hh b hb).2.2 i hi).1.imp_right (Or.imp_left (none_of_kept hk)), ((hh b hb).2.2 i hi).2.1,
        fun hs => he.out_rt hk.toRel he.clear_stk ((hh b hb).2.2 i hi).1 hs⟩⟩
    fs := hfs2
    vec := hvec2
    room := hroom'
    openings := hopen2
    slotsLen := he.ps.2.2.2.2.1
    disj := by
      rcases hmoved with heq | -
      · have : ({ c.h with proof := pv } : PsHeap).blocks = c.h.blocks := by
          simp only [PsHeap.blocks]
          rw [heq]
        rw [this]
        exact he.ps.2.2.2.2.2.2
      · have h := disj_swap he.disj0 (VecHdr.block_pairwise pv 1 _)
          (fun b hb => by
            rw [hpvb, List.mem_singleton] at hb
            subst hb
            simpa using nwB)
          (fun b hb => by
            rw [hpvb, List.mem_singleton] at hb
            subst hb
            simpa only [Nat.one_mul] using Apart.symm (hnew he.clear_ps (show 0 < psSize by decide)))
          (fun b hb q hq => by
            rw [hpvb, List.mem_singleton] at hb
            subst hb
            simpa only [Nat.one_mul] using hnew (he.clear_oblock hq) (PsCall.oblock_pos hq))
        simpa only [PsHeap.blocks, List.append_assoc] using h
    stkApart := fun b hb => by
      rw [hpvb, List.mem_singleton] at hb
      subst hb
      simpa only [Nat.one_mul] using Apart.symm (hnew he.clear_stk
        (by simp only [stackRegion]; omega)) }

/-- The proof's block after the run: the old block, or one handed out of the runtime's bytes,
unmapped bytes or the old block. -/
theorem PushMidRt.handed {σ' : RtState} {pv : VecHdr} {d : MachineData}
    (hm : PushMidRt c n s' nb σ' pv d) :
    ∀ b ∈ pv.block 1, ∀ i < b.2, c.σ.own (b.1 + BitVec.ofNat 64 i) ∨
      (c.m0.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨ InRegions c.old (b.1 + BitVec.ofNat 64 i) := by
  rcases hm.moved with heq | hh
  · exact fun b hb i hi => .inr (.inr ⟨b, by rw [← heq]; exact hb, inRange_add b.1 hi⟩)
  · exact fun b hb i hi => ((hh b hb).2.2 i hi).1

/-- **The proof's block after the run is apart from a region clear of the runtime.** -/
theorem PushMidRt.apart_clear (he : PsPre c n extra) {σ' : RtState} {pv : VecHdr} {d : MachineData}
    (hm : PushMidRt c n s' nb σ' pv d) {q : Region} (hq : Clear c q) (hq0 : 0 < q.2) :
    ∀ b ∈ pv.block 1, Apart b.1 b.2 q.1 q.2 := fun b hb => by
  have hnw : NoWrap b.1 b.2 := (hm.vec.2.1 b hb).2.2
  exact he.apart_rt (Kept.refl _).toRel hq hq0 (VecHdr.pos_of_mem hb (by decide)) hnw (hm.handed b hb)

/-- **The bytes pushed**: from the run with room for `bs`, the tail stores `bs` after the proof's
bytes and the length increased by `|bs|`, writing only `TailW`, and returns with the callee-saved
registers: the proof grown by `bs` (`ProofGrown`). -/
theorem PushMidRt.done (he : PsPre c n extra) {bs : List UInt8} {σ' : RtState} {pv : VecHdr}
    {d d' : MachineData} (hm : PushMidRt c n s' bs.length σ' pv d) (hnb : 0 < bs.length)
    (hk : Kept d.dmem d'.dmem) (hso : SameOutside d.dmem d'.dmem (TailW c n pv bs.length))
    (hlen : WordAt d'.dmem (c.ps + BitVec.ofNat 64 proofOff + 16#64) 8 (c.proof ++ bs).length)
    (hbs : BytesAt d'.dmem (pv.ptr + BitVec.ofNat 64 c.proof.length) bs)
    (hreg : ∀ r, calleeSaved r = true → d'.regs.get64 r = c.m0.regs.get64 r)
    (hdf : d'.df = false) :
    ProofGrown c.rt n c.σ c.ps c.h (fun _ ↦ False) s' (c.proof ++ bs) c.openings c.m0 d' := by
  have nP := he.nP
  have nS := he.stk_apart.1
  have hPS : psSize = 288 := rfl
  have hPO : proofOff = 240 := rfl
  have hOO : openingsOff = 264 := rfl
  have hVS : vecSize = 24 := rfl
  have hSS : stateSize = 240 := rfl
  obtain ⟨hhdr, hblk, hbytes⟩ := hm.vec
  have hroom := hm.room
  have hpvb := VecHdr.block_of_lt (size := 1) (show c.proof.length < pv.cap.toNat by omega)
  have hpvL := hblk _ (by rw [hpvb]; exact List.mem_singleton_self _)
  have nwB : NoWrap pv.ptr pv.cap.toNat := by simpa using hpvL.2.2
  have hpvLive : (pv.ptr, 1 * pv.cap.toNat) ∈ σ'.live :=
    (hm.swap _).mpr (.inr (by rw [hpvb]; exact List.mem_singleton_self _))
  have hmemB : (pv.ptr, 1 * pv.cap.toNat) ∈ ({ c.h with proof := pv } : PsHeap).blocks := by
    simp [PsHeap.blocks, hpvb]
  have aPB : Apart c.ps psSize pv.ptr pv.cap.toNat := by
    simpa only [Nat.one_mul] using Disjoint.head_apart hm.disj _ hmemB
  have aSB : Apart (stackRegion c.m0 n).1 (stackRegion c.m0 n).2 pv.ptr pv.cap.toNat := by
    have := hm.stkApart _ (by rw [hpvb]; exact List.mem_singleton_self _)
    dsimp only at this
    rwa [Nat.one_mul] at this
  -- `TailW` lies in the stack, the `ProverState`'s length word, or the proof's block.
  have hW : ∀ p, TailW c n pv bs.length p →
      InRange (stackRegion c.m0 n).1 (stackRegion c.m0 n).2 p ∨
        (∃ j, 256 ≤ j ∧ j < 264 ∧ p = c.ps + BitVec.ofNat 64 j) ∨ InRange pv.ptr pv.cap.toNat p :=
    fun p hp => by
      rcases hp with h | h | h
      · exact .inl (PsPre.scratch_stk h)
      · obtain ⟨j, hj, rfl⟩ := InRange.exists h
        exact .inr (.inl ⟨256 + j, by omega, by omega, by rw [addr_add]⟩)
      · exact .inr (.inr (InRange.of_off h (by omega) nwB))
  -- A byte of the `ProverState` off its length word, of a region apart from the stack, the
  -- `ProverState` and the proof's block, is not written.
  have nWps : ∀ {j}, j < psSize → (j < 256 ∨ 264 ≤ j) →
      ¬TailW c n pv bs.length (c.ps + BitVec.ofNat 64 j) := fun hj hj' h => by
    rcases hW _ h with h | ⟨i, h1, h2, he'⟩ | h
    · exact not_inRange_of_apart (Apart.symm he.aSP) nP nS hj h
    · have := congrArg BitVec.toNat he'
      rw [toNat_add_ofNat _ _ (by unfold NoWrap at nP; omega),
        toNat_add_ofNat _ _ (by unfold NoWrap at nP; omega)] at this
      omega
    · exact not_inRange_of_apart aPB nP nwB hj h
  have nWB : ∀ {b : BitVec 64} {m : Nat}, NoWrap b m →
      Apart b m (stackRegion c.m0 n).1 (stackRegion c.m0 n).2 → Apart b m c.ps psSize →
      Apart b m pv.ptr pv.cap.toNat → ∀ i < m, ¬TailW c n pv bs.length (b + BitVec.ofNat 64 i) :=
    fun hnw h1 h2 h3 i hi h => by
      rcases hW _ h with h | ⟨j, -, hj, he'⟩ | h
      · exact not_inRange_of_apart h1 hnw nS hi h
      · exact not_inRange_of_apart h2 hnw nP hi (he' ▸ inRange_add c.ps (by omega))
      · exact not_inRange_of_apart h3 hnw nwB hi h
  -- The runtime's bytes are not written.
  have nOwn : ∀ p, σ'.own p → ¬TailW c n pv bs.length p := fun p ho h => by
    rcases hW p h with h | ⟨j, h1, h2, rfl⟩ | h
    · rcases hm.own p ho with h' | h' | h' | ⟨r, hr, h'⟩
      · exact he.stkNO p h h'
      · have := he.stk_mapped h
        rw [Option.isNone_iff_eq_none.mp h'] at this
        cases this
      · obtain ⟨i, hi, rfl⟩ := InRange.exists h
        exact not_inRange_of_apart (Apart.off he.aSP nP (by decide) (by decide)) nS
          (NoWrap.shift nP (by decide) (by decide)) hi h'
      · obtain ⟨i, hi, rfl⟩ := InRange.exists h
        exact not_inRange_of_apart (he.aSB r (PsPre.old_mem r hr)) nS
          (he.psBlocks r (PsPre.old_mem r hr)).2 hi h'
    · rcases hm.own _ ho with h' | h' | h' | ⟨r, hr, h'⟩
      · exact he.psNO j (by omega) h'
      · have := he.psMap j (by omega)
        rw [Option.isNone_iff_eq_none.mp h'] at this
        cases this
      · exact not_inRange_off nP (by omega) (by decide) (.inr (by omega)) h'
      · exact not_inRange_of_apart (he.psBlocks r (PsPre.old_mem r hr)).1 nP
          (he.psBlocks r (PsPre.old_mem r hr)).2 (by omega) h'
    · obtain ⟨i, hi, rfl⟩ := InRange.exists h
      exact hm.liveApart.1 _ hpvLive i (by simpa using hi) ho
  have hoB : ∀ q ∈ c.oblocks, Apart q.1 q.2 pv.ptr pv.cap.toNat := fun q hq => by
    have hq' : q ∈ ({ c.h with proof := pv } : PsHeap).blocks := by
      simp only [PsCall.oblocks, PsHeap.blocks, List.mem_append] at hq ⊢
      exact hq.elim (fun h => .inl (.inr h)) .inr
    have hpw := (List.pairwise_cons.mp hm.disj.2).2
    simp only [PsHeap.blocks, List.append_assoc] at hpw
    have := (List.pairwise_append.mp hpw).2.2 _ (by rw [hpvb]; exact List.mem_singleton_self _) q
      (by simpa [PsCall.oblocks] using hq)
    simpa only [Nat.one_mul] using Apart.symm this
  have hopen : OpenAt c σ' d'.dmem := OpenAt.keep hm.openings hk hso fun p hp => by
    refine ⟨fun h => ?_, fun q hq h => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := InRange.exists h
      rw [addr_add] at hp
      exact nWps (by omega) (.inr (by omega)) hp
    · obtain ⟨hnwq, -, -, -⟩ := he.clear_oblock hq
      obtain ⟨i, hi, rfl⟩ := InRange.exists h
      exact nWB hnwq (Apart.symm (he.aSB q (PsCall.oblock_mem hq)))
        (Apart.symm (he.psBlocks q (PsCall.oblock_mem hq)).1) (hoB q hq) i hi hp
  refine ⟨σ', pv, ⟨saved_rt (R := PsRel c) (fun p => c.σ.own p ∨ InRegions (c.h.proof.block 1) p)
      (SavedRel.of hreg (hm.kept.trans hk)) fun _ h => h,
    c.rt.inv_frame σ' _ _ hm.inv fun p hp => hso p (nOwn p hp),
    LibcWitness.LiveApart.kept hm.liveApart hk, (hm.frame.trans hso).mono fun p hp => ?_,
    fun p hp => ?_,
    ⟨LibcWitness.GotSlots.frame hm.got fun l hl i hi => hso _ fun h => ?_, hm.threads⟩⟩,
    ⟨FsAt.keep hm.fs hso fun i hi => nWps (by omega) (.inl (by omega)),
      ⟨⟨WordAt.keep hhdr.1 hso fun i hi => by
          rw [addr_add]; exact nWps (by omega) (.inl (by omega)),
        WordAt.keep hhdr.2.1 hso fun i hi => by
          rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add, addr_add]
          exact nWps (by omega) (.inl (by omega)),
        hlen, by rw [List.length_append]; exact hroom⟩, BlocksLive.keep hblk hk,
        BytesAt.append (BytesAt.keep hbytes hso fun i hi h => ?_) hbs⟩,
      hopen.1, hopen.2.1, hm.slotsLen, hopen.2.2, hm.disj⟩,
    hm.swap, hm.moved.imp id fun hh b hb => ⟨fun i hi => hk _ ((hh b hb).1 i hi), (hh b hb).2⟩,
    ?_, ?_, hdf⟩
  · -- what the run wrote
    rcases hp with hp | h | h | h
    · exact hp
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (.inl (InRange.of_off h (by omega) nP))))
    · obtain ⟨i, hi, rfl⟩ := InRange.exists (InRange.of_off h (by omega) nwB)
      rcases hm.moved with heq | hh
      · have hmem : (pv.ptr, 1 * pv.cap.toNat) ∈ c.old := by
          rw [← heq, hpvb]
          exact List.mem_singleton_self _
        exact .inr (.inr (.inl (.inr (.inl ⟨_, hmem, by simpa only [Nat.one_mul] using inRange_add pv.ptr hi⟩))))
      · rcases ((hh _ (by rw [hpvb]; exact List.mem_singleton_self _)).2.2 i (by simpa using hi)).1
          with h' | h' | h'
        · exact .inl h'
        · exact .inr (.inr (.inr h'))
        · exact .inr (.inr (.inl (.inr (.inl h'))))
  · rcases hm.own p hp with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (InRange.of_off h (by decide) nP)))
    · exact .inr (.inr (.inr (.inl h)))
  · rcases hW _ h with h | ⟨j, -, hj, he'⟩ | h
    · exact he.stkGot l hl i hi h
    · exact he.gotPs l hl i hi (he' ▸ inRange_add c.ps (by omega))
    · exact hm.got.2.1 _ hpvLive l hl i hi (by simpa only [Nat.one_mul] using h)
  · -- the proof's bytes are below the pushed ones
    have hiC : i < pv.cap.toNat := by omega
    change TailW c n pv bs.length (pv.ptr + BitVec.ofNat 64 i) at h
    rcases h with h | h | h
    · exact not_inRange_of_apart (Apart.symm aSB) nwB nS hiC (PsPre.scratch_stk h)
    · obtain ⟨j, hj, he'⟩ := InRange.exists h
      exact not_inRange_of_apart (Apart.symm aPB) nwB nP hiC
        (by rw [he', addr_add]; exact inRange_add c.ps (by omega))
    · change (pv.ptr + BitVec.ofNat 64 i - (pv.ptr + BitVec.ofNat 64 c.proof.length)).toNat < _ at h
      unfold NoWrap at nwB
      rw [BitVec.toNat_sub, toNat_add_ofNat _ i (by omega),
        toNat_add_ofNat _ c.proof.length (by omega)] at h
      omega
  · -- the runtime owns none of the `ProverState`
    rintro p ⟨r, hr, hin⟩ hown
    rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨j, hj, rfl⟩ := InRange.exists hin
    rcases hm.own _ hown with h | h | h | ⟨r, hr, h⟩
    · exact he.psNO j hj h
    · have := he.psMap j hj
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
    · exact hm.vecNO _ ⟨_, List.mem_singleton_self _, h⟩ hown
    · exact not_inRange_of_apart (he.psBlocks r (PsPre.old_mem r hr)).1 nP
        (he.psBlocks r (PsPre.old_mem r hr)).2 hj h
  · -- the stack apart from the `ProverState` and its blocks
    refine Disjoint.cons nS (fun r hr => ?_) hm.disj
    rcases List.mem_cons.mp hr with rfl | hr
    · exact he.aSP
    · simp only [PsHeap.blocks, List.append_assoc, List.mem_append] at hr
      rcases hr with hr | hr
      · exact hm.stkApart r hr
      · exact he.aSB r (by simp only [PsHeap.blocks, List.append_assoc, List.mem_append]; exact .inr hr)


end

end

end ProverAsm.Transcript.X64Tier
