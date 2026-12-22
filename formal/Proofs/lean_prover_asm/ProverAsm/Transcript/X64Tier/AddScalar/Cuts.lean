module

public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts
public import Elf.X64.Sym.Cfg.At
public import ProverAsm.Transcript.X64Tier.Common

/-!
# `ProverState::add_scalar` of the x86v3clmul tier: its cuts and the facts at them

The cuts of `add_scalar` (`AddScalar.lean` describes the proof), the walks between them, a call
(`Call`) and the facts that hold at each cut (`Pd`, `Pj`, `Mid`, `Pg`, `Pt`), and lemmas on the
`ProverState`'s openings and blocks.
-/

namespace ProverAsm.Transcript.X64Tier.AddScalar

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open NativeRustcX64.Hasher NativeProver.Transcript
open NativeRustcProverX64.Transcript.Observe (stored getD_memByte)
open ProverX64V3Clmul.Transcript.ProverStateAddScalar (code)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-! ## The cuts -/

/-- The frame below the entry's RSP: four pushes, a 24-byte frame, the call of `duplex`'s
return address and stack. -/
abbrev frameSize : Nat := 56 + 8 + duplexStack

/-- The frame's words: the pushed RBX, R12, R14 and R15, the return address. -/
def words : List Write :=
  [⟨0, 328, 8, .var Reg64.rbx.idx⟩, ⟨0, 336, 8, .var Reg64.r12.idx⟩,
    ⟨0, 344, 8, .var Reg64.r14.idx⟩, ⟨0, 352, 8, .var Reg64.r15.idx⟩, ⟨0, 360, 8, .var 16⟩]

/-- The entry: the frame, the `ProverState` at RDI, the scalar at RSI; the call of `duplex`
returns to directive 18. -/
def entry : Cut := Cut.entry frameSize [(Reg64.rdi.idx, psSize), (Reg64.rsi.idx, scalarSize)] 18

/-- After `duplex`: RBX the `ProverState`, R14, R15, R12 the scalar's limbs (ghosts 19 to 21),
RSP at 304. -/
def afterDuplex : Cut where
  i := 18
  rs := [(17, frameSize + 8), (Reg64.rdi.idx, psSize), (Reg64.rsi.idx, scalarSize)]
  regs := [(.rbx, .ptr 1 0), (.r14, .var 19), (.r15, .var 20), (.r12, .var 21),
    (.rsp, .ptr 0 304), (.rbp, .var Reg64.rbp.idx), (.r13, .var Reg64.r13.idx)]
  words := words

/-- `.LBB148_3`: RDI the count (ghost 18); the call of `do_reserve_and_handle` returns to
directive 60. -/
def join : Cut := { afterDuplex with i := 19, regs := (.rdi, .var 18) :: afterDuplex.regs, ret := 60 }

/-- After `do_reserve_and_handle`: the 24 bytes after the proof's bytes (region 3, ghost 22). -/
def grown : Cut := { afterDuplex with i := 60, rs := afterDuplex.rs ++ [(22, scalarSize)] }

/-- `.LBB148_6`: RSI the proof's length (ghost 23), the block's pointer plus the length region 3. -/
def slot : Cut where
  i := 33
  rs := grown.rs
  regs := (.rsi, .var 23) :: afterDuplex.regs
  words := words
  aliases := [(.bin .add .W64 (.load 1 248 8) (.var 23), 3, 0)]

/-- The cuts of the walks: `join`, `slot`, and the labels of the two panics. -/
def cuts : List Nat := [19, 33, 46, 51]

/-- The state where the walk from `join` stops, at the store. -/
def stuck : SState :=
  match (run code (jumpTable code) cuts join.i join.S).bind (·.getLast?) with
  | some lf => lf.S
  | none => init []

/-- At the store with `c` scalars waiting: RDI the lane index `4 c`. -/
def storeS (c : Nat) : SState := stuck.setReg .rdi (some (.lit (4 * c)))

end

@[expose] public section

/-! ## The call -/

/-- A call of `add_scalar`: the runtime and the stack its callees take, the runtime's state, the
sponge, the proof's bytes, the openings and their heap, the scalar, the entry state. -/
structure Call where
  rt : Runtime
  S : Nat
  σ : RtState
  sponge : Sponge
  proof : List UInt8
  openings : List (List UInt8)
  h : PsHeap
  x : E
  m0 : MachineData

namespace Call

/-- The call's stack. -/
abbrev n (c : Call) : Nat := addScalarStack c.S

/-- The `ProverState`'s address. -/
abbrev ps (c : Call) : BitVec 64 := reg c.m0 .rdi

/-- The proof's block at the entry. -/
abbrev old (c : Call) : List Region := c.h.proof.block 1

/-- The call's stack region. -/
abbrev stk (c : Call) : Region := stackRegion c.m0 c.n

end Call

/-- The return address is none of the runtime's bytes (the review's `scratchRet` in `RtPre`). -/
def RetFree (σ : RtState) (m : MachineData) : Prop := ∀ p, InRange (rspOf m) 8 p → ¬σ.own p

/-! ## The facts at each cut -/

/-- The scalar's limbs in ghosts 19 to 21, byte by byte. -/
def Limbs (x : E) (g : Nat → BitVec 64) : Prop :=
  ∀ t < 8, byteOf (g 19) t = x.toBytes.getD t 0 ∧ byteOf (g 20) t = x.toBytes.getD (8 + t) 0 ∧
    byteOf (g 21) t = x.toBytes.getD (16 + t) 0

/-- Before the proof's block is grown: memory as at the entry but in the frame's scratch stack
(ghost 17 its base) and the Fiat-Shamir state (ghost 5). -/
def Fine (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  SameOutside m0.dmem d.dmem fun a => InRange (g 17) frameSize a ∨ InRange (g 5) stateSize a

/-- What a run may change: `RtPost`'s, the caller giving the `ProverState` and the proof's old
block. -/
def X (c : Call) (_ : Nat → BitVec 64) (a : BitVec 64) : Prop :=
  c.σ.own a ∨ scratch c.m0 c.n a ∨ (InRange c.ps psSize a ∨ InRegions c.old a ∨ False) ∨
    (c.m0.dmem.get? a).isNone

/-- After `duplex`: the state of the `duplexed` sponge, the limbs, nothing else written. -/
def Pd (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  FsAt d.dmem (g 5) (duplexed c.sponge) ∧ Limbs c.x g ∧ Fine c.m0 g d

/-- At `join`: the state of a sponge whose `observe` is `sponge`'s, with `c < 4` scalars waiting
(ghost 18), the limbs, nothing else written. -/
def Pj (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∃ s, FsAt d.dmem (g 5) s ∧ s.pending.length = (g 18).toNat ∧
    observed s c.x = observed c.sponge c.x) ∧ (g 18).toNat < 4 ∧ Limbs c.x g ∧ Fine c.m0 g d

/-- **The run with room for the scalar**: the runtime at `σ'`, the proof's `Vec` (capacity and
pointer `pv`) holding the proof with 24 bytes free, the state `observed`, the rest of the
`ProverState` as at the entry. -/
structure Mid (c : Call) (σ' : RtState) (pv : VecHdr) (d : MachineData) : Prop where
  inv : c.rt.Inv σ' d.dmem
  liveApart : LiveApart σ'
  own : ∀ p, σ'.own p → c.σ.own p ∨ (c.m0.dmem.get? p).isNone ∨
    InRange (c.ps + BitVec.ofNat 64 proofOff) 16 p ∨ InRegions c.old p
  swap : LiveSwap c.σ σ' c.old (pv.block 1)
  moved : Moved c.n c.σ σ' c.m0 d c.old (pv.block 1)
  fs : FsAt d.dmem c.ps (observed c.sponge c.x)
  vec : BytesVecAt σ' d.dmem (c.ps + BitVec.ofNat 64 proofOff) pv c.proof
  room : c.proof.length + scalarSize ≤ pv.cap.toNat
  openings : VecHdrAt d.dmem (c.ps + BitVec.ofNat 64 openingsOff) c.h.openings c.openings.length
  oblocks : BlocksLive σ' d.dmem (c.h.openings.block vecSize)
  slotsLen : c.h.slots.length = c.openings.length
  slots : ∀ i (hi : i < c.openings.length) (hs : i < c.h.slots.length),
    BytesVecAt σ' d.dmem (c.h.openings.ptr + BitVec.ofNat 64 (vecSize * i)) c.h.slots[i]
      c.openings[i]
  disj : Disjoint ((c.ps, psSize) :: { c.h with proof := pv }.blocks)

/-- At `grown`: `Mid`, region 3 the 24 bytes after the proof's, the limbs. -/
def Pg (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∃ σ' pv, Mid c σ' pv d ∧ g 22 = pv.ptr + BitVec.ofNat 64 c.proof.length) ∧ Limbs c.x g

/-- At `slot`: `grown`'s facts, the proof's length (ghost 23). -/
def Pt (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Pg c g d ∧ g 23 = BitVec.ofNat 64 c.proof.length

/-- The blocks of the openings: their `Vec`'s and each opening's. -/
abbrev Call.oblocks (c : Call) : List Region :=
  c.h.openings.block vecSize ++ c.h.slots.flatMap (·.block 1)

/-- The openings of the `ProverState`, as at the entry: their `Vec`, its block, each opening's
`Vec<u8>`. -/
def OpenAt (c : Call) (σ : RtState) (d : DataMem) : Prop :=
  VecHdrAt d (c.ps + BitVec.ofNat 64 openingsOff) c.h.openings c.openings.length ∧
    BlocksLive σ d (c.h.openings.block vecSize) ∧
    ∀ i (hi : i < c.openings.length) (hs : i < c.h.slots.length),
      BytesVecAt σ d (c.h.openings.ptr + BitVec.ofNat 64 (vecSize * i)) c.h.slots[i] c.openings[i]

/-- A block of a `Vec` with a byte is its only block. -/
theorem VecHdr.block_of_lt {hv : VecHdr} {size n : Nat} (h : n < hv.cap.toNat) :
    hv.block size = [(hv.ptr, size * hv.cap.toNat)] := by
  have : hv.cap ≠ 0 := fun h0 => by rw [h0, show (0 : BitVec 64).toNat = 0 from rfl] at h; omega
  simp only [VecHdr.block, ite_eq_right this]

/-- **The openings where memory did not change**: outside their header and blocks. -/
theorem OpenAt.keep {c : Call} {σ : RtState} {d d' : DataMem} {R : BitVec 64 → Prop}
    (h : OpenAt c σ d) (hk : Kept d d') (hs : SameOutside d d' R)
    (hR : ∀ a, R a → ¬InRange (c.ps + BitVec.ofNat 64 openingsOff) vecSize a ∧
      ∀ b ∈ c.oblocks, ¬InRange b.1 b.2 a) : OpenAt c σ d' := by
  obtain ⟨ho, hob, hsl⟩ := h
  have hVS : vecSize = 24 := rfl
  refine ⟨VecHdrAt.keep ho hs fun i hi hr =>
    (hR _ hr).1 (inRange_add (c.ps + BitVec.ofNat 64 openingsOff) hi),
    BlocksLive.keep hob hk, fun i hi hsi => ?_⟩
  have hle := ho.2.2.2
  have hob' := VecHdr.block_of_lt (size := vecSize) (show i < c.h.openings.cap.toNat by omega)
  have hsi' := hsl i hi hsi
  refine BytesVecAt.keep hsi' hk hs (fun j hj hr => ?_) (fun j hj hr => ?_)
  · rw [addr_add] at hr
    refine (hR _ hr).2 (c.h.openings.ptr, vecSize * c.h.openings.cap.toNat)
      (List.mem_append_left _ (by rw [hob']; exact List.mem_singleton_self _))
      (inRange_add c.h.openings.ptr (n := vecSize * c.h.openings.cap.toNat) ?_)
    rw [hVS] at hj ⊢
    omega
  · have hle' := hsi'.1.2.2.2
    have hsb := VecHdr.block_of_lt (size := 1) (show j < c.h.slots[i].cap.toNat by omega)
    refine (hR _ hr).2 (c.h.slots[i].ptr, 1 * c.h.slots[i].cap.toNat)
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem _,
        by rw [hsb]; exact List.mem_singleton_self _⟩))
      (inRange_add c.h.slots[i].ptr (n := 1 * c.h.slots[i].cap.toNat) (by omega))

/-- The openings, their blocks still live. -/
theorem OpenAt.relive {c : Call} {σ σ' : RtState} {d : DataMem} (h : OpenAt c σ d)
    (hl : ∀ b ∈ c.oblocks, b ∈ σ'.live) : OpenAt c σ' d :=
  ⟨h.1, fun b hb => ⟨hl b (List.mem_append_left _ hb), (h.2.1 b hb).2⟩, fun i hi hsi =>
    ⟨(h.2.2 i hi hsi).1, fun b hb => ⟨hl b (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨_, List.getElem_mem _, hb⟩)), ((h.2.2 i hi hsi).2.1 b hb).2⟩, (h.2.2 i hi hsi).2.2⟩⟩

/-- **The proof's `Vec` where memory did not change**: outside its header and its block. -/
theorem BytesVecAt.keep_proof {σ : RtState} {d d' : DataMem} {R : BitVec 64 → Prop}
    {a : BitVec 64} {hv : VecHdr} {bytes : List UInt8} (h : BytesVecAt σ d a hv bytes)
    (hk : Kept d d') (hs : SameOutside d d' R)
    (hR : ∀ p, R p → ¬InRange a vecSize p ∧ ∀ b ∈ hv.block 1, ¬InRange b.1 b.2 p) :
    BytesVecAt σ d' a hv bytes := by
  refine BytesVecAt.keep h hk hs (fun i hi hr => (hR _ hr).1 (inRange_add a hi))
    (fun i hi hr => ?_)
  have hle := h.1.2.2.2
  have hb := VecHdr.block_of_lt (size := 1) (show i < hv.cap.toNat by omega)
  exact (hR _ hr).2 (hv.ptr, 1 * hv.cap.toNat) (by rw [hb]; exact List.mem_singleton_self _)
    (inRange_add hv.ptr (n := 1 * hv.cap.toNat) (by omega))

/-- Bytes inside a wider range. -/
theorem inRange_sub {a b p : BitVec 64} {n m : Nat} (h : InRange a n p) (h1 : b.toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ b.toNat + m) : InRange b m p := by
  unfold InRange at *
  rw [BitVec.toNat_sub] at *
  have := a.isLt
  have := b.isLt
  have := p.isLt
  omega

/-- A byte unmapped after a run that kept memory mapped was unmapped before. -/
theorem none_of_kept {d d' : DataMem} (hk : Kept d d') {p : BitVec 64} (h : (d'.get? p).isNone) :
    (d.get? p).isNone := by
  cases h' : d.get? p with
  | none => rfl
  | some v =>
    have := hk p (by rw [h']; rfl)
    rw [Option.isNone_iff_eq_none] at h
    rw [h] at this
    exact absurd this (by decide)

/-- A block of a `Vec` with elements of `size > 0` bytes has bytes. -/
theorem VecHdr.pos_of_mem {hv : VecHdr} {size : Nat} {b : Region} (h : b ∈ hv.block size)
    (hs : 0 < size) : 0 < b.2 := by
  unfold VecHdr.block at h
  split at h
  · cases h
  · rename_i h0
    rw [List.mem_singleton] at h
    subst h
    have : hv.cap.toNat ≠ 0 := fun h' => h0 (BitVec.eq_of_toNat_eq (by simpa using h'))
    exact Nat.mul_pos hs (Nat.pos_of_ne_zero this)

/-- A `Vec`'s blocks, at most one, are pairwise anything. -/
theorem VecHdr.block_pairwise (hv : VecHdr) (size : Nat) (R : Region → Region → Prop) :
    (hv.block size).Pairwise R := by
  unfold VecHdr.block
  split <;> simp

/-- The openings' blocks have bytes. -/
theorem Call.oblock_pos {c : Call} {q : Region} (hq : q ∈ c.oblocks) : 0 < q.2 := by
  rcases List.mem_append.mp hq with hq | hq
  · exact VecHdr.pos_of_mem hq (by decide)
  · obtain ⟨v, -, hq⟩ := List.mem_flatMap.mp hq
    exact VecHdr.pos_of_mem hq (by decide)

/-- **The old block swapped for a new one** among disjoint regions: the new apart from the head
and the rest. -/
theorem disj_swap {a : Region} {old new rest : List Region}
    (h : Statement.TranscriptTier.Disjoint (a :: (old ++ rest)))
    (hnew : new.Pairwise fun x y => Apart x.1 x.2 y.1 y.2) (hnw : ∀ b ∈ new, NoWrap b.1 b.2)
    (ha : ∀ b ∈ new, Apart a.1 a.2 b.1 b.2) (hr : ∀ b ∈ new, ∀ q ∈ rest, Apart b.1 b.2 q.1 q.2) :
    Statement.TranscriptTier.Disjoint (a :: (new ++ rest)) := by
  obtain ⟨hnw0, hp⟩ := h
  refine ⟨fun r hr' => ?_, ?_⟩
  · simp only [List.mem_cons, List.mem_append] at hr'
    rcases hr' with rfl | hr' | hr'
    · exact hnw0 _ (List.mem_cons_self ..)
    · exact hnw _ hr'
    · exact hnw0 _ (List.mem_cons_of_mem _ (List.mem_append_right _ hr'))
  · rw [List.pairwise_cons, List.pairwise_append] at hp ⊢
    obtain ⟨hpa, -, hpr, -⟩ := hp
    refine ⟨fun r hr' => ?_, hnew, hpr, hr⟩
    rcases List.mem_append.mp hr' with hr' | hr'
    · exact ha r hr'
    · exact hpa r (List.mem_append_right _ hr')

/-- **Clear of the runtime**: the region does not wrap around, is mapped at the entry, holds none
of the runtime's bytes, and is apart from the proof's old block. -/
def Clear (c : Call) (q : Region) : Prop :=
  NoWrap q.1 q.2 ∧ Mapped c.m0.dmem q.1 q.2 ∧ (∀ i < q.2, ¬c.σ.own (q.1 + BitVec.ofNat 64 i)) ∧
    ∀ r ∈ c.old, Apart q.1 q.2 r.1 r.2

/-- The openings' blocks, live, mapped and not wrapping around. -/
theorem OpenAt.live {c : Call} {σ : RtState} {d : DataMem} (h : OpenAt c σ d)
    (hlen : c.h.slots.length = c.openings.length) :
    ∀ b ∈ c.oblocks, b ∈ σ.live ∧ Mapped d b.1 b.2 ∧ NoWrap b.1 b.2 := by
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · exact h.2.1 b hb
  · obtain ⟨v, hv, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    exact (h.2.2 i (hlen ▸ hi) hi).2.1 b hb

end

end ProverAsm.Transcript.X64Tier.AddScalar
