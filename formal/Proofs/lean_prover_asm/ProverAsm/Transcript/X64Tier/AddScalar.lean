module

public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts
public import Elf.X64.Sym.Cfg.At
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Transcript.X64Tier.Common
public meta import Elf.X64.Sym.Cfg.At
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateAddScalar
public meta import Bridge.ProverAsm.Statement.TranscriptTier.Contracts
public meta import NativeRustcProverX64.Transcript.Proof.ObserveExec

/-!
# `ProverState::add_scalar` of the x86v3clmul tier

**`add_scalar_spec`**: the ingested `add_scalar(ps, &x)`, placed, meets `AddScalarSpec` given
`DuplexSpec` and `ReserveSpec`, on an entry whose return address is not the runtime's
(`RetFree`).

The function, by its cuts (`Elf.X64.Sym.Cfg`), its frame the 368 bytes from `frameSize` below the
entry's RSP (region 0: the scratch stack, `duplex`'s output at 304, the four pushed registers from
328, the return address at 360), the `ProverState` at RDI (region 1) and the scalar at RSI
(region 2). The scalar's limbs are read into R14, R15 and R12 (ghosts 19 to 21) before anything is
called.

- `entry`, `afterDuplex`, `join`: `observe` inlined, as in `Observe.lean`; from `join` the walk
  stops at the store at the symbolic lane `4 c`, and goes on per `c < 4` (`wStore0` to `wStore3`):
  the scalar stored, the count incremented, then the proof's room tested: with fewer than 24 bytes
  free, the call of `do_reserve_and_handle` (`grown`), else `slot`;
- `grown`: after `do_reserve_and_handle`, a `SpecOrStop` (`at_ret`), with the 24 bytes after the
  proof's bytes in its block (region 3, ghost 22), the length reloaded, `slot`;
- `slot` (`.LBB148_6`): RSI the proof's length (ghost 23), the block's pointer loaded: the scalar's
  bytes stored at region 3 (the alias of pointer plus length), the length increased by 24, the
  return.

`Mid` is the state of the run at `grown` and `slot`, after the proof's block is grown or found
large enough: the runtime at `σ'`, the proof's `Vec` with room for the scalar, the rest of the
`ProverState` as at the entry.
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

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk wDuplex := run code (jumpTable code) cuts afterDuplex.i afterDuplex.S
sym_walk wJoin := run code (jumpTable code) cuts join.i join.S
sym_walk wStore0 := run code (jumpTable code) [33] 23 (storeS 0)
sym_walk wStore1 := run code (jumpTable code) [33] 23 (storeS 1)
sym_walk wStore2 := run code (jumpTable code) [33] 23 (storeS 2)
sym_walk wStore3 := run code (jumpTable code) [33] 23 (storeS 3)
sym_walk wGrown := run code (jumpTable code) [33] grown.i grown.S
sym_walk wSlot := run code (jumpTable code) [] slot.i slot.S


public section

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

/-- **The entry's facts**, from `AddScalarPre` and `RetFree`, by name. -/
structure Entry [Kraken.Labels] (c : Call) : Prop where
  stack : StackOk c.m0 c.n
  inv : c.rt.Inv c.σ c.m0.dmem
  liveApart : LiveApart c.σ
  scr : ∀ p, scratch c.m0 c.n p → ¬c.σ.own p
  ret : RetFree c.σ c.m0
  ps : ProverStateAt c.σ c.m0.dmem c.ps c.sponge c.proof c.openings c.h
  disj : Statement.TranscriptTier.Disjoint (stackRegion c.m0 c.n ::
    [(Statement.TranscriptTier.rcAddr, rcSize), (reg c.m0 .rsi, scalarSize)] ++
    (c.ps, psSize) :: c.h.blocks)
  notOwned : NotOwned c.σ ((c.ps, psSize) :: [(Statement.TranscriptTier.rcAddr, rcSize), (reg c.m0 .rsi, scalarSize)])
  rc : RcAt c.m0.dmem
  ground : c.sponge.ground = none
  x : BytesAt c.m0.dmem (reg c.m0 .rsi) c.x.toBytes

namespace Entry

variable [Kraken.Labels] {c : Call} (he : Entry c)
include he

/-- The regions of the entry, apart. -/
theorem geo : NoWrap c.stk.1 c.stk.2 ∧ NoWrap (reg c.m0 .rsi) scalarSize ∧
    NoWrap c.ps psSize ∧ Apart c.stk.1 c.stk.2 Statement.TranscriptTier.rcAddr rcSize ∧
    Apart c.stk.1 c.stk.2 (reg c.m0 .rsi) scalarSize ∧
    Apart c.stk.1 c.stk.2 c.ps psSize ∧
    Apart Statement.TranscriptTier.rcAddr rcSize c.ps psSize ∧
    Apart (reg c.m0 .rsi) scalarSize c.ps psSize ∧ NoWrap Statement.TranscriptTier.rcAddr rcSize ∧
    Apart Statement.TranscriptTier.rcAddr rcSize (reg c.m0 .rsi) scalarSize ∧
    (∀ b ∈ c.h.blocks, Apart c.stk.1 c.stk.2 b.1 b.2 ∧
      Apart (reg c.m0 .rsi) scalarSize b.1 b.2) := by
  have h := he.disj
  simp only [Statement.TranscriptTier.Disjoint, List.cons_append, List.nil_append,
    List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at h
  obtain ⟨⟨nS, nR, nX, nP, -⟩, ⟨aSR, aSX, aSP, aSB⟩, ⟨aRX, aRP, -⟩, ⟨aXP, aXB⟩, -⟩ := h
  exact ⟨nS, nX, nP, aSR, aSX, aSP, aRP, aXP, nR, aRX, fun b hb => ⟨aSB b hb, aXB b hb⟩⟩

/-- The `ProverState`'s bytes are none of the runtime's. -/
theorem psNO : ∀ i < psSize, ¬c.σ.own (c.ps + BitVec.ofNat 64 i) := fun _ hi =>
  he.notOwned _ ⟨_, List.mem_cons_self .., inRange_add c.ps hi⟩

/-- The scalar's bytes are none of the runtime's. -/
theorem xNO : ∀ i < scalarSize, ¬c.σ.own (reg c.m0 .rsi + BitVec.ofNat 64 i) := fun _ hi =>
  he.notOwned _ ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)),
    inRange_add _ hi⟩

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
theorem stkNO : ∀ p, InRange c.stk.1 c.stk.2 p → ¬c.σ.own p := fun p hp => by
  have hS := he.stack
  have hn := hS.1
  unfold InRange at hp
  by_cases h : (p - c.stk.1).toNat < c.n
  · exact he.scr p h
  · refine he.ret p ?_
    unfold InRange
    simp only [stackRegion] at hp h
    have := hS.2.1
    have := (rspOf c.m0).isLt
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat] at *
    omega

/-- **Outside the blocks**: a byte of the stack or of the Fiat-Shamir state is in no block of the
`ProverState` and not in its two `Vec`s' headers. -/
theorem avoid (p : BitVec 64) (hp : InRange c.stk.1 c.stk.2 p ∨ InRange c.ps stateSize p) :
    (∀ b ∈ c.h.blocks, ¬InRange b.1 b.2 p) ∧
      ¬InRange (c.ps + BitVec.ofNat 64 proofOff) (2 * vecSize) p := by
  obtain ⟨nS, -, nP, -, -, aSP, -, -, -, -, aB⟩ := he.geo
  have hPS : psSize = 288 := rfl
  have hPO : proofOff = 240 := rfl
  have hVS : vecSize = 24 := rfl
  have hSS : stateSize = 240 := rfl
  rcases hp with hp | hp
  · obtain ⟨j, hj, rfl⟩ := InRange.exists hp
    refine ⟨fun b hb => not_inRange_of_apart (aB b hb).1 nS (he.psBlocks b hb).2 hj, ?_⟩
    exact not_inRange_of_apart (Apart.sub aSP.symm (a' := c.ps + BitVec.ofNat 64 proofOff)
      (n' := 2 * vecSize) (by rw [toNat_add_ofNat _ _ (by unfold NoWrap at nP; omega)]; omega)
      (by rw [toNat_add_ofNat _ _ (by unfold NoWrap at nP; omega)]; omega)).symm
      nS (by unfold NoWrap at nP ⊢; rw [toNat_add_ofNat _ _ (by omega)]; omega) hj
  · obtain ⟨j, hj, rfl⟩ := InRange.exists hp
    exact ⟨fun b hb => not_inRange_of_apart (he.psBlocks b hb).1 nP (he.psBlocks b hb).2
      (by omega), not_inRange_off nP (by omega) (by omega) (.inl (by omega))⟩

/-- The frame lies in the stack. -/
theorem frame_stk {g : Nat → BitVec 64} (hf : Fixed c.m0 frameSize g) :
    c.stk.1.toNat ≤ (g 17).toNat ∧ (g 17).toNat + (frameSize + 8) ≤ c.stk.1.toNat + c.stk.2 := by
  have hS := he.stack
  have := hS.1
  have := hS.2.1
  have hn : frameSize ≤ c.n := by simp only [Call.n, addScalarStack, frameSize]; omega
  rw [hf.base_eq]
  simp only [stackRegion, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (rspOf c.m0).isLt
  omega

/-- A byte of the frame is one of the stack's. -/
theorem frame_in {g : Nat → BitVec 64} (hf : Fixed c.m0 frameSize g) {a : BitVec 64} {n : Nat}
    (hn : n ≤ frameSize + 8) (h : InRange (g 17) n a) : InRange c.stk.1 c.stk.2 a := by
  have ⟨h1, h2⟩ := he.frame_stk hf
  obtain ⟨j, hj, rfl⟩ := InRange.exists h
  unfold InRange
  rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by have := he.geo.1; unfold NoWrap at this; omega)]
  omega

/-- What runs before the proof's block is grown write: the stack or the Fiat-Shamir state. -/
theorem fine_in {g : Nat → BitVec 64} (hf : Fixed c.m0 frameSize g) {a : BitVec 64}
    (h : InRange (g 17) frameSize a ∨ InRange (g 5) stateSize a) :
    InRange c.stk.1 c.stk.2 a ∨ InRange c.ps stateSize a :=
  h.imp (he.frame_in hf (by omega)) fun h => by
    have h5 : g 5 = c.ps := hf.regs .rdi
    rwa [h5] at h

/-! ### The stack and the blocks the runtime hands out -/

/-- The stack's base: the entry's RSP less the call's stack. -/
theorem stk_toNat : (rspOf c.m0 - BitVec.ofNat 64 c.n).toNat = (rspOf c.m0).toNat - c.n := by
  have := he.stack.1
  have := he.stack.2.1
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The frame's base. -/
theorem frame_toNat {g : Nat → BitVec 64} (hf : Fixed c.m0 frameSize g) :
    (g 17).toNat = (rspOf c.m0).toNat - 360 := by
  have := he.stack.1
  have := he.stack.2.1
  have hn : c.n = 64 + max 296 c.S := rfl
  have hF : frameSize = 360 := rfl
  rw [hf.base_eq]
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The stack's bytes are mapped. -/
theorem stk_mapped {p : BitVec 64} (h : InRange c.stk.1 c.stk.2 p) : (c.m0.dmem.get? p).isSome := by
  obtain ⟨j, hj, rfl⟩ := InRange.exists h
  exact he.stack.2.2 j hj

/-- The frame's first `frameSize` bytes are the scratch stack. -/
theorem frame_scratch {g : Nat → BitVec 64} (hf : Fixed c.m0 frameSize g) {m : Nat}
    (hm : m ≤ frameSize) {a : BitVec 64} (h : InRange (g 17) m a) : scratch c.m0 c.n a := by
  have h1 := he.stack.1
  have h2 := he.stk_toNat
  have h3 := he.frame_toNat hf
  have hn : c.n = 64 + max 296 c.S := rfl
  have hF : frameSize = 360 := rfl
  unfold scratch
  exact inRange_sub h (by omega) (by omega)

omit [Kraken.Labels] he in
/-- A byte of the scratch stack is one of the stack's. -/
theorem scratch_stk {p : BitVec 64} (h : scratch c.m0 c.n p) : InRange c.stk.1 c.stk.2 p :=
  InRange.mono h (by simp only [Call.stk, stackRegion]; omega)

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
theorem disj0 : Statement.TranscriptTier.Disjoint ((c.ps, psSize) :: (c.old ++ c.oblocks)) := by
  simpa only [PsHeap.blocks, List.append_assoc] using he.ps.2.2.2.2.2.2

/-- The openings, at the entry. -/
theorem open0 : OpenAt c c.σ c.m0.dmem := ⟨he.ps.2.2.1, he.ps.2.2.2.1, he.ps.2.2.2.2.2.1⟩

/-- The stack is clear of the runtime. -/
theorem clear_stk : Clear c c.stk := by
  obtain ⟨nS, -, -, -, -, -, -, -, -, -, aB⟩ := he.geo
  exact ⟨nS, he.stack.2.2, fun i hi => he.stkNO _ (inRange_add _ hi),
    fun r hr => (aB r (old_mem r hr)).1⟩

/-- The `ProverState` is clear of the runtime. -/
theorem clear_ps : Clear c (c.ps, psSize) :=
  ⟨he.geo.2.2.1, he.psMap, he.psNO, fun r hr => (he.psBlocks r (old_mem r hr)).1⟩

/-- The scalar is clear of the runtime. -/
theorem clear_x : Clear c (reg c.m0 .rsi, scalarSize) := by
  obtain ⟨-, nX, -, -, -, -, -, -, -, -, aB⟩ := he.geo
  have hm := BytesAt.mapped he.x
  rw [length_toBytes] at hm
  exact ⟨nX, hm, he.xNO, fun r hr => (aB r (old_mem r hr)).2⟩

/-- The openings' blocks are clear of the runtime. -/
theorem clear_oblock {q : Region} (hq : q ∈ c.oblocks) : Clear c q := by
  obtain ⟨hl, hmap, hnw⟩ := he.open0.live he.ps.2.2.2.2.1 q hq
  exact ⟨hnw, hmap, he.liveApart q hl, fun r hr =>
    (Disjoint.append_apart he.disj0 r hr q hq).symm⟩

/-- The openings' blocks are not the proof's. -/
theorem oblock_not_old {q : Region} (hq : q ∈ c.oblocks) : q ∉ c.old := fun ho => by
  have h := Disjoint.append_apart he.disj0 q ho q hq
  have := Call.oblock_pos hq
  unfold Apart at h
  omega

end Entry

section
variable [Host] {k : Nat}

/-- `add_scalar` returned from the entry as `AddScalarSpec` says, or stopped. -/
def Done (c : Call) (st : MachineState) : Prop :=
  (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    AddScalarPost c.rt c.S c.σ c.sponge c.proof c.openings c.h c.x c.m0 st.data) ∨ AtStop st


/-- The ranges the walk from `slot` writes: the proof's length, the scalar's bytes. -/
abbrev slotLim : List (Nat × Nat × Nat) := [(1, 256, 264), (3, 0, 24)]

/-- **From `slot`**: the scalar's bytes stored after the proof's, the length increased by 24, the
return, as `AddScalarPost` says. -/
theorem slot_spec (hp : Placed code k) {c : Call}
    (hpsNO : ∀ i < psSize, ¬c.σ.own (c.ps + BitVec.ofNat 64 i))
    (hpsMap : Mapped c.m0.dmem c.ps psSize)
    (hpsOld : ∀ b ∈ c.old, Apart c.ps psSize b.1 b.2 ∧ NoWrap b.1 b.2)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At k c.m0 frameSize slot (X c) (Pt c) g st) :
    Eventually (step1 Host.exe) (Done c) st := by
  obtain ⟨⟨⟨σ', pv, mid, hg22⟩, hlimbs⟩, hg23⟩ := hA.p
  have hwf := hA.wf
  have h5 : g 5 = c.ps := hA.fixed.regs .rdi
  refine At.walk hp hA wSlot (by simp [AllOf, Stop.RetOk])
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (.inl ?_), trivial⟩
  obtain ⟨hpc', hrsp, hsaved, hsame⟩ := hA.exit hm hpc (lim := slotLim) (by decide +kernel)
  obtain ⟨-, hs⟩ := hA.leaf hm (lim := slotLim) (by decide +kernel)
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept hwf
  -- The geometry: the `ProverState` (region 1), the 24 bytes after the proof's (region 3).
  have hPS : psSize = 288 := rfl
  have hXS : scalarSize = 24 := rfl
  have nw1g : NoWrap (g 5) psSize := hwf.noWrap 1 _ _ rfl
  have nw1 : NoWrap c.ps psSize := h5 ▸ nw1g
  obtain ⟨hhdr, hblk, hbytes⟩ := mid.vec
  have hroom := mid.room
  have hcap0 : pv.cap ≠ 0 := fun h0 => by rw [h0] at hroom; simp at hroom
  have hpvb : pv.block 1 = [(pv.ptr, 1 * pv.cap.toNat)] := by simp only [VecHdr.block, ite_eq_right hcap0]
  have hpvL := hblk _ (by rw [hpvb]; exact List.mem_singleton_self _)
  have nwB : NoWrap pv.ptr pv.cap.toNat := by simpa using hpvL.2.2
  have hlenN : (BitVec.ofNat 64 c.proof.length).toNat = c.proof.length :=
    by have := pv.cap.isLt; rw [BitVec.toNat_ofNat]; omega
  -- The writes lie in the `ProverState` or in the proof's block.
  have hslot : ∀ a, InRange (g 22) scalarSize a → InRange pv.ptr pv.cap.toNat a := fun a h =>
    InRange.of_off (hg22 ▸ h) (by omega) nwB
  have hRc : ∀ a, InLim (slot.envAt k g st.data) slotLim a →
      (∃ j, 256 ≤ j ∧ j < 264 ∧ a = c.ps + BitVec.ofNat 64 j) ∨ InRange (g 22) scalarSize a :=
    fun a h => by
      rcases inLim_cons h with h | h
      · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
        rw [List.mem_singleton] at hq
        subst hq
        have hb' : some (g 5, psSize) = some (b, sz) := hb
        obtain ⟨rfl, -⟩ : g 5 = b ∧ psSize = sz := by simpa using hb'
        refine .inl ⟨a.toNat - (g 5).toNat, by simp only at h1; omega, by simp only at h2; omega, ?_⟩
        rw [← h5]
        apply BitVec.eq_of_toNat_eq
        unfold NoWrap at nw1g
        simp only at h1 h2
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
      · exact .inr (inLim_single rfl (hwf.noWrap 3 _ _ rfl) h)
  -- Bytes of the `ProverState` the walk does not write, and of blocks apart from it and the
  -- proof's.
  have n1 : ∀ {lo hi j : Nat}, avoid slot 1 lo hi slotLim = true → lo ≤ j → j < hi →
      hi ≤ psSize → ¬InLim (slot.envAt k g st.data) slotLim (c.ps + BitVec.ofNat 64 j) :=
    fun hav h1 h2 hhi => h5 ▸ not_inLim hwf rfl hhi hav h1 h2
  have nB : ∀ {b : BitVec 64} {n : Nat}, NoWrap b n → Apart b n c.ps psSize →
      Apart b n pv.ptr pv.cap.toNat → ∀ i < n,
        ¬InLim (slot.envAt k g st.data) slotLim (b + BitVec.ofNat 64 i) := by
    intro b n hnw ha hb i hi h
    rcases hRc _ h with ⟨j, -, hj, he⟩ | h
    · exact not_inRange_of_apart ha hnw nw1 hi (he ▸ inRange_add c.ps (by omega))
    · exact not_inRange_of_apart hb hnw nwB hi (hslot _ h)
  have hPO : proofOff = 240 := rfl
  have hOO : openingsOff = 264 := rfl
  have hVS : vecSize = 24 := rfl
  -- What the walk stores: the length, then the scalar's limbs in region 3.
  have hfw1 : ∀ j < 8, findWrite 1 (256 + j) wSlot.S0.mem =
      some (.bin .add .W64 (.lit 24) (.var 23), j) := by decide +kernel
  have hfw3 : ∀ j < 24, findWrite 3 j wSlot.S0.mem =
      some (if j < 8 then .var 19 else if j < 16 then .var 20 else .var 21, j % 8) := by
    decide +kernel
  have hlenW : WordAt st'.data.dmem (c.ps + BitVec.ofNat 64 proofOff + 16#64) 8
      (c.proof ++ c.x.toBytes).length := by
    have hw := wordAt_of_bytes (d := st'.data.dmem) (a := c.ps + BitVec.ofNat 64 256)
      (w := BitVec.ofNat 64 24 + g 23) fun j hj => by
        rw [addr_add, ← h5, hm.mem 1 (g 5) psSize rfl (256 + j) (by omega)]
        unfold memByte
        rw [hfw1 j hj]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rfl
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add, hPO]
    convert hw using 1
    rw [List.length_append, length_toBytes, hg23, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    have := pv.cap.isLt
    omega
  have hxW : BytesAt st'.data.dmem (pv.ptr + BitVec.ofNat 64 c.proof.length) c.x.toBytes := by
    intro j hj
    rw [length_toBytes] at hj
    rw [← hg22, hm.mem 3 (g 22) scalarSize rfl j hj]
    unfold memByte
    rw [hfw3 j hj]
    simp only [Option.some.injEq]
    rw [List.getElem_eq_getD 0]
    by_cases ha : j < 8
    · rw [ite_pos' ha, Nat.mod_eq_of_lt ha]
      exact (hlimbs j ha).1
    · rw [ite_neg' ha]
      by_cases hb : j < 16
      · obtain ⟨t, rfl⟩ : ∃ t, j = 8 + t := ⟨j - 8, by omega⟩
        rw [ite_pos' hb, show (8 + t) % 8 = t by omega]
        exact (hlimbs t (by omega)).2.1
      · obtain ⟨t, rfl⟩ : ∃ t, j = 16 + t := ⟨j - 16, by omega⟩
        rw [ite_neg' hb, show (16 + t) % 8 = t by omega]
        exact (hlimbs t (by omega)).2.2
  -- The blocks after the `ProverState`: the proof's, the openings', each opening's.
  have hdisj := mid.disj
  have hdP := Disjoint.head_apart hdisj
  have hdB := (show Disjoint ((c.ps, psSize) :: (pv.block 1 ++
      (c.h.openings.block vecSize ++ c.h.slots.flatMap (·.block 1)))) by
    simpa [PsHeap.blocks, List.append_assoc] using hdisj) |> Disjoint.append_apart
  have hmemP : ∀ r ∈ c.h.openings.block vecSize ++ c.h.slots.flatMap (·.block 1),
      r ∈ ({ c.h with proof := pv } : PsHeap).blocks := fun r hr => by
    simp only [PsHeap.blocks, List.append_assoc, List.mem_append] at hr ⊢
    exact .inr hr
  -- A byte of a block other than the proof's is not written.
  have nO : ∀ r ∈ c.h.openings.block vecSize ++ c.h.slots.flatMap (·.block 1), ∀ i < r.2,
      ¬InLim (slot.envAt k g st.data) slotLim (r.1 + BitVec.ofNat 64 i) := fun r hr =>
    nB (Disjoint.noWrap hdisj r (List.mem_cons_of_mem _ (hmemP r hr)))
      (hdP r (hmemP r hr)).symm (by
        have := hdB _ (by rw [hpvb]; exact List.mem_singleton_self _) r hr
        exact Apart.symm (by simpa only [Nat.one_mul] using this))
  refine ⟨hpc', hrsp, σ', pv, ⟨hsaved, ?inv, mid.liveApart, ?so, ?own⟩, ⟨?fs, ⟨⟨?cap, ?ptr, hlenW,
    ?le⟩, BlocksLive.keep hblk hk, ?bytes⟩, ?oh, BlocksLive.keep mid.oblocks hk, mid.slotsLen, ?sl,
    hdisj⟩,
    mid.swap, ?moved⟩
  case inv =>
    refine c.rt.inv_frame σ' _ _ mid.inv fun p hp => hs p fun hR => ?_
    rcases hRc p hR with ⟨j, hj1, hj2, rfl⟩ | h
    · rcases mid.own _ hp with h | h | h | ⟨r, hr, h⟩
      · exact hpsNO j (by omega) h
      · have := hpsMap j (by omega)
        rw [Option.isNone_iff_eq_none] at h
        rw [h] at this
        exact absurd this (by decide)
      · exact not_inRange_off nw1 (by omega) (by omega) (.inr (by omega)) h
      · exact not_inRange_of_apart (hpsOld r hr).1 nw1 (hpsOld r hr).2 (by omega) h
    · obtain ⟨i, hi, rfl⟩ := InRange.exists (hslot p h)
      exact mid.liveApart _ ((mid.swap _).mpr (.inr (by rw [hpvb]; exact List.mem_singleton_self _)))
        i (by simpa using hi) hp
  case so =>
    refine hsame.mono fun p h => h.elim id fun h => ?_
    rcases hRc p h with ⟨j, -, hj, rfl⟩ | h
    · exact .inr (.inr (.inl (.inl (inRange_add c.ps (by omega)))))
    · rcases mid.moved with he | hh
      · have hmem : (pv.ptr, 1 * pv.cap.toNat) ∈ c.old := by
          rw [← he, hpvb]
          exact List.mem_singleton_self _
        exact .inr (.inr (.inl (.inr (.inl ⟨_, hmem, by simp only [Nat.one_mul]; exact hslot p h⟩))))
      · obtain ⟨i, hi, rfl⟩ := InRange.exists (hslot p h)
        have := ((hh _ (by rw [hpvb]; exact List.mem_singleton_self _)).2.2 i (by simpa using hi)).1
        rcases this with h' | h' | h'
        · exact .inl h'
        · exact .inr (.inr (.inr h'))
        · exact .inr (.inr (.inl (.inr (.inl h'))))
  case own =>
    intro p hp
    rcases mid.own p hp with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (InRange.of_off h (by decide) nw1)))
    · exact .inr (.inr (.inr (.inl h)))
  case fs =>
    exact FsAt.keep mid.fs hs fun i hi => n1 (lo := 0) (hi := stateSize) (by decide +kernel)
      (Nat.zero_le _) hi (by decide)
  case cap =>
    exact WordAt.keep hhdr.1 hs fun i hi => by
      rw [addr_add]
      exact n1 (lo := 240) (hi := 248) (by decide +kernel) (by omega) (by omega) (by decide)
  case ptr =>
    exact WordAt.keep hhdr.2.1 hs fun i hi => by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add, addr_add]
      exact n1 (lo := 248) (hi := 256) (by decide +kernel) (by omega) (by omega) (by decide)
  case le =>
    rw [List.length_append, length_toBytes]
    exact hroom
  case bytes =>
    refine BytesAt.append (BytesAt.keep hbytes hs fun i hi hR => ?_) hxW
    have hiC : i < pv.cap.toNat := by omega
    rcases hRc _ hR with ⟨j, -, hj, he⟩ | h
    · have hmem : (pv.ptr, 1 * pv.cap.toNat) ∈ ({ c.h with proof := pv } : PsHeap).blocks := by
        simp [PsHeap.blocks, hpvb]
      have hap : Apart pv.ptr pv.cap.toNat c.ps psSize := by
        have := Apart.symm (hdP _ hmem)
        simpa only [Nat.one_mul] using this
      refine not_inRange_of_apart hap nwB nw1 hiC ?_
      rw [he]
      exact inRange_add c.ps (by omega)
    · change (pv.ptr + BitVec.ofNat 64 i - g 22).toNat < scalarSize at h
      unfold NoWrap at nwB
      rw [hg22, BitVec.toNat_sub, toNat_add_ofNat _ i (by omega),
        toNat_add_ofNat _ c.proof.length (by omega)] at h
      omega
  case oh =>
    exact VecHdrAt.keep mid.openings hs fun i hi => by
      rw [addr_add]
      exact n1 (lo := 264) (hi := 288) (by decide +kernel) (by omega) (by omega) (by decide)
  case sl =>
    intro i hi hsl
    have hle := (mid.openings).2.2.2
    have hoc : c.h.openings.cap ≠ 0 := fun h0 => by
      rw [h0, show (0 : BitVec 64).toNat = 0 from rfl] at hle
      omega
    have hob : c.h.openings.block vecSize =
        [(c.h.openings.ptr, vecSize * c.h.openings.cap.toNat)] := by
      simp only [VecHdr.block, ite_eq_right hoc]
    have hsi := mid.slots i hi hsl
    refine BytesVecAt.keep hsi hk hs (fun j hj => ?_) (fun j hj => ?_)
    · rw [addr_add]
      exact nO (c.h.openings.ptr, vecSize * c.h.openings.cap.toNat)
        (List.mem_append_left _ (by rw [hob]; exact List.mem_singleton_self _)) _ (by
          show vecSize * i + j < vecSize * c.h.openings.cap.toNat
          rw [hVS] at hj ⊢
          omega)
    · have hle' := hsi.1.2.2.2
      have hsc : (c.h.slots[i]).cap ≠ 0 := fun h0 => by
        rw [h0, show (0 : BitVec 64).toNat = 0 from rfl] at hle'
        omega
      have hsb : (c.h.slots[i]).block 1 = [((c.h.slots[i]).ptr, 1 * (c.h.slots[i]).cap.toNat)] := by
        simp only [VecHdr.block, ite_eq_right hsc]
      exact nO ((c.h.slots[i]).ptr, 1 * (c.h.slots[i]).cap.toNat)
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem _,
          by rw [hsb]; exact List.mem_singleton_self _⟩)) _ (by show j < 1 * _; omega)
  case moved =>
    exact mid.moved.imp id fun hh b hb => let h' := hh b hb
      ⟨fun i hi => hk _ (h'.1 i hi), h'.2.1, h'.2.2⟩


omit [Host] in
/-- `Mid` reads the machine state's memory only. -/
theorem Mid.congr {c : Call} {σ' : RtState} {pv : VecHdr} {d d' : MachineData}
    (h : d'.dmem = d.dmem) (hm : Mid c σ' pv d) : Mid c σ' pv d' where
  inv := by rw [h]; exact hm.inv
  liveApart := hm.liveApart
  own := hm.own
  swap := hm.swap
  moved := hm.moved.imp id fun hh b hb => ⟨by rw [h]; exact (hh b hb).1, (hh b hb).2⟩
  fs := by rw [h]; exact hm.fs
  vec := by rw [h]; exact hm.vec
  room := hm.room
  openings := by rw [h]; exact hm.openings
  oblocks := by rw [h]; exact hm.oblocks
  slotsLen := hm.slotsLen
  slots := by rw [h]; exact hm.slots
  disj := hm.disj

omit [Host] in
/-- The proof's pointer and length, as an environment over the `ProverState` (region 1) loads
them. -/
theorem Mid.loads {c : Call} {σ' : RtState} {pv : VecHdr} {d : MachineData} (hm : Mid c σ' pv d)
    [Kraken.Labels] {E : Env} (hd : E.mem0 = d.dmem) (hb : E.base 1 = c.ps) :
    E.load 1 248 8 = pv.ptr ∧ E.load 1 256 8 = BitVec.ofNat 64 c.proof.length := by
  obtain ⟨⟨-, h8, h16, -⟩, -⟩ := hm.vec
  have e8 : c.ps + BitVec.ofNat 64 proofOff + 8#64 = E.base 1 + BitVec.ofNat 64 248 := by
    rw [hb, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
  have e16 : c.ps + BitVec.ofNat 64 proofOff + 16#64 = E.base 1 + BitVec.ofNat 64 256 := by
    rw [hb, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
  rw [e8, ← hd] at h8
  rw [e16, ← hd] at h16
  refine ⟨?_, load_of_wordAt h16⟩
  rw [load_of_wordAt h8, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **From `grown`**: the length reloaded, `slot`. -/
theorem grown_spec (hp : Placed code k) {c : Call}
    (hpsNO : ∀ i < psSize, ¬c.σ.own (c.ps + BitVec.ofNat 64 i))
    (hpsMap : Mapped c.m0.dmem c.ps psSize)
    (hpsOld : ∀ b ∈ c.old, Apart c.ps psSize b.1 b.2 ∧ NoWrap b.1 b.2)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At k c.m0 frameSize grown (X c) (Pg c) g st) :
    Eventually (step1 Host.exe) (Done c) st := by
  obtain ⟨⟨σ', pv, mid, hg22⟩, hlimbs⟩ := hA.p
  have h5 : g 5 = c.ps := hA.fixed.regs .rdi
  refine At.walk hp hA wGrown (by simp [AllOf, Stop.RetOk]) ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq hA.wf rfl
  have hl := mid.loads (E := grown.envAt k g st.data) rfl h5
  refine slot_spec hp hpsNO hpsMap hpsOld (hA.next (B := slot) hm hpc (σ := [(23, .load 1 256 8)])
    (p := 4) (lim := []) (by decide +kernel) (fresh_none (by decide)) (fun q hq => ?_)
    (fun q hq => by cases hq) (fun a h => h.elim id fun h => (not_inLim_nil h).elim)
    ⟨⟨⟨σ', pv, mid.congr hd, hg22⟩, hlimbs⟩, hl.2⟩)
  simp only [slot, List.mem_singleton] at hq
  subst hq
  have hl' := (mid.congr hd).loads (E := slot.envAt k (gOf [(23, .load 1 256 8)]
    (grown.envAt k g st.data)) st'.data) rfl h5
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [hl'.1]
  show pv.ptr + gOf [(23, .load 1 256 8)] (grown.envAt k g st.data) 23 =
    gOf [(23, .load 1 256 8)] (grown.envAt k g st.data) 22 + BitVec.ofInt 64 0
  rw [show gOf [(23, .load 1 256 8)] (grown.envAt k g st.data) 22 = g 22 from rfl, hg22,
    show gOf [(23, .load 1 256 8)] (grown.envAt k g st.data) 23 =
      (grown.envAt k g st.data).load 1 256 8 from rfl, hl.2, show BitVec.ofInt 64 0 = 0#64 from rfl,
    BitVec.add_zero]

/-- The condition of the proof's room test (`jbe .LBB148_5`): fewer than 24 bytes free. -/
abbrev full : SBool :=
  (SBool.cmp .ult .W64 (.bin .sub .W64 (.load 1 240 8) (.load 1 256 8)) (.lit 23)).or
    (SBool.cmp .eq .W64 (.bin .sub .W64 (.load 1 240 8) (.load 1 256 8)) (.lit 23))

/-- The store's writes to the state: the limbs (ghosts 19 to 21) and the tag at lane `4 c`, the
count. -/
abbrev storedAt (c : Nat) (j : Nat) : Option (Sym × Nat) :=
  stored (.bin .add .W64 (.load 1 232 8) (.lit 1)) (.var 19) (.var 20) (.var 21) c j

/-- **At the store's end, before the room test**: from `join` with `c` scalars waiting, the store
leaves the state `observed`, the rest of the `ProverState` as at the entry, and memory as at the
entry outside the stack and the state. -/
theorem stored_facts {c : Call} (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At k c.m0 frameSize join (X c) (Pj c) g st) {cc : Nat} (hcc : (g 18).toNat = cc)
    {S : SState} {st' : MachineState} (hm : Match (join.envAt k g st.data) S st'.data)
    {lim : List (Nat × Nat × Nat)} (hlim : writesWithin S lim = true)
    (hlim1 : ∀ a, InLim (join.envAt k g st.data) lim a →
      InRange c.stk.1 c.stk.2 a ∨ InRange c.ps stateSize a)
    (hfw : ∀ j < 240, findWrite 1 j S.mem = storedAt cc j) :
    Kept c.m0.dmem st'.data.dmem ∧
    SameOutside c.m0.dmem st'.data.dmem
      (fun a => InRange c.stk.1 c.stk.2 a ∨ InRange c.ps stateSize a) ∧
    FsAt st'.data.dmem c.ps (observed c.sponge c.x) ∧
    BytesVecAt c.σ st.data.dmem (c.ps + BitVec.ofNat 64 proofOff) c.h.proof c.proof ∧
    BytesVecAt c.σ st'.data.dmem (c.ps + BitVec.ofNat 64 proofOff) c.h.proof c.proof ∧
    OpenAt c c.σ st'.data.dmem ∧ Limbs c.x g := by
  obtain ⟨⟨s, hfs, hlen, hobs⟩, hc4, hlimbs, hfine⟩ := hA.p
  rw [hcc] at hlen hc4
  have h5 : g 5 = c.ps := hA.fixed.regs .rdi
  obtain ⟨hk, hs⟩ := hA.leaf hm hlim
  have hfine0 : SameOutside c.m0.dmem st.data.dmem
      (fun a => InRange c.stk.1 c.stk.2 a ∨ InRange c.ps stateSize a) :=
    hfine.mono fun a h => he.fine_in hA.fixed h
  have hfine' : SameOutside c.m0.dmem st'.data.dmem
      (fun a => InRange c.stk.1 c.stk.2 a ∨ InRange c.ps stateSize a) :=
    (hfine0.trans hs).mono fun a h => h.elim id (hlim1 a)
  have hav : ∀ p, (InRange c.stk.1 c.stk.2 p ∨ InRange c.ps stateSize p) →
      ¬InRange (c.ps + BitVec.ofNat 64 proofOff) vecSize p ∧ ∀ b ∈ c.old, ¬InRange b.1 b.2 p :=
    fun p hp => ⟨fun h => (he.avoid p hp).2 (InRange.mono h (by decide)),
      fun b hb => (he.avoid p hp).1 b (Entry.old_mem b hb)⟩
  have hkst : Kept c.m0.dmem st.data.dmem := hA.kept
  refine ⟨hk, hfine', ?_, BytesVecAt.keep_proof he.ps.2.1 hkst hfine0 hav,
    BytesVecAt.keep_proof he.ps.2.1 hk hfine' hav, ?_, hlimbs⟩
  · have hxl : c.x.toBytes.length = 24 := length_toBytes c.x
    rw [← h5, ← hobs]
    exact fsAt_stored hm hA.wf rfl (by decide) hfs hlen hc4 hfw (fun t ht => (hlimbs t ht).1)
      (fun t ht => (hlimbs t ht).2.1) (fun t ht => (hlimbs t ht).2.2)
  · refine OpenAt.keep ⟨he.ps.2.2.1, he.ps.2.2.2.1, he.ps.2.2.2.2.2.1⟩ hk hfine'
      fun p hp => ⟨fun h => (he.avoid p hp).2 ?_, fun b hb => (he.avoid p hp).1 b ?_⟩
    · obtain ⟨j, hj, rfl⟩ := InRange.exists h
      rw [addr_add]
      have nP := he.geo.2.2.1
      unfold NoWrap at nP
      have hPS : psSize = 288 := rfl
      have hPO : proofOff = 240 := rfl
      have hOO : openingsOff = 264 := rfl
      have hVS : vecSize = 24 := rfl
      unfold InRange
      rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
    · simp only [Call.oblocks, List.mem_append] at hb
      simp only [PsHeap.blocks, List.mem_append]
      rcases hb with hb | hb
      · exact .inl (.inr hb)
      · exact .inr hb

omit [Host] in
/-- The proof's capacity, pointer and length as an environment over the `ProverState` (region 1)
loads them. -/
theorem vec_loads {c : Call} {σ : RtState} {hv : VecHdr} [Kraken.Labels] {E : Env}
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

/-- The ghosts at `slot` from a store leaf: region 3 the block's pointer plus the length, ghost 23
the length. -/
abbrev σRoom : List (Nat × Sym) :=
  [(22, .bin .add .W64 (.load 1 248 8) (.load 1 256 8)), (23, .load 1 256 8)]

/-- **With room**: from the store's leaf at `.LBB148_6`, the proof's block has 24 bytes free;
`slot`, its region 3 in the proof's block. -/
theorem room_leaf (hp : Placed code k) {c : Call} (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At k c.m0 frameSize join (X c) (Pj c) g st) {cc : Nat}
    (hcc : (g 18).toNat = cc) {S : SState} {st' : MachineState}
    (hm : Match (join.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + slot.i))
    (hcond : full.eval (join.envAt k g st.data) = false)
    (hok : edgeOk σRoom join slot 3 S [(1, 0, stateSize)] = true)
    (hfw : ∀ j < 240, findWrite 1 j S.mem = storedAt cc j) :
    Eventually (step1 Host.exe) (Done c) st' := by
  have h5 : g 5 = c.ps := hA.fixed.regs .rdi
  have h4 : g 4 = reg c.m0 .rsi := hA.fixed.regs .rsi
  have hwf := hA.wf
  have nw1g : NoWrap (g 5) psSize := hwf.noWrap 1 _ _ rfl
  have nwS5 : NoWrap (g 5) stateSize := by
    unfold NoWrap at nw1g ⊢; simp only [psSize, stateSize] at nw1g ⊢; omega
  have hlimOk : writesWithin S [(1, 0, stateSize)] = true := by
    simp only [edgeOk, Bool.and_eq_true] at hok
    exact hok.2
  obtain ⟨hk, hso, hfs', hvecSt, hvec', hopen, hlimbs⟩ := stored_facts he hA hcc hm
    (lim := [(1, 0, stateSize)]) hlimOk (fun a h => .inr (h5 ▸ inLim_single rfl nwS5 h)) hfw
  obtain ⟨hcap, hptr, hlen⟩ := vec_loads (E := join.envAt k g st.data) hvecSt h5
  have hle := hvecSt.1.2.2.2
  have hcapLt := c.h.proof.cap.isLt
  have hlenN : (BitVec.ofNat 64 c.proof.length).toNat = c.proof.length := by
    rw [BitVec.toNat_ofNat]; omega
  have hroom : c.proof.length + scalarSize ≤ c.h.proof.cap.toNat := by
    by_contra hlt
    simp only [scalarSize] at hlt
    have : full.eval (join.envAt k g st.data) = true := by
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hcap, hlen]
      have hd : (c.h.proof.cap - BitVec.ofNat 64 c.proof.length).toNat =
          c.h.proof.cap.toNat - c.proof.length := by
        rw [BitVec.toNat_sub, hlenN]
        omega
      rcases Nat.lt_or_ge (c.h.proof.cap - BitVec.ofNat 64 c.proof.length).toNat 23 with h | h
      · rw [Bool.or_eq_true]
        exact .inl (decide_eq_true h)
      · have : c.h.proof.cap - BitVec.ofNat 64 c.proof.length = 23#64 :=
          BitVec.eq_of_toNat_eq (by rw [hd]; simp only [BitVec.toNat_ofNat]; omega)
        simp [this]
    rw [hcond] at this
    exact absurd this (by decide)
  have hob := VecHdr.block_of_lt (size := 1) (show c.proof.length < c.h.proof.cap.toNat by
    simp only [scalarSize] at hroom; omega)
  have hoL := he.ps.2.1.2.1 _ (by rw [hob]; exact List.mem_singleton_self _)
  have nwB : NoWrap c.h.proof.ptr c.h.proof.cap.toNat := by simpa using hoL.2.2
  have hXS : scalarSize = 24 := rfl
  have hslotN : (c.h.proof.ptr + BitVec.ofNat 64 c.proof.length).toNat =
      c.h.proof.ptr.toNat + c.proof.length := toNat_add_ofNat _ _ (by unfold NoWrap at nwB; omega)
  -- The old block is apart from the stack, the `ProverState` and the scalar.
  have hoM : (c.h.proof.ptr, 1 * c.h.proof.cap.toNat) ∈ c.h.blocks :=
    Entry.old_mem _ (by show _ ∈ c.h.proof.block 1; rw [hob]; exact List.mem_singleton_self _)
  obtain ⟨nS, nX, nP, -, -, -, -, -, -, -, aB⟩ := he.geo
  have aSlot : ∀ {b : BitVec 64} {n : Nat}, Apart c.h.proof.ptr c.h.proof.cap.toNat b n →
      Apart (c.h.proof.ptr + BitVec.ofNat 64 c.proof.length) scalarSize b n := fun h =>
    Apart.sub h (by omega) (by omega)
  have aStk : Apart c.h.proof.ptr c.h.proof.cap.toNat c.stk.1 c.stk.2 := by
    have h := (aB _ hoM).1
    unfold Apart at h ⊢
    simp only [Nat.one_mul] at h
    omega
  have ⟨fs1, fs2⟩ := he.frame_stk hA.fixed
  have hσ22 : gOf σRoom (join.envAt k g st.data) 22 =
      c.h.proof.ptr + BitVec.ofNat 64 c.proof.length := by
    show BinOp.apply .add .W64 ((join.envAt k g st.data).load 1 248 8)
      ((join.envAt k g st.data).load 1 256 8) = _
    rw [hptr, hlen]
    rfl
  have hσ23 : gOf σRoom (join.envAt k g st.data) 23 = BitVec.ofNat 64 c.proof.length := hlen
  refine slot_spec hp he.psNO he.psMap (fun b hb => he.psBlocks b (Entry.old_mem b hb))
    (hA.next (B := slot) hm hpc (σ := σRoom) (p := 3) (lim := [(1, 0, stateSize)]) hok ?fr
      (fun q hq => ?al) (fun q hq => by cases hq)
      (fun a h => h.elim id fun h => .inr (.inr (.inl (.inl (h5 ▸ InRange.mono
        (inLim_single rfl nwS5 h) (by decide))))))
      ⟨⟨⟨c.σ, c.h.proof, ?mid, hσ22⟩, hlimbs⟩, hσ23⟩)
  case fr =>
    intro r hr b n hb
    have hr3 : r = 3 := by
      by_contra hne
      have : (slot.regions (gOf σRoom (join.envAt k g st.data)))[r]? = none :=
        List.getElem?_eq_none (by simp [slot, grown, afterDuplex, Cut.regions]; omega)
      rw [this] at hb
      cases hb
    subst hr3
    have hb' : some (gOf σRoom (join.envAt k g st.data) 22, scalarSize) = some (b, n) := hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [hσ22]
    refine ⟨fun i hi => ?_, by unfold NoWrap at nwB ⊢; omega, fun r2 b2 n2 hne hb2 => ?_⟩
    · rw [addr_add]
      exact hoL.2.1 _ (by simp only [scalarSize] at hi; omega)
    · have hr2 : r2 < 3 := by
        by_contra hge
        have : (slot.regions (gOf σRoom (join.envAt k g st.data)))[r2]? = none :=
          List.getElem?_eq_none (by simp [slot, grown, afterDuplex, Cut.regions]; omega)
        rw [this] at hb2
        cases hb2
      interval_cases r2
      · have hb2' : some (g 17, frameSize + 8) = some (b2, n2) := hb2
        simp only [Option.some.injEq, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        exact aSlot (Apart.sub aStk.symm fs1 fs2).symm
      · have hb2' : some (g 5, psSize) = some (b2, n2) := hb2
        simp only [Option.some.injEq, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        rw [h5]
        exact aSlot (by
          have h := (he.psBlocks _ hoM).1
          unfold Apart at h ⊢
          simp only [Nat.one_mul] at h
          omega)
      · have hb2' : some (g 4, scalarSize) = some (b2, n2) := hb2
        simp only [Option.some.injEq, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        rw [h4]
        exact aSlot (by
          have h := (aB _ hoM).2
          unfold Apart at h ⊢
          simp only [Nat.one_mul] at h
          omega)
  case al =>
    simp only [slot, List.mem_singleton] at hq
    subst hq
    obtain ⟨-, hptr', -⟩ := vec_loads (E := slot.envAt k (gOf σRoom (join.envAt k g st.data))
      st'.data) hvec' h5
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [hptr']
    show c.h.proof.ptr + gOf σRoom (join.envAt k g st.data) 23 =
      gOf σRoom (join.envAt k g st.data) 22 + BitVec.ofInt 64 0
    rw [hσ22, hσ23, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  case mid =>
    exact {
      inv := c.rt.inv_frame c.σ _ _ he.inv fun p hp => hso p fun h => h.elim
        (fun h => he.stkNO p h hp) fun h => by
          obtain ⟨j, hj, rfl⟩ := InRange.exists h
          exact he.psNO j (by simp only [stateSize, psSize] at hj ⊢; omega) hp
      liveApart := he.liveApart
      own := fun p h => .inl h
      swap := fun b => ⟨fun h => if hb : b ∈ c.old then .inr hb else .inl ⟨h, hb⟩,
        fun h => h.elim (·.1) fun hb => (he.ps.2.1.2.1 b hb).1⟩
      moved := .inl rfl
      fs := hfs'
      vec := hvec'
      room := hroom
      openings := hopen.1
      oblocks := hopen.2.1
      slotsLen := he.ps.2.2.2.2.1
      slots := hopen.2.2
      disj := he.ps.2.2.2.2.2.2 }

/-- The ranges the walk from `join` to the call of `do_reserve_and_handle` writes: the call's
return address, the state. -/
abbrev limCall : List (Nat × Nat × Nat) := [(0, 296, 304), (1, 0, stateSize)]

/-- What `do_reserve_and_handle`, called from `m` on the proof's `Vec`, may change (`RtPost`). -/
abbrev Rres (c : Call) (m : MachineData) (p : BitVec 64) : Prop :=
  c.σ.own p ∨ scratch m c.S p ∨
    (InRange (c.ps + BitVec.ofNat 64 proofOff) 16 p ∨ InRegions c.old p) ∨ (m.dmem.get? p).isNone

/-- **Without room**: from the store's leaf at the call of `do_reserve_and_handle`, the call
stops, or grows the proof's block (`ReserveSpec`) and returns to `grown`, region 3 the 24 bytes
after the proof's in the new block. -/
theorem reserve_leaf (hp : Placed code k) {c : Call} (he : Entry c) (hR : ReserveSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At k c.m0 frameSize join (X c) (Pj c) g st)
    {cc : Nat} (hcc : (g 18).toNat = cc) {S : SState} {st1 : MachineState}
    (hm : Match (join.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (join.envAt k g st.data) k st1 (.call reserveSym 60))
    (hok : retOk [] [22] join grown 3 S limCall = true) (hlimOk : writesWithin S limCall = true)
    (hrdi : S.reg .rdi = some (.ptr 1 240)) (hrsi : S.reg .rsi = some (.load 1 256 8))
    (hrdx : S.reg .rdx = some (.lit 24)) (hrsp : S.reg .rsp = some (.ptr 0 296))
    (hfw : ∀ j < 240, findWrite 1 j S.mem = storedAt cc j) :
    Eventually (step1 Host.exe) (Done c) st1 := by
  have h5 : g 5 = c.ps := hA.fixed.regs .rdi
  have h4 : g 4 = reg c.m0 .rsi := hA.fixed.regs .rsi
  have hwf := hA.wf
  have hF : frameSize = 360 := rfl
  have hPS : psSize = 288 := rfl
  have hPO : proofOff = 240 := rfl
  have hOO : openingsOff = 264 := rfl
  have hVS : vecSize = 24 := rfl
  have hSS : stateSize = 240 := rfl
  have hXS : scalarSize = 24 := rfl
  have nw0 : NoWrap (g 17) (frameSize + 8) := hwf.noWrap 0 _ _ rfl
  have nw1g : NoWrap (g 5) psSize := hwf.noWrap 1 _ _ rfl
  have nwS5 : NoWrap (g 5) stateSize := by
    unfold NoWrap at nw1g ⊢; omega
  have hlim1 : ∀ a, InLim (join.envAt k g st.data) limCall a →
      InRange c.stk.1 c.stk.2 a ∨ InRange c.ps stateSize a := fun a h => by
    rcases inLim_cons h with h | h
    · exact .inl (he.frame_in hA.fixed (n := 304) (by omega)
        (inLim_single rfl (by unfold NoWrap at nw0 ⊢; omega) h))
    · exact .inr (h5 ▸ inLim_single rfl nwS5 h)
  obtain ⟨hk, hso, hfs1, hvecSt, hvec1, hopen1, hlimbs⟩ :=
    stored_facts he hA hcc hm hlimOk hlim1 hfw
  obtain ⟨-, -, hlen⟩ := vec_loads (E := join.envAt k g st.data) hvecSt h5
  have hle := hvecSt.1.2.2.2
  have hcapLt := c.h.proof.cap.isLt
  -- The registers at the call.
  have hrsp1 : rspOf st1.data = g 17 + BitVec.ofNat 64 296 :=
    (hm.regs .rsp _ hrsp).trans (eval_ptr (sz := frameSize + 8) rfl 296)
  have hrdi1 : reg st1.data .rdi = c.ps + BitVec.ofNat 64 proofOff := by
    rw [← h5]
    exact (hm.regs .rdi _ hrdi).trans (eval_ptr (sz := psSize) rfl 240)
  have hrsi1 : (reg st1.data .rsi).toNat = c.proof.length := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]
    show ((join.envAt k g st.data).load 1 256 8).toNat = _
    rw [hlen, BitVec.toNat_ofNat]
    omega
  have hrdx1 : (reg st1.data .rdx).toNat = 24 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx]
    rfl
  -- The stack: the callee's below RSP at the call, inside the caller's.
  have hS1 := he.stack.1
  have hS2 := he.stack.2.1
  have hn : c.n = 64 + max 296 c.S := rfl
  have hstkN := he.stk_toNat
  have hg17N := he.frame_toNat hA.fixed
  have hrsp1N : (rspOf st1.data).toNat = (rspOf c.m0).toNat - 64 := by
    rw [hrsp1, toNat_add_ofNat _ _ (by omega)]
    omega
  have hr1SN : (rspOf st1.data - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - 64 - c.S := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hin1 : ∀ p, InRange (rspOf st1.data - BitVec.ofNat 64 c.S) (c.S + 8) p →
      InRange c.stk.1 c.stk.2 p := fun p h =>
    inRange_sub h (by show (rspOf c.m0 - BitVec.ofNat 64 c.n).toNat ≤ _; omega)
      (by show _ ≤ (rspOf c.m0 - BitVec.ofNat 64 c.n).toNat + (c.n + 8); omega)
  have hsc : ∀ p, scratch st1.data c.S p → InRange c.stk.1 c.stk.2 p := fun p h =>
    hin1 p (InRange.mono h (by omega))
  have hsc0 : ∀ p, scratch st1.data c.S p → scratch c.m0 c.n p := fun p h =>
    inRange_sub h (by omega) (by omega)
  have hnsc : ∀ o, 296 ≤ o → o < 368 → ¬scratch st1.data c.S (g 17 + BitVec.ofNat 64 o) :=
    fun o h1 h2 h => by
      unfold scratch InRange at h
      rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by unfold NoWrap at nw0; omega), hr1SN,
        hg17N] at h
      omega
  obtain ⟨nS, -, nP, -, -, aSP, -, -, -, -, aB⟩ := he.geo
  -- `do_reserve_and_handle`'s precondition.
  have hpre : ReservePre c.rt c.S c.σ c.h.proof c.proof st1.data := by
    refine ⟨⟨⟨by rw [hrsp1N]; omega, by rw [hrsp1N]; omega,
      fun i hi => hk _ (he.stk_mapped (hin1 _ (inRange_add _ hi)))⟩,
      c.rt.inv_frame c.σ _ _ he.inv ?_, he.liveApart, fun p h => he.stkNO p (hsc p h)⟩,
      ?_, hrsi1, ?_, ?_⟩
    · exact fun p hp => hso p fun h => h.elim (fun h => he.stkNO p h hp) fun h => by
        obtain ⟨j, hj, rfl⟩ := InRange.exists h
        exact he.psNO j (by omega) hp
    · show BytesVecAt _ _ (reg st1.data .rdi) _ _
      rw [hrdi1]
      exact hvec1
    · show Statement.TranscriptTier.Disjoint [(reg st1.data .rdi, vecSize), stackRegion st1.data c.S]
      rw [hrdi1]
      have hpsN : (c.ps + BitVec.ofNat 64 proofOff).toNat = c.ps.toNat + 240 :=
        toNat_add_ofNat _ _ (by unfold NoWrap at nP; omega)
      unfold Apart at aSP
      unfold NoWrap at nP nS
      simp only [Call.stk, stackRegion] at aSP nS
      refine ⟨fun r hr => ?_, List.pairwise_pair.mpr ?_⟩
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl
        · unfold NoWrap
          dsimp only
          omega
        · unfold NoWrap
          simp only [stackRegion]
          omega
      · unfold Apart
        simp only [stackRegion]
        omega
    · rintro p ⟨r, hr, hin⟩
      rw [List.mem_singleton] at hr
      subst hr
      obtain ⟨j, hj, rfl⟩ := InRange.exists hin
      show ¬c.σ.own (reg st1.data .rdi + BitVec.ofNat 64 j)
      rw [hrdi1, addr_add]
      exact he.psNO _ (by simp only at hj; omega)
  -- The call: it stops, or returns as `ReservePost` says.
  have hst : st1 = ⟨st1.data, Kraken.Labels.label! reserveSym⟩ := by
    rw [← hpc.1]
  rw [hst]
  refine Eventually.bind (hR c.σ c.h.proof c.proof st1.data hpre) fun st2 h2 => ?_
  rcases h2 with ⟨hpc2, hsp2, σ', pv, ⟨hsv, hinv, hla, hso2, hown⟩, hvec2, hroom, hswap, hmoved⟩ |
    hstop
  swap
  · exact .done _ (.inr hstop)
  have hso2' : SameOutside st1.data.dmem st2.data.dmem (Rres c st1.data) := by
    have h := hso2
    rw [hrdi1] at h
    exact h
  -- The bytes the call keeps.
  have nR : ∀ p, (c.m0.dmem.get? p).isSome → ¬c.σ.own p → ¬scratch st1.data c.S p →
      ¬InRange (c.ps + BitVec.ofNat 64 proofOff) 16 p → ¬InRegions c.old p →
      ¬Rres c st1.data p := by
    intro p hmap hno hsc' hg hold h
    rcases h with h | h | (h | h) | h
    · exact hno h
    · exact hsc' h
    · exact hg h
    · exact hold h
    · have := hk p hmap
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at this
      exact absurd this (by decide)
  have nRps : ∀ j < psSize, (j < 240 ∨ 256 ≤ j) → ¬Rres c st1.data (c.ps + BitVec.ofNat 64 j) :=
    fun j hj hj' => nR _ (he.psMap j hj) (he.psNO j hj)
      (fun h => not_inRange_of_apart (Apart.symm aSP) nP nS hj (hsc _ h))
      (not_inRange_off nP hj (by decide) (by omega))
      (fun ⟨r, hr, h⟩ => not_inRange_of_apart (he.psBlocks r (Entry.old_mem r hr)).1 nP
        (he.psBlocks r (Entry.old_mem r hr)).2 hj h)
  have nRob : ∀ q ∈ c.oblocks, ∀ i < q.2, ¬Rres c st1.data (q.1 + BitVec.ofNat 64 i) :=
    fun q hq i hi => by
      obtain ⟨hnwq, hmapq, hnoq, holdq⟩ := he.clear_oblock hq
      have hqB : q ∈ c.h.blocks := by
        simp only [Call.oblocks, PsHeap.blocks, List.mem_append] at hq ⊢
        rcases hq with hq | hq
        · exact .inl (.inr hq)
        · exact .inr hq
      exact nR _ (hmapq i hi) (hnoq i hi)
        (fun h => not_inRange_of_apart (Apart.symm (aB q hqB).1) hnwq nS hi (hsc _ h))
        (fun h => not_inRange_of_apart (Apart.symm (he.psBlocks q hqB).1) hnwq nP hi
          (InRange.of_off h (by decide) nP))
        (fun ⟨r, hr, h⟩ => not_inRange_of_apart (holdq r hr) hnwq
          (he.psBlocks r (Entry.old_mem r hr)).2 hi h)
  have nRstk : ∀ p, InRange c.stk.1 c.stk.2 p → ¬scratch st1.data c.S p → ¬Rres c st1.data p :=
    fun p hin hsc' => by
      have hmap := he.stk_mapped hin
      have hno := he.stkNO _ hin
      obtain ⟨i, hi, rfl⟩ := InRange.exists hin
      exact nR _ hmap hno hsc'
        (fun h => not_inRange_of_apart aSP nS nP hi (InRange.of_off h (by decide) nP))
        (fun ⟨r, hr, h⟩ => not_inRange_of_apart (aB r (Entry.old_mem r hr)).1 nS
          (he.psBlocks r (Entry.old_mem r hr)).2 hi h)
  have hfs2 : FsAt st2.data.dmem c.ps (observed c.sponge c.x) :=
    FsAt.keep hfs1 hso2' fun i hi => nRps i (by omega) (.inl (by omega))
  have hopen2 : OpenAt c σ' st2.data.dmem := by
    refine (OpenAt.keep hopen1 hsv.2 hso2' fun p hp => ⟨fun h => ?_, fun q hq h => ?_⟩).relive
      fun q hq => (hswap q).mpr
        (.inl ⟨(hopen1.live he.ps.2.2.2.2.1 q hq).1, he.oblock_not_old hq⟩)
    · obtain ⟨j, hj, rfl⟩ := InRange.exists h
      rw [addr_add] at hp
      exact nRps _ (by omega) (.inr (by omega)) hp
    · obtain ⟨i, hi, rfl⟩ := InRange.exists h
      exact nRob q hq i hi hp
  -- The new block: room for the scalar, apart from what is clear of the runtime.
  have hroom' : c.proof.length + scalarSize ≤ pv.cap.toNat := by
    rw [hrdx1] at hroom
    exact hroom
  have hpvb := VecHdr.block_of_lt (size := 1) (show c.proof.length < pv.cap.toNat by omega)
  have hpvL := hvec2.2.1 _ (by rw [hpvb]; exact List.mem_singleton_self _)
  have nwB : NoWrap pv.ptr pv.cap.toNat := by simpa using hpvL.2.2
  have hby : ∀ b ∈ pv.block 1, ∀ i < b.2, c.σ.own (b.1 + BitVec.ofNat 64 i) ∨
      (st1.data.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨
      InRegions c.old (b.1 + BitVec.ofNat 64 i) := by
    rcases hmoved with heq | hh
    · exact fun b hb i hi => .inr (.inr ⟨b, show b ∈ c.h.proof.block 1 by rw [← heq]; exact hb,
        inRange_add b.1 hi⟩)
    · exact fun b hb i hi => ((hh b hb).2.2 i hi).1
  have hnew : ∀ {q : Region}, Clear c q → 0 < q.2 → Apart pv.ptr pv.cap.toNat q.1 q.2 :=
    fun hq hq0 => by
      have h := he.apart hk hq hq0 (b := (pv.ptr, 1 * pv.cap.toNat)) (by simp only; omega)
        (by simpa using nwB) (hby _ (by rw [hpvb]; exact List.mem_singleton_self _))
      simpa only [Nat.one_mul] using h
  have hMid : Mid c σ' pv st2.data := {
    inv := hinv
    liveApart := hla
    own := fun p hp => by
      rcases hown p hp with h | h | h | h
      · exact .inl h
      · exact .inr (.inl (none_of_kept hk h))
      · exact .inr (.inr (.inl (by rw [← hrdi1]; exact h)))
      · exact .inr (.inr (.inr h))
    swap := hswap
    moved := hmoved.imp id fun hh b hb => ⟨(hh b hb).1, (hh b hb).2.1, fun i hi =>
      ⟨((hh b hb).2.2 i hi).1.imp_right (Or.imp_left (none_of_kept hk)), ((hh b hb).2.2 i hi).2.1,
        fun hs => he.out hk he.clear_stk ((hh b hb).2.2 i hi).1 (Entry.scratch_stk hs)⟩⟩
    fs := hfs2
    vec := by rw [← hrdi1]; exact hvec2
    room := hroom'
    openings := hopen2.1
    oblocks := hopen2.2.1
    slotsLen := he.ps.2.2.2.2.1
    slots := hopen2.2.2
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
            simpa only [Nat.one_mul] using hnew (he.clear_oblock hq) (Call.oblock_pos hq))
        simpa only [PsHeap.blocks, List.append_assoc] using h }
  -- `grown`: ghost 22 the 24 bytes after the proof's.
  let g' : Nat → BitVec 64 := fun j => if j = 22 then pv.ptr + BitVec.ofNat 64 c.proof.length else g j
  have hg22 : g' 22 = pv.ptr + BitVec.ofNat 64 c.proof.length := ite_eq_left_of_eq_true _ _ (eq_true rfl)
  have hv : GOk [] [22] (join.envAt k g st.data) g' := fun j hj => by
    have : j ≠ 22 := by
      rintro rfl
      simp at hj
    exact (ite_eq_right_of_eq_false _ _ (eq_false this)).trans rfl
  have hslotN : (pv.ptr + BitVec.ofNat 64 c.proof.length).toNat = pv.ptr.toNat + c.proof.length :=
    toNat_add_ofNat _ _ (by unfold NoWrap at nwB; omega)
  have aSlot : ∀ {b : BitVec 64} {n : Nat}, Apart pv.ptr pv.cap.toNat b n →
      Apart (pv.ptr + BitVec.ofNat 64 c.proof.length) scalarSize b n := fun h =>
    Apart.sub h (by omega) (by omega)
  have ⟨fs1, fs2⟩ := he.frame_stk hA.fixed
  have hfr : Fresh st2.data grown g' 3 := by
    intro r hr b n hb
    have hr3 : r = 3 := by
      by_contra hne
      have : (grown.regions g')[r]? = none :=
        List.getElem?_eq_none (by simp [grown, afterDuplex, Cut.regions]; omega)
      rw [this] at hb
      cases hb
    subst hr3
    have hb' : some (g' 22, scalarSize) = some (b, n) := hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [hg22]
    refine ⟨fun i hi => ?_, by unfold NoWrap at nwB ⊢; omega, fun r2 b2 n2 hne hb2 => ?_⟩
    · rw [addr_add]
      exact hpvL.2.1 _ (by simp only; omega)
    · have hr2 : r2 < 3 := by
        by_contra hge
        have : (grown.regions g')[r2]? = none :=
          List.getElem?_eq_none (by simp [grown, afterDuplex, Cut.regions]; omega)
        rw [this] at hb2
        cases hb2
      interval_cases r2
      · have hb2' : some (g 17, frameSize + 8) = some (b2, n2) := hb2
        simp only [Option.some.injEq, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        exact aSlot (Apart.symm (Apart.sub (Apart.symm (hnew he.clear_stk
          (by simp only [Call.stk, stackRegion]; omega))) fs1 fs2))
      · have hb2' : some (g 5, psSize) = some (b2, n2) := hb2
        simp only [Option.some.injEq, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        rw [h5]
        exact aSlot (hnew he.clear_ps (show 0 < psSize by decide))
      · have hb2' : some (g 4, scalarSize) = some (b2, n2) := hb2
        simp only [Option.some.injEq, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        rw [h4]
        exact aSlot (hnew he.clear_x (show 0 < scalarSize by decide))
  refine grown_spec hp he.psNO he.psMap (fun b hb => he.psBlocks b (Entry.old_mem b hb))
    (at_ret (B := grown) hA hm (hpc2.trans hpc.2) hsp2 hsv hso2' rfl hok hv ?hR hfr
      (fun q hq => by cases hq) (fun q hq => by cases hq) ?hX ⟨⟨σ', pv, hMid, hg22⟩, hlimbs⟩)
  case hR =>
    intro w hw r' b nA hb hr j hj
    have hw0 : w.r = 0 ∧ 328 ≤ w.off ∧ w.off + w.n ≤ 368 := by
      simp only [grown, afterDuplex, words, List.mem_cons, List.mem_nil_iff, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hw0.1] at hr
    have hr0 : r' = 0 := by
      have : rmap [] [22] join grown 0 = some 0 := by decide +kernel
      rw [this] at hr
      exact (Option.some.inj hr).symm
    subst hr0
    have hb' : some (g 17, frameSize + 8) = some (b, nA) := hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    have hin := he.frame_in hA.fixed (n := frameSize + 8) (le_refl _)
      (inRange_add (g 17) (show w.off + j < frameSize + 8 by omega))
    exact nRstk _ hin (hnsc _ (by omega) (by omega))
  case hX =>
    intro a h
    rcases h with h | h | h
    · exact h
    · rcases inLim_cons h with h | h
      · exact .inr (.inl (he.frame_scratch hA.fixed (m := 304) (by omega)
          (inLim_single rfl (by unfold NoWrap at nw0 ⊢; omega) h)))
      · exact .inr (.inr (.inl (.inl (InRange.mono (h5 ▸ inLim_single rfl nwS5 h) (by omega)))))
    · rcases h with h | h | (h | h) | h
      · exact .inl h
      · exact .inr (.inl (hsc0 a h))
      · exact .inr (.inr (.inl (.inl (InRange.of_off h (by decide) nP))))
      · exact .inr (.inr (.inl (.inr (.inl h))))
      · exact .inr (.inr (.inr (none_of_kept hk h)))

/-- **From `join`**: the bound check passes, the scalar is stored at lane `4 c`, then the proof's
block has room (`room_leaf`) or is grown (`reserve_leaf`). -/
theorem join_spec (hp : Placed code k) {c : Call} (he : Entry c) (hR : ReserveSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At k c.m0 frameSize join (X c) (Pj c) g st) :
    Eventually (step1 Host.exe) (Done c) st := by
  have hc4 := hA.p.2.1
  have hsh := shl_two hc4
  refine At.walk hp hA wJoin (by simp [AllOf, Stop.RetOk])
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- The bound check fails: unreachable.
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      shiftCount_lit .W64 2 (by decide)] at hc
    change (!((g 18 <<< 2).ult (BitVec.ofNat 64 22))) = true ∧ True at hc
    rw [hsh.1] at hc
    exact absurd hc.1 (by decide)
  · -- The store, at the literal lane index.
    have hS : wJoin.S0 = stuck := by
      unfold stuck
      rw [wJoin]
      rfl
    have hrdi : st'.data.regs.get64 .rdi =
        (Sym.lit (4 * (g 18).toNat)).eval (join.envAt k g st.data) := by
      rw [hm.regs .rdi (.bin .shl .W64 (.var 18) (.lit 2)) rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount_lit .W64 2 (by decide)]
      exact hsh.2
    have hm' : Match (join.envAt k g st.data) (storeS (g 18).toNat) st'.data := by
      rw [storeS, ← hS]
      exact hm.withReg hrdi
    generalize hc : (g 18).toNat = cc at hm' hc4
    match cc, hc4 with
    | 0, _ =>
      exact walk_then hp wStore0 hA.wf (by simp [AllOf, Stop.RetOk]; rfl) hpc hm'
        ⟨fun st1 ⟨hm1, _, hpc1⟩ => reserve_leaf hp he hR hA hc hm1 hpc1 (by decide +kernel)
          (by decide +kernel) rfl rfl rfl rfl (by decide +kernel),
        fun st1 ⟨hm1, hc1, hpc1⟩ => room_leaf hp he hA hc hm1 hpc1 hc1.1 (by decide +kernel)
          (by decide +kernel), trivial⟩
    | 1, _ =>
      exact walk_then hp wStore1 hA.wf (by simp [AllOf, Stop.RetOk]; rfl) hpc hm'
        ⟨fun st1 ⟨hm1, _, hpc1⟩ => reserve_leaf hp he hR hA hc hm1 hpc1 (by decide +kernel)
          (by decide +kernel) rfl rfl rfl rfl (by decide +kernel),
        fun st1 ⟨hm1, hc1, hpc1⟩ => room_leaf hp he hA hc hm1 hpc1 hc1.1 (by decide +kernel)
          (by decide +kernel), trivial⟩
    | 2, _ =>
      exact walk_then hp wStore2 hA.wf (by simp [AllOf, Stop.RetOk]; rfl) hpc hm'
        ⟨fun st1 ⟨hm1, _, hpc1⟩ => reserve_leaf hp he hR hA hc hm1 hpc1 (by decide +kernel)
          (by decide +kernel) rfl rfl rfl rfl (by decide +kernel),
        fun st1 ⟨hm1, hc1, hpc1⟩ => room_leaf hp he hA hc hm1 hpc1 hc1.1 (by decide +kernel)
          (by decide +kernel), trivial⟩
    | 3, _ =>
      exact walk_then hp wStore3 hA.wf (by simp [AllOf, Stop.RetOk]; rfl) hpc hm'
        ⟨fun st1 ⟨hm1, _, hpc1⟩ => reserve_leaf hp he hR hA hc hm1 hpc1 (by decide +kernel)
          (by decide +kernel) rfl rfl rfl rfl (by decide +kernel),
        fun st1 ⟨hm1, hc1, hpc1⟩ => room_leaf hp he hA hc hm1 hpc1 hc1.1 (by decide +kernel)
          (by decide +kernel), trivial⟩

/-- **After `duplex`**: the count, zero, reloaded, then `join` on the `duplexed` sponge. -/
theorem afterDuplex_spec (hp : Placed code k) {c : Call} (he : Entry c) (hR : ReserveSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At k c.m0 frameSize afterDuplex (X c) (Pd c) g st) (h4 : c.sponge.pending.length = 4) :
    Eventually (step1 Host.exe) (Done c) st := by
  obtain ⟨hfs, hlimbs, hfine⟩ := hA.p
  refine At.walk hp hA wDuplex (by simp [AllOf, Stop.RetOk]) ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hsame := (hA.leaf hm (lim := []) (by decide +kernel)).2
  have hcount : (afterDuplex.envAt k g st.data).load 1 232 8 = BitVec.ofNat 64 0 :=
    load_count (s := duplexed c.sponge) hfs
  refine join_spec hp he hR (hA.next (B := join) hm hpc (σ := [(18, .load 1 232 8)]) (p := 3)
    (lim := []) (by decide +kernel) (fresh_none (by decide)) (fun q hq => by cases hq)
    (fun q hq => by cases hq) (fun a h => h.elim id fun h => (not_inLim_nil h).elim)
    ⟨⟨duplexed c.sponge, ?_, ?_, observed_duplexed h4 c.x⟩, ?_, hlimbs, ?_⟩)
  · exact FsAt.keep hfs hsame fun _ _ => not_inLim_nil
  · show 0 = ((afterDuplex.envAt k g st.data).load 1 232 8).toNat
    rw [hcount]
    rfl
  · show ((afterDuplex.envAt k g st.data).load 1 232 8).toNat < 4
    rw [hcount]
    decide
  · exact (hfine.trans hsame).mono fun a h => h.elim id fun h => (not_inLim_nil h).elim

omit [Host] in
/-- The scalar's limbs, loaded from its bytes (region 2). -/
theorem limbs_of [Kraken.Labels] {env : Env} {x : E} (hx : BytesAt env.mem0 (env.base 2) x.toBytes)
    {g' : Nat → BitVec 64} (h19 : g' 19 = env.load 2 0 8) (h20 : g' 20 = env.load 2 8 8)
    (h21 : g' 21 = env.load 2 16 8) : Limbs x g' := by
  have hxl : x.toBytes.length = 24 := length_toBytes x
  intro t ht
  rw [h19, h20, h21]
  exact ⟨(byteOf_load_bytes (o := 0) hx ht (by omega)).trans (by rw [Nat.zero_add]),
    byteOf_load_bytes (o := 8) hx ht (by omega), byteOf_load_bytes (o := 16) hx ht (by omega)⟩

/-- The limbs' ghosts from the entry: the scalar's three words. -/
abbrev σLimbs : List (Nat × Sym) := [(19, .load 2 0 8), (20, .load 2 8 8), (21, .load 2 16 8)]

/-- **From the entry**: the tag of `ground` is zero, then with four scalars waiting the call of
`duplex` (`afterDuplex`), else `join`; the scalar's limbs read into R14, R15 and R12. -/
theorem entry_spec (hp : Placed code k) {c : Call} (he : Entry c) (hD : DuplexSpec)
    (hR : ReserveSpec c.rt c.S) : Eventually (step1 Host.exe) (Done c) ⟨c.m0, Host.addrOf k⟩ := by
  let g := fixedG c.m0 frameSize
  have hfix : Fixed c.m0 frameSize g := ⟨fixedG_reg _ _, rfl, BitVec.sub_add_cancel _ _⟩
  have h5 : g 5 = c.ps := fixedG_reg _ _ .rdi
  have h4 : g 4 = reg c.m0 .rsi := fixedG_reg _ _ .rsi
  have hxl : c.x.toBytes.length = scalarSize := length_toBytes c.x
  have hF : frameSize = 360 := rfl
  have hDS : duplexStack = 296 := rfl
  have hSS : stateSize = 240 := rfl
  have hXS : scalarSize = 24 := rfl
  have hRS : rcSize = 192 := rfl
  have hPS : psSize = 288 := rfl
  obtain ⟨nS, nX, nP, aSR, aSX, aSP, aRP, aXP, nR, aRX, -⟩ := he.geo
  have ⟨fs1, fs2⟩ := he.frame_stk hfix
  have nwF : NoWrap (g 17) (frameSize + 8) := by unfold NoWrap at nS ⊢; omega
  have aFP : Apart (g 17) (frameSize + 8) c.ps psSize := Apart.sub aSP fs1 fs2
  have aFX : Apart (g 17) (frameSize + 8) (reg c.m0 .rsi) scalarSize := Apart.sub aSX fs1 fs2
  have aFR : Apart (g 17) (frameSize + 8) Statement.TranscriptTier.rcAddr rcSize :=
    Apart.sub aSR fs1 fs2
  have hfs : FsAt c.m0.dmem (g 5) c.sponge := h5 ▸ he.ps.1
  have hx : BytesAt c.m0.dmem (g 4) c.x.toBytes := h4 ▸ he.x
  have nw1 : NoWrap (g 5) psSize := h5 ▸ nP
  have nwS5 : NoWrap (g 5) stateSize := by unfold NoWrap at nw1 ⊢; omega
  have hwf : (entry.envAt k g c.m0).WF := by
    refine Env.wf_of ?_ ?_
    · show AllOf _ [(g 17, frameSize + 8), (g 5, psSize), (g 4, scalarSize)]
      refine ⟨⟨fun i hi => he.stk_mapped (he.frame_in hfix (le_refl _) (inRange_add _ hi)), nwF⟩,
        ⟨h5 ▸ he.psMap, nw1⟩, ⟨hxl ▸ BytesAt.mapped hx, h4 ▸ nX⟩, trivial⟩
    · show List.Pairwise _ [(g 17, frameSize + 8), (g 5, psSize), (g 4, scalarSize)]
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
        false_imp_iff, implies_true, List.Pairwise.nil, and_true]
      rw [h5, h4]
      exact ⟨⟨aFP, aFX⟩, Apart.symm aXP⟩
  have hA : At k c.m0 frameSize entry (X c) (fun _ _ => True) g ⟨c.m0, Host.addrOf k⟩ :=
    At.entry hwf trivial
  have hfsE : FsAt (entry.envAt k g c.m0).mem0 ((entry.envAt k g c.m0).base 1) c.sponge := hfs
  have hxE : BytesAt (entry.envAt k g c.m0).mem0 ((entry.envAt k g c.m0).base 2) c.x.toBytes := hx
  have htag := load_tag hfsE he.ground
  have hcount := load_count hfsE
  have hc4 := FsAt.count_le hfs
  have hcN : (BitVec.ofNat 64 c.sponge.pending.length).toNat = c.sponge.pending.length := by
    rw [BitVec.toNat_ofNat]
    omega
  -- Writes in the frame keep the state (region 1) and the round constants.
  have keepFs : ∀ {d d' : DataMem}, FsAt d (g 5) c.sponge →
      SameOutside d d' (InLim (entry.envAt k g c.m0) [(0, 0, frameSize)]) → FsAt d' (g 5) c.sponge :=
    fun h hs => FsAt.keep h hs fun i hi =>
      not_inLim hwf (r' := 1) rfl (by decide) (by decide +kernel) (Nat.zero_le _) hi
  have lim0 : ∀ {a : BitVec 64} {hi : Nat}, hi ≤ frameSize →
      InLim (entry.envAt k g c.m0) [(0, 0, hi)] a → InRange (g 17) frameSize a :=
    fun hhi h => InRange.mono (inLim_single rfl (by unfold NoWrap at *; omega) h) hhi
  have lim1 : ∀ {a : BitVec 64}, InLim (entry.envAt k g c.m0) [(1, 0, stateSize)] a →
      InRange c.ps stateSize a := fun h => h5 ▸ inLim_single rfl nwS5 h
  have fine : ∀ {a : BitVec 64}, InRange (g 17) frameSize a → X c g a := fun h =>
    .inr (.inl (he.frame_scratch hfix (le_refl _) h))
  refine At.walk hp hA wEntry (by simp [AllOf, Stop.RetOk]; rfl)
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- A grind's challenge waits: unreachable.
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, htag] at hc
    exact absurd hc.1 (by decide)
  · -- Fewer than four scalars wait: `join`.
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hcount] at hc
    have hne : c.sponge.pending.length ≠ 4 := fun h => by
      rw [h] at hc
      exact absurd hc.1 (by decide)
    have hsame := (hA.leaf hm (lim := [(0, 0, frameSize)]) (by decide +kernel)).2
    refine join_spec hp he hR (hA.next (B := join) hm hpc (σ := (18, .load 1 232 8) :: σLimbs)
      (p := 3) (lim := [(0, 0, frameSize)]) (by decide +kernel) (fresh_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim id fun h => fine (lim0 (le_refl _) h))
      ⟨⟨c.sponge, keepFs hfs hsame, ?_, rfl⟩, ?_, limbs_of hxE rfl rfl rfl,
        hsame.mono fun a h => .inl (lim0 (le_refl _) h)⟩)
    · show _ = ((entry.envAt k g c.m0).load 1 232 8).toNat
      rw [hcount, hcN]
    · show ((entry.envAt k g c.m0).load 1 232 8).toNat < 4
      rw [hcount, hcN]
      omega
  · -- Four scalars wait: `duplex`, its output in the frame at 304.
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hcount] at hc
    have h4 : c.sponge.pending.length = 4 := by
      have := hc.1
      simp only [Bool.not_eq_false', beq_iff_eq] at this
      have := congrArg BitVec.toNat this
      rw [hcN] at this
      exact this
    have ⟨hk1, hs1⟩ := hA.leaf hm (lim := [(0, 0, frameSize)]) (by decide +kernel)
    have hrsp1 : rspOf st1.data = g 17 + BitVec.ofNat 64 296 :=
      (hm.regs .rsp (.ptr 0 296) rfl).trans (eval_ptr (sz := frameSize + 8) rfl 296)
    have hrdi1 : reg st1.data .rdi = g 17 + BitVec.ofNat 64 304 :=
      (hm.regs .rdi (.ptr 0 304) rfl).trans (eval_ptr (sz := frameSize + 8) rfl 304)
    have hrsi1 : reg st1.data .rsi = g 5 :=
      (hm.regs .rsi (.ptr 1 0) rfl).trans
        ((eval_ptr (sz := psSize) rfl 0).trans (BitVec.add_zero _))
    have hbase1 : rspOf st1.data - BitVec.ofNat 64 duplexStack = g 17 := by
      rw [hrsp1, BitVec.add_sub_cancel]
    have hS : (g 17).toNat + (frameSize + 8) ≤ 2 ^ 64 := nwF
    have hQ : ∀ d2, DuplexPost c.sponge st1.data d2 →
        SameOutside st1.data.dmem d2.dmem
          (InLim (entry.envAt k g c.m0) [(0, 0, 328), (1, 0, stateSize)]) ∧ Saved st1.data d2 := by
      intro d2 ⟨_, _, hso, hsv⟩
      refine ⟨hso.mono fun a h => ?_, hsv⟩
      rw [hrsi1, hrdi1] at h
      rcases h with h | h | h
      · exact inLim_of_mem (q := (1, 0, stateSize)) (by simp) (inLim_of_inRange rfl nwS5 h)
      · exact inLim_of_mem (q := (0, 0, 328)) (by simp)
          (inLim_of_inRange_off rfl (by unfold NoWrap; omega) (by decide) h)
      · unfold scratch at h
        rw [hbase1] at h
        exact inLim_of_mem (q := (0, 0, 328)) (by simp)
          (inLim_of_inRange rfl (by unfold NoWrap; omega) (InRange.mono h (by decide)))
    refine Eventually.bind (At.call (B := afterDuplex) (X' := X c) (P' := Pd c) hA hm hpc
      (hD c.sponge) ?pre hQ rfl (σ := σLimbs) (res := []) (p := 3) (lim := [(0, 0, frameSize)])
      (by decide +kernel) fun st2 hq => ⟨fresh_none (by decide), (fun q hq => by cases hq),
        (fun q hq => by cases hq), fun a h => ?_, ?_⟩) fun st2 hA2 => afterDuplex_spec hp he hR hA2 h4
    case pre =>
      have hfs1 := keepFs hfs hs1
      refine ⟨⟨?_, ?_, ?_⟩, ?_, hrsi1 ▸ hfs1, ?_, ?_⟩
      · rw [hrsp1, toNat_add_ofNat _ _ (by omega)]
        omega
      · rw [hrsp1, toNat_add_ofNat _ _ (by omega)]
        omega
      · rw [hbase1]
        exact fun i hi => hk1 _ (hwf.mapped 0 (g 17) _ rfl i (by omega))
      · exact BytesAt.keep he.rc hs1 fun i hi =>
          not_inLim_of_apart (hi := frameSize) rfl (by omega) nwF (Apart.symm aFR) nR hi
      · show Mapped _ (reg st1.data .rdi) _
        rw [hrdi1]
        intro i hi
        rw [addr_add]
        exact hk1 _ (hwf.mapped 0 (g 17) _ rfl (304 + i) (by omega))
      · have hoN : (g 17 + BitVec.ofNat 64 304).toNat = (g 17).toNat + 304 :=
          toNat_add_ofNat _ _ (by omega)
        have hsr : stackRegion st1.data duplexStack = (g 17, 304) := by
          unfold stackRegion
          rw [hbase1]
        rw [hrsi1, hrdi1, hsr, h5]
        generalize g 17 + BitVec.ofNat 64 304 = out at hoN ⊢
        refine disjoint4_iff.mpr ⟨⟨?_, nR, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          unfold NoWrap Apart at * <;> omega
    · rcases h with h | h | h
      · exact h
      · exact fine (lim0 (le_refl _) h)
      · rcases inLim_cons h with h | h
        · exact fine (lim0 (by decide) h)
        · exact .inr (.inr (.inl (.inl (InRange.mono (lim1 h) (by decide)))))
    · obtain ⟨_, hfs2, hso, _⟩ := hq
      exact ⟨show FsAt st2.data.dmem (g 5) (duplexed c.sponge) from hrsi1 ▸ hfs2,
        limbs_of hxE rfl rfl rfl,
        (hs1.trans (hQ _ ⟨‹_›, hfs2, hso, ‹_›⟩).1).mono fun a h => h.elim
          (fun h => .inl (lim0 (le_refl _) h)) fun h => by
            rcases inLim_cons h with h | h
            · exact .inl (lim0 (by decide) h)
            · exact .inr (show InRange (g 5) stateSize a from h5 ▸ lim1 h)⟩
end

/-- **`add_scalar` meets its contract** given `duplex`'s and `do_reserve_and_handle`'s, on an
entry whose return address is not the runtime's (`RetFree`). -/
theorem add_scalar_spec [Host] {k : Nat} (hp : Placed code k) (rt : Runtime) (S : Nat)
    (hD : DuplexSpec) (hR : ReserveSpec rt S) (σ : RtState) (sponge : Sponge) (proof : List UInt8)
    (openings : List (List UInt8)) (h : PsHeap) (x : E) :
    SpecOrStop (Kraken.label! addScalarSym)
      (fun m => AddScalarPre rt S σ sponge proof openings h x m ∧ RetFree σ m)
      (AddScalarPost rt S σ sponge proof openings h x) := by
  intro m0 ⟨⟨⟨⟨hstack, hinv, hla, hscr⟩, hps, hdisj, hno⟩, hrc, hg, hx⟩, hret⟩
  have hl : Kraken.label! addScalarSym = Host.addrOf k := hp.label (j := 0) rfl
  rw [hl]
  exact entry_spec hp (c := ⟨rt, S, σ, sponge, proof, openings, h, x, m0⟩)
    ⟨hstack, hinv, hla, hscr, hret, hps, hdisj, hno, hrc, hg, hx⟩ hD hR

end

end ProverAsm.Transcript.X64Tier.AddScalar
