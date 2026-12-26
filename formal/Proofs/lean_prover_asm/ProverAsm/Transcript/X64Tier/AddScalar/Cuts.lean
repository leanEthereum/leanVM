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
structure Call extends PsCall where
  x : E

instance : CoeOut Call PsCall := ⟨Call.toPsCall⟩

namespace Call

/-- The call's stack. -/
abbrev n (c : Call) : Nat := addScalarStack c.S

/-- The call's stack region. -/
abbrev stk (c : Call) : Region := stackRegion c.m0 c.n

end Call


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

/-- After `duplex`: the state of the `duplexed` sponge, the limbs, nothing else written, the
direction flag clear. -/
def Pd (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  FsAt d.dmem (g 5) (duplexed c.sponge) ∧ Limbs c.x g ∧ Fine c.m0 g d ∧ d.df = false

/-- At `join`: the state of a sponge whose `observe` is `sponge`'s, with `c < 4` scalars waiting
(ghost 18), the limbs, nothing else written, the direction flag clear. -/
def Pj (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∃ s, FsAt d.dmem (g 5) s ∧ s.pending.length = (g 18).toNat ∧
    observed s c.x = observed c.sponge c.x) ∧ (g 18).toNat < 4 ∧ Limbs c.x g ∧ Fine c.m0 g d ∧
    d.df = false

/-- **The run with room for the scalar**: the runtime at `σ'`, the proof's `Vec` (capacity and
pointer `pv`) holding the proof with 24 bytes free, the state `observed`, the rest of the
`ProverState` as at the entry; the runtime's GOT slots in place and its threads the entry's, the
proof's header none of the runtime's, the proof's block apart from the stack. -/
structure Mid [Kraken.Labels] (c : Call) (σ' : RtState) (pv : VecHdr) (d : MachineData) : Prop where
  inv : c.rt.Inv σ' d.dmem
  liveApart : LiveApart σ' d.dmem
  got : GotSlots σ' d.dmem
  threads : SameThreads c.σ σ'
  vecNO : NotOwned σ' [(c.ps + BitVec.ofNat 64 proofOff, 16)]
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
  stkApart : ∀ b ∈ pv.block 1, Apart c.stk.1 c.stk.2 b.1 b.2

/-- At `grown`: `Mid`, region 3 the 24 bytes after the proof's, the limbs, the direction flag
clear. -/
def Pg [Kraken.Labels] (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∃ σ' pv, Mid c σ' pv d ∧ g 22 = pv.ptr + BitVec.ofNat 64 c.proof.length) ∧ Limbs c.x g ∧
    d.df = false

/-- At `slot`: `grown`'s facts, the proof's length (ghost 23). -/
def Pt [Kraken.Labels] (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Pg c g d ∧ g 23 = BitVec.ofNat 64 c.proof.length


end

end ProverAsm.Transcript.X64Tier.AddScalar
