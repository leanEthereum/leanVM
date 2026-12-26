module

public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateAddRoot
public import Elf.X64.Sym.Cfg.At
public import ProverAsm.Transcript.X64Tier.Common
public meta import Elf.X64.Sym.Cfg.At
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateAddRoot
public meta import Bridge.ProverAsm.Statement.TranscriptTier.Contracts

/-!
# `ProverState::add_root` of the x86v3clmul tier: its cuts and the facts at them

The cuts of `add_root` (`AddRoot.lean` proves the function's contract), a call (`Call`), the facts
at each cut (`Pj`, `Po`, `Pd`, `Pr`, `Mid`, `Pg`, `Pt`), and lemmas on the `ProverState`'s openings
and blocks.

The function, by its cuts (`Elf.X64.Sym.Cfg`), its frame the 384 bytes
from `frameSize` below the entry's RSP (region 0: the scratch stack, the root's halves spilled at
304 and 320, `duplex`'s output at 336, the pushed RBX and R14 at 360 and 368, the return address
at 376), the `ProverState` at RDI (region 1) and the root at RSI (region 2). The frame's base is
16-byte aligned (`alignFact 0 16`): the halves move with `vmovaps`.

- `entry`: the tag of `ground` zero (else `panic_fmt`, directive 68), the root's halves loaded
  (lanes, ghosts 19 to 22), the second spilled at 320; with four scalars waiting the first spilled
  at 304 and the call of `duplex` (`afterDuplex1`), else `join1`;
- `afterDuplex1`: the first half reloaded, the count reloaded, `join1`;
- `join1` (`.LBB154_3`): the count `c < 4` (ghost 18): the bound check (`slice_index_fail`,
  directive 63), then the walk stops at the store at lane `4 c`; per `c` the walk goes on from
  there with RDI the literal lane (`wStore1`): the first half stored, the count incremented, `obs1`;
- `obs1`: the first half observed, the count in RDI (ghost 18): the tag's byte checked, then with
  four scalars waiting the call of `duplex` (`afterDuplex2`), else `join2`;
- `afterDuplex2`, `join2` (`.LBB154_10`), `wStore2`: as for the first half, the second reloaded from
  320, up to `obs2`;
- `obs2`: the root's halves observed; the proof's room tested: with fewer than 32 bytes free the
  call of `do_reserve_and_handle` (`grown`), else `slot`;
- `grown`: the 32 bytes after the proof's bytes (region 3, ghost 24), the length reloaded, `slot`;
- `slot` (`.LBB154_6`): RSI the proof's length (ghost 25): the root's 32 bytes stored at region 3,
  the length increased by 32, the return.
-/

namespace ProverAsm.Transcript.X64Tier.AddRoot

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open NativeProver.Transcript
open ProverX64V3Clmul.Transcript.ProverStateAddRoot (code)

@[expose] public section

/-- The frame below the entry's RSP: two pushes, a 56-byte frame, the call of `duplex`'s return
address and stack. -/
abbrev frameSize : Nat := 72 + 8 + duplexStack

/-- The frame's words: the pushed RBX and R14, the return address. -/
def words : List Write :=
  [⟨0, 360, 8, .var Reg64.rbx.idx⟩, ⟨0, 368, 8, .var Reg64.r14.idx⟩, ⟨0, 376, 8, .var 16⟩]

/-- The root's first half spilled at 304 (ghosts 19 and 20). -/
def half1 : List Write := [⟨0, 304, 8, .var 19⟩, ⟨0, 312, 8, .var 20⟩]

/-- The root's second half spilled at 320 (ghosts 21 and 22). -/
def half2 : List Write := [⟨0, 320, 8, .var 21⟩, ⟨0, 328, 8, .var 22⟩]

/-- The frame's base is 16-byte aligned. -/
def aligned : List (Sym × Nat) := [alignFact 0 16]

/-- The regions: the frame, the `ProverState`, the root. -/
def rs : List (Nat × Nat) := [(17, frameSize + 8), (Reg64.rdi.idx, psSize), (Reg64.rsi.idx, digestSize)]

/-- The entry: the frame, the `ProverState` at RDI, the root at RSI; the call of `duplex` returns
to directive 18. -/
def entry : Cut :=
  { Cut.entry frameSize [(Reg64.rdi.idx, psSize), (Reg64.rsi.idx, digestSize)] 18 with
    bounds := aligned }

/-- The callee-saved registers after the prologue: RBX the `ProverState`, R14 the root, RSP at
304. -/
def saved : List (Reg64 × Sym) :=
  [(.rbx, .ptr 1 0), (.r14, .ptr 2 0), (.rsp, .ptr 0 304), (.rbp, .var Reg64.rbp.idx),
    (.r12, .var Reg64.r12.idx), (.r13, .var Reg64.r13.idx), (.r15, .var Reg64.r15.idx)]

/-- After the first `duplex`: the halves in the frame. -/
def afterDuplex1 : Cut where
  i := 18
  rs := rs
  regs := saved
  words := words ++ half1 ++ half2
  bounds := aligned

/-- `.LBB154_3`: RDI the count (ghost 18), XMM1 the first half. -/
def join1 : Cut where
  i := 20
  rs := rs
  regs := (.rdi, .var 18) :: saved
  vregs := [(.mm1, [.var 19, .var 20])]
  words := words ++ half2

/-- After the first half is observed: RDI the count (ghost 18); the call of `duplex` returns to
directive 37. -/
def obs1 : Cut where
  i := 30
  rs := rs
  regs := (.rdi, .var 18) :: saved
  words := words ++ half2
  ret := 37

/-- After the second `duplex`. -/
def afterDuplex2 : Cut where
  i := 37
  rs := rs
  regs := saved
  words := words ++ half2

/-- `.LBB154_10`: RDI the count (ghost 18). -/
def join2 : Cut where
  i := 38
  rs := rs
  regs := (.rdi, .var 18) :: saved
  words := words ++ half2
  bounds := aligned

/-- After the second half is observed; the call of `do_reserve_and_handle` returns to directive
77. -/
def obs2 : Cut where
  i := 47
  rs := rs
  regs := saved
  words := words
  ret := 77

/-- After `do_reserve_and_handle`: the 32 bytes after the proof's bytes (region 3, ghost 24). -/
def grown : Cut where
  i := 77
  rs := rs ++ [(24, digestSize)]
  regs := saved
  words := words

/-- `.LBB154_6`: RSI the proof's length (ghost 25), the block's pointer plus the length region 3. -/
def slot : Cut where
  i := 52
  rs := grown.rs
  regs := (.rsi, .var 25) :: saved
  words := words
  aliases := [(.bin .add .W64 (.load 1 248 8) (.var 25), 3, 0)]

/-- The cuts of the walks: `join1`, `obs1`, `join2`, `obs2`, `slot`, and the labels of the two
panics. -/
def cuts : List Nat := [20, 30, 38, 47, 52, 63, 68]

/-- The state where the walk from `join1` stops, at the store. -/
def stuck1 : SState :=
  match (run code (jumpTable code) cuts join1.i join1.S).bind (·.getLast?) with
  | some lf => lf.S
  | none => init []

/-- The state where the walk from `join2` stops, at the store. -/
def stuck2 : SState :=
  match (run code (jumpTable code) cuts join2.i join2.S).bind (·.getLast?) with
  | some lf => lf.S
  | none => init []

/-- At the first store with `c` scalars waiting: RDI the lane index `4 c`. -/
def store1S (c : Nat) : SState := stuck1.setReg .rdi (some (.lit (4 * c)))

/-- At the second store with `c` scalars waiting. -/
def store2S (c : Nat) : SState := stuck2.setReg .rdi (some (.lit (4 * c)))


/-! ## The call -/

/-- A call of `add_root`: the runtime and the stack its callees take, the runtime's state, the
sponge, the proof's bytes, the openings and their heap, the root, the entry state. -/
structure Call extends PsCall where
  root : Digest256

instance : CoeOut Call PsCall := ⟨Call.toPsCall⟩

namespace Call

/-- The call's stack. -/
abbrev n (c : Call) : Nat := addRootStack c.S

/-- The root's address. -/
abbrev ra (c : Call) : BitVec 64 := reg c.m0 .rsi

/-- The call's stack region. -/
abbrev stk (c : Call) : Region := stackRegion c.m0 c.n

/-- The root's 32 bytes. -/
abbrev bs (c : Call) : List UInt8 := KeccakHash.digestBytes c.root

/-- The root's first half. -/
abbrev h1 (c : Call) : E := (KeccakHash.digestHalves c.root).1

/-- The root's second half. -/
abbrev h2 (c : Call) : E := (KeccakHash.digestHalves c.root).2

/-- The sponge after the first half is observed. -/
abbrev s1 (c : Call) : Sponge := observed c.sponge c.h1

/-- The frame's base: `frameSize` below the entry's RSP. -/
abbrev base (c : Call) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 frameSize

end Call

/-! ## The facts at each cut -/

/-- The root's lanes in ghosts 19 to 22, byte by byte. -/
def Lanes (bs : List UInt8) (g : Nat → BitVec 64) : Prop :=
  ∀ t < 8, byteOf (g 19) t = bs.getD t 0 ∧ byteOf (g 20) t = bs.getD (8 + t) 0 ∧
    byteOf (g 21) t = bs.getD (16 + t) 0 ∧ byteOf (g 22) t = bs.getD (24 + t) 0

/-- Before the proof's block is grown: memory as at the entry but in the frame's scratch stack and
the Fiat-Shamir state. -/
def Fine (c : Call) (d : MachineData) : Prop :=
  SameOutside c.m0.dmem d.dmem fun a => InRange c.base frameSize a ∨ InRange c.ps stateSize a

/-- What a run may change: `RtPost`'s, the caller giving the `ProverState` and the proof's old
block. -/
def X (c : Call) (_ : Nat → BitVec 64) (a : BitVec 64) : Prop :=
  c.σ.own a ∨ scratch c.m0 c.n a ∨ (InRange c.ps psSize a ∨ InRegions c.old a ∨ False) ∨
    (c.m0.dmem.get? a).isNone

/-- After a `duplex` before the half `x` is observed: the state of the `duplexed` sponge `s0`, the
lanes, nothing else written, the direction flag clear. -/
def Pd (c : Call) (s0 : Sponge) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  FsAt d.dmem c.ps (duplexed s0) ∧ s0.pending.length = 4 ∧ Lanes c.bs g ∧ Fine c d ∧ d.df = false

/-- At a join, before the half `x` is observed into `s0`: the state of a sponge whose `observe` of
`x` is `s0`'s, with `c < 4` scalars waiting (ghost 18), the lanes, nothing else written, the
direction flag clear. -/
def Pj (c : Call) (s0 : Sponge) (x : E) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∃ s, FsAt d.dmem c.ps s ∧ s.pending.length = (g 18).toNat ∧ observed s x = observed s0 x) ∧
    (g 18).toNat < 4 ∧ Lanes c.bs g ∧ Fine c d ∧ d.df = false

/-- At `obs1`: the first half observed, the count (ghost 18), the lanes, nothing else written,
the direction flag clear. -/
def Po (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  FsAt d.dmem c.ps c.s1 ∧ c.s1.pending.length = (g 18).toNat ∧ Lanes c.bs g ∧ Fine c d ∧
    d.df = false

/-- At `obs2`: the root observed, nothing else written, the direction flag clear. -/
def Pr (c : Call) (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  FsAt d.dmem c.ps (rootObserved c.sponge c.root) ∧ Fine c d ∧ d.df = false

/-- **The run with room for the root**: the runtime at `σ'`, the proof's `Vec` (capacity and
pointer `pv`) holding the proof with 32 bytes free, the state with the root observed, the root, the
rest of the `ProverState` as at the entry; the runtime's GOT slots in place and its threads
the entry's, the proof's header none of the runtime's, the proof's block apart from the stack. -/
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
  fs : FsAt d.dmem c.ps (rootObserved c.sponge c.root)
  root : BytesAt d.dmem c.ra c.bs
  vec : BytesVecAt σ' d.dmem (c.ps + BitVec.ofNat 64 proofOff) pv c.proof
  room : c.proof.length + digestSize ≤ pv.cap.toNat
  openings : VecHdrAt d.dmem (c.ps + BitVec.ofNat 64 openingsOff) c.h.openings c.openings.length
  oblocks : BlocksLive σ' d.dmem (c.h.openings.block vecSize)
  slotsLen : c.h.slots.length = c.openings.length
  slots : ∀ i (hi : i < c.openings.length) (hs : i < c.h.slots.length),
    BytesVecAt σ' d.dmem (c.h.openings.ptr + BitVec.ofNat 64 (vecSize * i)) c.h.slots[i]
      c.openings[i]
  disj : Disjoint ((c.ps, psSize) :: { c.h with proof := pv }.blocks)
  stkApart : ∀ b ∈ pv.block 1, Apart c.stk.1 c.stk.2 b.1 b.2

/-- At `grown`: `Mid`, region 3 the 32 bytes after the proof's, the direction flag clear. -/
def Pg [Kraken.Labels] (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∃ σ' pv, Mid c σ' pv d ∧ g 24 = pv.ptr + BitVec.ofNat 64 c.proof.length) ∧ d.df = false

/-- At `slot`: `grown`'s facts, the proof's length (ghost 25). -/
def Pt [Kraken.Labels] (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Pg c g d ∧ g 25 = BitVec.ofNat 64 c.proof.length


end

end ProverAsm.Transcript.X64Tier.AddRoot
