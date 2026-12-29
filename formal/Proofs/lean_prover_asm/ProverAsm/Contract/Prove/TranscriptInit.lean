module

public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts

/-!
# `ProverState::new` inlined into `cpu::prove_execution`: the fragment's contract

rustc inlines `ProverState::new` (`FiatShamirState::new`, then `from_fs`) at its one caller in the pinned prover,
`cpu::prove_execution`. It has no symbol of its own: the ingested `TranscriptProverStateProverState` is
`drop_glue::<ProverState>`. The fragment starts at `.LBB325_466`, after the witness is built, and stops at the first
instruction of the first inlined `add_scalar` (`cmpq $0, 960(%rsp)`).

It reads the program's Fiat-Shamir IV (32 bytes at `184(%rbp)`) and the public input (48 bytes at `(%r9)`: two
scalars, each two lanes and a zero third limb, `piBytes`), writes the seed's lanes into a `FiatShamirState` at
`480(%rsp)`, calls `duplex` on it (the challenge goes to `1344(%rsp)` and is not used), and moves the state into the
`ProverState` at `960(%rsp)`, its proof and its openings empty (`InitPost`). It calls no allocator, so it states
nothing of the runtime: an invariant of the runtime crosses it by `InitPost`'s frame.
-/

@[expose] public section

namespace ProverAsm.Contract.Transcript

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (FragmentOrStop frameAt)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

/-- The public input's words at `(%r9)`: each scalar two lanes of the digest and a zero third limb. -/
def piWords (pi : Digest256) : List UInt64 := [pi[0], pi[1], 0, pi[2], pi[3], 0]

/-- The public input's 48 bytes at `(%r9)`. -/
def piBytes (pi : Digest256) : List UInt8 := (piWords pi).flatMap wordBytes

/-- The address of the program's Fiat-Shamir IV. -/
def ivAddr (m : MachineData) : BitVec 64 := reg m .rbp + 184#64

/-- The read-only bytes the fragment and `duplex` read: the round constants, the IV, the public input. -/
def initReads [Kraken.Labels] (m : MachineData) : List Region :=
  [(rcAddr, rcSize), (ivAddr m, digestSize), (reg m .r9, 48)]

/-- The frame's slots the fragment writes, `(offset from RSP, bytes)`: two addresses it spills (`112`, `144`), R8
(`896`) and the public input's lanes (`912`, `1336`, `128`, `904`), the seed's state (`480`), `duplex`'s challenge
(`1344`) and the `ProverState` (`960`). -/
def initSlots : List (Nat × Nat) :=
  [(112, 8), (128, 8), (144, 8), (480, 240), (896, 24), (960, 288), (1336, 32)]

/-- The regions of `initSlots`. -/
def initFrame (m : MachineData) : List Region := initSlots.map fun s ↦ (frameAt m s.1, s.2)

/-- **The entry state**, with `S` bytes of stack below RSP: the direction flag clear, RSP `0` modulo `16`
(`prove_execution`'s body: an aligned move writes `1216(%rsp)`), the enclosing frame's 2888 bytes from RSP data
memory,
the round constants at their label, the IV at `184(%rbp)` and the public input at `(%r9)`; the bytes read apart from
the stack and the frame (they may share bytes with each other: nobody writes them). -/
structure InitPre [Kraken.Labels] (S : Nat) (iv pi : Digest256) (m : MachineData) : Prop where
  df : m.df = false
  align : (rspOf m).toNat % 16 = 0
  stack : StackOk m S
  noWrap : NoWrap (rspOf m) 2888
  frame : Mapped m.dmem (rspOf m) 2888
  rc : RcAt m.dmem
  iv : BytesAt m.dmem (ivAddr m) (digestBytes iv)
  pi : BytesAt m.dmem (reg m .r9) (piBytes pi)
  readsNoWrap : ∀ r ∈ initReads m, NoWrap r.1 r.2
  readsApart : ∀ r ∈ initReads m, Apart r.1 r.2 (rspOf m - BitVec.ofNat 64 S) (S + 2888)

/-- The heap of a new `ProverState`: two empty `Vec`s, dangling pointers aligned to `1` and `8`, no block. -/
def initHeap : PsHeap := ⟨⟨0, 1⟩, ⟨0, 8⟩, []⟩

/-- The frame's words the fragment leaves for the code after it: `(offset from RSP, value)`. -/
def initWords (pi : Digest256) (m : MachineData) : List (Nat × BitVec 64) :=
  [(896, reg m .r8), (904, pi[3].toBitVec), (912, pi[0].toBitVec), (1336, pi[1].toBitVec),
    (128, pi[2].toBitVec), (112, frameAt m 1344), (144, frameAt m 480)]

/-- **The state at the stop**: RSP and the callee-saved registers as at the start; at
`960(%rsp)` a `ProverState` whose sponge is the specification's initial one (`seeded`: the permutation of the IV and
the public input, nothing waiting, no grind's challenge), its proof and openings empty; the spilled words; each byte
off the stack below RSP and off the frame's slots `initSlots` as at the start. Of these regions it says no more, not
that they are mapped. -/
structure InitPost (S : Nat) (iv pi : Digest256) (m m' : MachineData) : Prop where
  df : m'.df = false
  rsp : rspOf m' = rspOf m
  saved : Saved m m'
  fs : FsAt m'.dmem (frameAt m 960) (seeded iv pi)
  proof : VecHdrAt m'.dmem (frameAt m 960 + BitVec.ofNat 64 proofOff) initHeap.proof 0
  openings : VecHdrAt m'.dmem (frameAt m 960 + BitVec.ofNat 64 openingsOff) initHeap.openings 0
  words : ∀ w ∈ initWords pi m, WordAt m'.dmem (frameAt m w.1) 8 w.2.toNat
  same : SameOutside m.dmem m'.dmem fun p ↦ scratch m S p ∨ InRegions (initFrame m) p

/-- **The fragment's contract**, from `start` to `stop`: under `duplex`'s contract on raw lanes, whose call takes
`duplexStack + 8` bytes below RSP. -/
def InitSpec [Host] (S : Nat) (start stop : Int64) : Prop :=
  duplexStack + 8 ≤ S → DuplexRawSpec → ∀ iv pi, FragmentOrStop start stop (InitPre S iv pi) (InitPost S iv pi)

/-- **The `ProverState` at the stop**, in the form the transcript's methods ask (`ProverStateAt`), at any state of the
runtime: it owns no block. -/
theorem InitPost.proverState {S : Nat} {iv pi : Digest256} {m m' : MachineData} (h : InitPost S iv pi m m')
    (hnw : NoWrap (frameAt m 960) psSize) (σ : RtState) :
    ProverStateAt σ m'.dmem (frameAt m 960) (seeded iv pi) [] [] initHeap := by
  refine ⟨h.fs, ⟨h.proof, fun b hb ↦ ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩, h.openings, fun b hb ↦ ?_, rfl,
    fun i hi ↦ absurd hi (Nat.not_lt_zero _), fun r hr ↦ ?_, ?_⟩
  · simp [initHeap, VecHdr.block] at hb
  · simp [initHeap, VecHdr.block] at hb
  · simp only [PsHeap.blocks, initHeap, VecHdr.block, ↓reduceIte, List.flatMap_nil, List.append_nil,
      List.mem_singleton] at hr
    rw [hr]
    exact hnw
  · simp [PsHeap.blocks, initHeap, VecHdr.block]

end ProverAsm.Contract.Transcript

end
