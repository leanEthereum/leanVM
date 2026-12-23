module

public import Bridge.ProverAsm.Statement.Transcript.Layout
public import Bridge.ProverAsm.Statement.Runtime
public import Bridge.ProverAsm.Statement.Keccak.Contracts

/-!
# The transcript's symbols and memory layout in the pinned prover

The pinned prover (`formal/Bridge/rustc_prover`, tier `x86v3clmul`) compiles the crate
`fiat_shamir_prover`, which `formal/Bridge/ProverAsm/Statement/Transcript/` does not: that directory
states the four entry points of the older crate `rustc/transcript.rs`. This module names the
out-of-line functions of the pinned crate whose contracts `Contracts.lean` states, and the layouts
their arguments have in memory.

- `FiatShamirState` (240 bytes) has the layout of `Transcript/Layout.lean` (`StateBytes`): the ground
  challenge, the next permutation's input, the number of waiting scalars. `FsAt d a sponge` says
  that the 240 bytes at `a` are a state of `sponge`.
- `Vec<T>` is three words: capacity, pointer, length (`VecHdrAt`). Its block is the
  `size · capacity` bytes at the pointer, none for capacity `0` (`VecHdr.block`). A block is live
  (`BlocksLive`): handed out by the allocator and not taken back (`RtState.live`).
- `ProverState` (`psSize`, 288 bytes): the Fiat-Shamir state, the proof's bytes (a `Vec<u8>` at
  `proofOff`) and the openings (a `Vec<Vec<u8>>` at `openingsOff`). `ProverStateAt` says that the
  288 bytes at `a` hold a state of `sponge`, the bytes `proof` and the openings `openings`, in the
  blocks that `PsHeap` names. Its blocks and the structure are apart.

| bytes | field |
| --- | --- |
| `0..240` | `fs`, a `FiatShamirState` |
| `240..264` | `proof`: capacity, pointer, length |
| `264..288` | `openings`: capacity, pointer, length; each opening 24 bytes, a `Vec<u8>` |

The order of the fields is the pinned assembly's (`ProverState::add_scalar` and `into_proof` read
them there), not the source's.
-/

@[expose] public section

namespace ProverAsm.Statement.TranscriptTier

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

/-! ## Symbols -/

/-- `FiatShamirState::duplex`. -/
def duplexSym : Label :=
  "_RNvMs_CsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmulNtB4_15FiatShamirState6duplex"

/-- `FiatShamirState::observe`. -/
def observeSym : Label :=
  "_RNvMs_CsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmulNtB4_15FiatShamirState7observe"

/-- `ProverState::add_scalar`. -/
def addScalarSym : Label :=
  "_RNvMNtCsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul10transcriptNtB2_11ProverState10add_scalar"

/-- `ProverState::add_root`. -/
def addRootSym : Label :=
  "_RNvMNtCsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul10transcriptNtB2_11ProverState8add_root"

/-- `ProverState::grind`, with `FiatShamirState::grind` inlined. -/
def grindSym : Label :=
  "_RNvMNtCsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul10transcriptNtB2_11ProverState5grind"

/-- `ProverState::into_proof`. -/
def intoProofSym : Label :=
  "_RNvMNtCsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul10transcriptNtB2_11ProverState10into_proof"

/-- The closure that `FiatShamirState::grind` hands to `parallel::find_first`, as its
`Fn::call`: the `call` slot of its vtable (`grindVtableLabel`), so the pool's trampoline. -/
def grindClaimSym : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel10find_firstNCNCNvMs_CsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmulNtBM_15FiatShamirState5grinds_00E0BM_"

/-- The vtable of the grind's closure: no drop, size `16`, alignment `8`, then `call_once`,
`call_mut` and `call`. -/
def grindVtableLabel : Label := ".Lanon.0e00032d7fdf1d0fe2533a7209ff0aa2.2"

/-- `RawVecInner::reserve::do_reserve_and_handle::<Global>`, the instance in `fiat_shamir_prover`:
the growth of a `Vec<u8>`. -/
def reserveSym : Label :=
  "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul"

/-- `std::panicking::panic_count::GLOBAL_PANIC_COUNT`. -/
def panicCountLabel : Label :=
  "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT"

/-- `GLOBAL_PANIC_COUNT`'s address. -/
abbrev panicCountAddr [Kraken.Labels] : BitVec 64 := (Kraken.label! panicCountLabel).toBitVec

/-- No thread has panicked: `GLOBAL_PANIC_COUNT`'s count (its low 63 bits) is zero. -/
def NoPanics [Kraken.Labels] (d : DataMem) : Prop :=
  ∃ v, ProverAsm.Runtime.WordAt d panicCountAddr 8 v ∧ v % 2 ^ 63 = 0

/-- Byte length of the Keccak-f[1600] round constants (`Keccak.rcBytes`). -/
abbrev rcSize : Nat := 192

/-- The round constants' address. -/
abbrev rcAddr [Kraken.Labels] : BitVec 64 := (Kraken.label! Keccak.rcLabel).toBitVec

/-- The round constants that `duplex` (`keccak_f` inlined) reads are at their label. -/
def RcAt [Kraken.Labels] (d : DataMem) : Prop := BytesAt d rcAddr Keccak.rcBytes

/-! ## Regions -/

/-- A region: an address and a byte count. -/
abbrev Region := BitVec 64 × Nat

/-- `p` is a byte of one of the regions. -/
def InRegions (rs : List Region) (p : BitVec 64) : Prop := ∃ r ∈ rs, InRange r.1 r.2 p

/-- The regions do not wrap around and are pairwise apart. -/
def Disjoint (rs : List Region) : Prop :=
  (∀ r ∈ rs, NoWrap r.1 r.2) ∧ rs.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2

/-- The `n` bytes below RSP and the return address: a call's stack. -/
def stackRegion (m : MachineData) (n : Nat) : Region := (rspOf m - BitVec.ofNat 64 n, n + 8)

/-- No byte of the regions is the runtime's. -/
def NotOwned (σ : RtState) (rs : List Region) : Prop := ∀ p, InRegions rs p → ¬ σ.own p

/-! ## `FiatShamirState` -/

/-- The 240 bytes at `a` are a state of `sponge` (`Transcript/Layout.lean`). -/
def FsAt (d : DataMem) (a : BitVec 64) (sponge : Sponge) : Prop :=
  ∃ bytes, StateBytes bytes sponge ∧ BytesAt d a bytes

/-! ## `Vec` -/

/-- A `Vec`'s capacity and pointer. -/
structure VecHdr where
  cap : BitVec 64
  ptr : BitVec 64

/-- The block a `Vec` of elements of `size` bytes owns: none for capacity `0`. -/
def VecHdr.block (h : VecHdr) (size : Nat) : List Region :=
  if h.cap = 0 then [] else [(h.ptr, size * h.cap.toNat)]

/-- The 24 bytes at `a` are a `Vec` with capacity and pointer `h` and `len ≤` capacity elements. -/
def VecHdrAt (d : DataMem) (a : BitVec 64) (h : VecHdr) (len : Nat) : Prop :=
  WordAt d a 8 h.cap.toNat ∧ WordAt d (a + 8#64) 8 h.ptr.toNat ∧ WordAt d (a + 16#64) 8 len ∧
    len ≤ h.cap.toNat

/-- The blocks are live, data memory, and do not wrap around. -/
def BlocksLive (σ : RtState) (d : DataMem) (bs : List Region) : Prop :=
  ∀ b ∈ bs, b ∈ σ.live ∧ Mapped d b.1 b.2 ∧ NoWrap b.1 b.2

/-- The `Vec<u8>` at `a`, with capacity and pointer `h`, holds `bytes` in its live block. -/
def BytesVecAt (σ : RtState) (d : DataMem) (a : BitVec 64) (h : VecHdr) (bytes : List UInt8) :
    Prop :=
  VecHdrAt d a h bytes.length ∧ BlocksLive σ d (h.block 1) ∧ BytesAt d h.ptr bytes

/-! ## `ProverState` -/

/-- Byte length of a `ProverState`. -/
abbrev psSize : Nat := 288

/-- Byte offset of `proof`. -/
abbrev proofOff : Nat := 240

/-- Byte offset of `openings`. -/
abbrev openingsOff : Nat := 264

/-- Byte length of a `Vec`. -/
abbrev vecSize : Nat := 24

/-- The heap of a `ProverState`: the proof's `Vec`, the openings' `Vec` and each opening's. -/
structure PsHeap where
  proof : VecHdr
  openings : VecHdr
  slots : List VecHdr

/-- The blocks a `ProverState` owns. -/
def PsHeap.blocks (h : PsHeap) : List Region :=
  h.proof.block 1 ++ h.openings.block vecSize ++ h.slots.flatMap (·.block 1)

/-- **The `ProverState` at `a`**: its Fiat-Shamir state a state of `sponge`, its proof's `Vec`
holding `proof`, and its openings' `Vec` holding one `Vec<u8>` per opening, in the blocks `h`
names; the structure and its blocks are apart. -/
def ProverStateAt (σ : RtState) (d : DataMem) (a : BitVec 64) (sponge : Sponge)
    (proof : List UInt8) (openings : List (List UInt8)) (h : PsHeap) : Prop :=
  FsAt d a sponge ∧ BytesVecAt σ d (a + BitVec.ofNat 64 proofOff) h.proof proof ∧
    VecHdrAt d (a + BitVec.ofNat 64 openingsOff) h.openings openings.length ∧
    BlocksLive σ d (h.openings.block vecSize) ∧ h.slots.length = openings.length ∧
    (∀ i (hi : i < openings.length) (hs : i < h.slots.length),
      BytesVecAt σ d (h.openings.ptr + BitVec.ofNat 64 (vecSize * i)) h.slots[i] openings[i]) ∧
    Disjoint ((a, psSize) :: h.blocks)

/-! ## Blocks across a call -/

/-- The live blocks after a call that took back the blocks `old` and handed out `new`; the other
live blocks stay live. -/
def LiveSwap (σ σ' : RtState) (old new : List Region) : Prop :=
  ∀ b, b ∈ σ'.live ↔ (b ∈ σ.live ∧ b ∉ old) ∨ b ∈ new

/-- The block `new` is `old`, or one that a call from `m` to `m'`, with `S` bytes of scratch stack,
handed out of the runtime's memory, unmapped memory or `old` (`Handed`). -/
def Moved (S : Nat) (σ σ' : RtState) (m m' : MachineData) (old new : List Region) : Prop :=
  new = old ∨ ∀ b ∈ new, Handed S σ σ' (InRegions old) m m' b.1 b.2

/-- `Moved` across code that dispatches: the block `new` is `old`, or one that a call from `m` to `m'`, with `S`
bytes of scratch stack and the `T` workers' scratches holding `lines` at the start, handed out of `old` or of the
memory the runtime could change at the start (`RtMem`: its memory, unmapped memory or a scratch line, which a
dispatch may give back to the runtime, so a grown `Vec`'s new block may be made of a freed line). -/
def MovedD (S : Nat) (σ σ' : RtState) (T : Nat) (lines : Nat → BitVec 64 × Nat) (m m' : MachineData)
    (old new : List Region) : Prop :=
  new = old ∨ ∀ b ∈ new, Handed S σ σ' (fun p ↦ InRegions old p ∨ RtMem σ T lines m.dmem p) m m' b.1 b.2

end ProverAsm.Statement.TranscriptTier

end
