/-
  Rv64mcFaithful.ProofF.Shared.Contracts.Merkle

  **`Transcript::merkle`'s contract** (`waves.md` 2.3, `MerkleC`, owned by track T, wave T3), and what the heap-using
  transcript contracts (`MerkleC`, `SumcheckC`) ask of their arguments' places.

  `Transcript::merkle(&mut self, root: Digest, block_length: u64, queries: &[u64], leaf_words: usize)
  -> Result<Vec<&'a [K]>, VerifierError>` takes the result's slot (`sret`) in `a0`, the transcript in `a1`, the root
  by reference in `a2`, the block length in `a3`, the queries' pointer and length in `a4`, `a5` and the leaf's words
  in `a6` (the faithful image's code, and legacy `Spec/Transcript/Merkle.lean`'s order). It is `Model.TM.merkle`: the
  next phase of openings, its shape, positions and (checked) roots, then the leaves. It is `alloc` (batch I's census,
  `status.md`): `hash_leaf` allocates and frees one buffer of `8 * leaf_words` bytes per path (only when checked),
  then `collect` allocates the result's buffer of `16` bytes per path (none for no path), which stays live; its
  slices borrow the proof's leaf buffers. No Model failure panics (`log2_strict` returns an `Err`, the shift by the
  level is masked, `__rust_alloc` and the leaf's allocation halt only without room), so `Fail` is `False`.

  **The free heap.** A heap-using callee writes the free heap (its allocations, the allocator's headers), so every
  region it reads after an allocation, or must find intact on return, lies off the free heap (`OffFree`): outside
  the heap, or inside a block in use. `TranscPre` alone (`NextScalarC`'s, a callee that allocates nothing) admits a
  transcript, a `Proof` or an input in a free hole, where `merkle`'s first leaf buffer would overwrite it.

  ## Main definitions

  * `TranscSlotPre`, `InputOk`
  * `KSliceAtH`, `merkleP`, `merkleD`, `MerkleC`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Runtime

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap.Llff

/-- **Where a heap-using transcript method's transcript and result slot lie**, for a callee whose stack pointer is
`sp`: the transcript `t` at `a` owning `bs` (`TranscPre`), the proof's blocks in use, the transcript and its `Proof`
off the free heap; the slot's `n` bytes at `slot` writable, 8-aligned, off the free heap, apart from the transcript,
the `Proof` and the proof's blocks (the result's slices borrow those). -/
def TranscSlotPre (env : EnvH) (live bs : List Hole) (sp a slot : Word) (n : Nat) (t : Model.TState)
    (m : MachineState) : Prop :=
  (∀ b ∈ bs, b ∈ live) ∧ TranscPre env sp a t bs m ∧ OffFree env live a GenF.Layouts.Transcript.byteSize ∧
    OffFree env live (proofAddr m a) GenF.Layouts.Proof.byteSize ∧
    DstOk env sp slot n ∧ slot.toNat % 8 = 0 ∧ OffFree env live slot n ∧
    Apart slot n a GenF.Layouts.Transcript.byteSize ∧ Apart slot n (proofAddr m a) GenF.Layouts.Proof.byteSize ∧
    ∀ b ∈ bs, Apart (BitVec.ofNat 64 b.addr) b.size slot n

/-- **A read-only input of `n` bytes at `x`**: readable, off the free heap, apart from the transcript at `a` (which
the callee writes before it reads the input). -/
def InputOk (env : EnvH) (live : List Hole) (sp a x : Word) (n : Nat) : Prop :=
  ReadOk env sp x n ∧ OffFree env live x n ∧ Apart x n a GenF.Layouts.Transcript.byteSize

/-- **The `&[K]` at `a` is `row`, borrowed from one of `bs`**: its length and pointer (`&[K]` has `&[E]`'s layout,
`GenF.Layouts.SliceE`), the words from the pointer, and (unless empty) the words inside one block of `bs`. -/
def KSliceAtH (bs : List Hole) (M : MachineState) (a : Word) (row : List Word) : Prop :=
  M.getMem (a + BitVec.ofNat 64 GenF.Layouts.SliceE.len) = BitVec.ofNat 64 row.length ∧
    WordsAt M (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.SliceE.ptr)) row ∧
    (row = [] ∨ ∃ b ∈ bs, b.addr ≤ (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.SliceE.ptr)).toNat ∧
      (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.SliceE.ptr)).toNat + GenF.Layouts.K.byteSize * row.length ≤
        b.addr + b.size)

/-- **`merkle`'s peak**: the larger of a leaf's hashing buffer (`leafWords` words, freed before the next) and the
result's buffer (a slice per query). -/
def merkleP (leafWords queries : Nat) : Nat :=
  max (allocP (GenF.Layouts.K.byteSize * leafWords)) (allocP (GenF.Layouts.SliceE.byteSize * queries))

/-- **`merkle`'s drift**: the result's buffer. -/
def merkleD (queries : Nat) : Nat := allocP (GenF.Layouts.SliceE.byteSize * queries)

/-- **`Transcript::merkle`** (`Model.TM.merkle`; legacy `Spec/Transcript/Merkle.lean`, `MerkleR.lean`'s root apart
from the transcript), owning nothing: for every transcript `t` owning `bs`, root `root` and queries `qs`, where
`Model.TM.merkle root block_length qs leaf_words` gives `(rows, t')`, `Ok` with a `Vec<&[K]>` of `rows` whose buffer
(none for no query) is new and in use, each slice inside a proof block, and the transcript `t'`; where it is `none`,
an `Err` and the live set as it was. It stops only without `Room` for `merkleP`; drift `merkleD`. It writes its
stack, the slot, the transcript and the heap outside the blocks in use.

`Pre`, each conjunct's reason (the capture's call sites: `verify_stacked_opening`'s two calls pass the slot, the
transcript and the root on its stack, the queries in a heap block):
* `own = []`: it frees no block it is given.
* `TranscSlotPre`: the transcript read and written (its opening offset) and its proof read, before and after the
  leaf buffers' allocations; the slot written last (24 bytes, `GenF.Layouts.ResultVecE`), apart from what the
  result borrows.
* `DigestAtH`, `InputOk` of the root: its 32 bytes read by `memcmp` after each leaf buffer's allocation, after the
  opening offset's store (legacy `MerkleR.PreR`).
* `a5 = |qs|`, `WordsAt`, `InputOk` of the queries: read after the opening offset's store.
* `a3 ≠ 0`: the code tests only `x & (x - 1) = 0` (`Model.TM.merkle`'s note): at `0` it would go on where the Model
  fails. -/
def MerkleC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole) (root : List (BitVec 8)) (qs : List Word), ContractXTH env p i need
    (fun live own _ regs m => own = [] ∧
      TranscSlotPre env live bs (regs .x2) (regs .x11) (regs .x10) GenF.Layouts.ResultVecE.byteSize t m ∧
      DigestAtH m (regs .x12) root ∧
      InputOk env live (regs .x2) (regs .x11) (regs .x12) GenF.Layouts.Digest.byteSize ∧
      regs .x15 = BitVec.ofNat 64 qs.length ∧ WordsAt m (regs .x14) qs ∧
      InputOk env live (regs .x2) (regs .x11) (regs .x14) (GenF.Layouts.K.byteSize * qs.length) ∧
      regs .x13 ≠ 0#64)
    (fun live _ _ regs _ _ m' live' => match (Model.TM.merkle root (regs .x13) qs (regs .x16).toNat).run t with
      | some (rows, t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
          PVecAtH GenF.Layouts.SliceE.byteSize (KSliceAtH bs) m' (regs .x10) rows bufs ∧
          TranscriptAtH env m' (regs .x11) t' bs
      | none => live'.Perm live ∧ m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.tagOffset) =
          BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.tag)
    (fun regs _ a =>
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
        ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize))
    (fun regs _ => merkleP (regs .x16).toNat (regs .x15).toNat) (fun regs _ => merkleD (regs .x15).toNat)
    (fun _ _ _ _ _ => False)

end Rv64mc.ProofF.Shared
