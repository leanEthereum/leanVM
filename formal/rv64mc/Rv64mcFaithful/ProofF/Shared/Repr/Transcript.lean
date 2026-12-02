/-
  Rv64mcFaithful.ProofF.Shared.Repr.Transcript

  **`Transcript` and the `Proof` it reads, in the faithful image's memory, with the heap blocks the proof owns**
  (`waves.md` section 2.2, owned by track T). The sponge is the legacy `Spec/Transcript/Repr.lean`'s `SpongeAt`
  (Env-free, the faithful layout of `Sponge` equal to the legacy one), reused as is.

  * `PathAtH M a o bs`: the `MerklePath` at `a` is `MerklePathRust.ofOpening o`: its leaf a `Vec<K>`, its siblings a
    `Vec<Digest>` (32 bytes each), its position; it owns `bs`, the leaf's buffer then the siblings'.
  * `ProofAtH M q pf bs`: the `Proof` at `q` is `pf`: its stream a `Vec<E>` of `pf.stream`'s limbs and its openings a
    `Vec<Vec<MerklePath>>`, owning `bs` (every buffer, in order), each block inside the heap, 8-aligned.
  * `TranscriptAtH env M a t bs`: the transcript at `a` is `t` (`GenF.Layouts.Transcript`): its sponge, its proof
    (through the reference at `proof`, owning `bs`), the two offsets within the proof, and the `checked` byte. The
    `Transcript` and its `Proof` themselves may lie in the heap or on a caller's stack; a contract says where.

  ## Main definitions

  * `DigestAtH`, `PathAtH`, `PhaseAtH`, `ProofAtH`, `TranscriptAtH`, `proofAddr`, `InHeapB`
-/

import Rv64mcFaithful.ProofF.Shared.Repr.Vec
import Rv64mc.Spec.Transcript.Repr

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Rv64mc.Heap.Llff LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.Spec.Transcript (SpongeAt boolByte)

/-- **A block inside the heap, 8-aligned** (as every block the allocator hands out is): the code reads a buffer's
words with aligned doubleword loads. -/
def InHeapB (env : EnvH) (b : Hole) : Prop :=
  env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0

/-- **A `Digest` at `a`**: its 32 bytes. -/
def DigestAtH (M : MachineState) (a : Word) (d : List (BitVec 8)) : Prop := DigestAt M a d

/-- **The `MerklePath` at `a` is the opening `o`'s**, owning `bs`: the leaf's buffer, then the siblings'. -/
def PathAtH (M : MachineState) (a : Word) (o : Opening) (bs : List Hole) : Prop :=
  ∃ bl bsib, KVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.MerklePath.leaf) (Model.MerklePathRust.ofOpening o).leaf bl ∧
    PVecAtH GenF.Layouts.Digest.byteSize DigestAtH M (a + BitVec.ofNat 64 GenF.Layouts.MerklePath.siblings)
      (Model.MerklePathRust.ofOpening o).siblings bsib ∧
    M.getMem (a + BitVec.ofNat 64 GenF.Layouts.MerklePath.leaf_index) =
      (Model.MerklePathRust.ofOpening o).leafIndex ∧
    bs = bl ++ bsib

/-- **A phase of openings at `a`**: a `Vec<MerklePath>`, owning its buffer and its paths' blocks. -/
def PhaseAtH (M : MachineState) (a : Word) (phase : List Opening) (bs : List Hole) : Prop :=
  VecAtH GenF.Layouts.MerklePath.byteSize PathAtH M a phase bs

/-- **The `Proof` at `q` is `pf`**, owning `bs` (the stream's buffer, then the openings'), each block in the heap. -/
structure ProofAtH (env : EnvH) (M : MachineState) (q : Word) (pf : Proof) (bs : List Hole) : Prop where
  nowrap : q.toNat + GenF.Layouts.Proof.byteSize < 2 ^ 64
  aligned : q.toNat % 8 = 0
  parts : ∃ bst bop, EVecAtH M (q + BitVec.ofNat 64 GenF.Layouts.Proof.stream) (pf.stream.map Model.limbs) bst ∧
    VecAtH GenF.Layouts.Vec.byteSize PhaseAtH M (q + BitVec.ofNat 64 GenF.Layouts.Proof.merkle_openings)
      pf.openings bop ∧ bs = bst ++ bop
  heap : ∀ b ∈ bs, InHeapB env b
  nodup : bs.Nodup

/-- The address of the `Proof` the transcript at `a` reads. -/
def proofAddr (M : MachineState) (a : Word) : Word := M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Transcript.proof)

/-- **The transcript at `a` is `t`**, its proof owning `bs`: the sponge, the proof (through the reference at
`proof`, its 48 bytes apart from the transcript's 360), the stream and opening offsets within the proof, and
`checked`. -/
structure TranscriptAtH (env : EnvH) (M : MachineState) (a : Word) (t : Model.TState) (bs : List Hole) :
    Prop where
  aligned : a.toNat % 8 = 0
  nowrap : a.toNat + GenF.Layouts.Transcript.byteSize < 2 ^ 64
  stream_le : t.streamOffset ≤ t.proof.stream.length
  opening_le : t.openingOffset ≤ t.proof.openings.length
  sponge : SpongeAt M (a + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge) t.sponge
  proof : ProofAtH env M (proofAddr M a) t.proof bs
  proof_apart : (proofAddr M a).toNat + GenF.Layouts.Proof.byteSize ≤ a.toNat ∨
    a.toNat + GenF.Layouts.Transcript.byteSize ≤ (proofAddr M a).toNat
  streamOffset : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Transcript.stream_offset) =
    BitVec.ofNat 64 t.streamOffset
  openingOffset : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Transcript.opening_offset) =
    BitVec.ofNat 64 t.openingOffset
  checked : M.getByte (a + BitVec.ofNat 64 GenF.Layouts.Transcript.checked) = boolByte t.checked

end Rv64mc.ProofF.Shared
