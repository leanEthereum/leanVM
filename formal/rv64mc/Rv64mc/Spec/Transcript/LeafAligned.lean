/-
  Rv64mc.Spec.Transcript.LeafAligned

  Where the alignment of the Merkle paths' leaves lives: once, as a fact of the decoded `Proof` (`ProofAl`), carried
  beside `ProofAt` and `TranscriptAt` rather than restated in each contract that passes a path down. `PathAt` reads a
  leaf's words by `WordsAt`, which asks no alignment, while the machine reads a byte from its aligned doubleword, so
  a contract that hashes a leaf (`hash_leaf`, `MerklePath::root`, `Transcript::merkle` and those above it) needs the
  leaf's buffer at a multiple of 8 (`Spec.Merkle.HashLeaf.PreAl`, `Root.PreAl`). The decoder in `main` gives it: each
  leaf's buffer is the result of `try_allocate_in` (template step 182, alignment `8`), a fresh block at a multiple of
  8, or for no words the dangling pointer `8` (`Spec.Runtime.TryAllocRv64Post`).

  * `LeafAl m a o`: the leaf of the `MerklePath` at `a`, the opening `o`'s, is empty or at a multiple of 8, as
    `Root.PreAl` states it.
  * `PhaseAl`, `ProofAl`: every path of a phase, of every phase of the proof at `q`.
  * `TranscriptAl m a t`: the proof the transcript at `a` reads.

  ## Main definitions

  * `LeafAl`, `PhaseAl`, `ProofAl`, `TranscriptAl`

  ## Main results

  * `ProofAl.leaf`, `ProofAl.keep`, `TranscriptAl.keep`
-/

import Rv64mc.Spec.Transcript.Repr

namespace Rv64mc.Spec.Transcript

open RiscvZkvm.Rv64 LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

/-- **The leaf of the `MerklePath` at `a` is empty or at a multiple of 8.** -/
def LeafAl (m : MachineState) (a : Word) (o : Opening) : Prop :=
  (Model.MerklePathRust.ofOpening o).leaf = [] ∨
    (vecPtr m (a + BitVec.ofNat 64 Layouts.MerklePath.leaf)).toNat % 8 = 0

/-- Every path of the `Vec<MerklePath>` at `a` has its leaf aligned. -/
def PhaseAl (m : MachineState) (a : Word) (phase : List Opening) : Prop :=
  ArrayAt Layouts.MerklePath.byteSize LeafAl m (vecPtr m a) phase

/-- **Every path of every phase of the `Proof` at `q` has its leaf aligned.** -/
def ProofAl (m : MachineState) (q : Word) (pf : Proof) : Prop :=
  ArrayAt Layouts.Vec.byteSize PhaseAl m (vecPtr m (q + BitVec.ofNat 64 Layouts.Proof.merkle_openings)) pf.openings

/-- The proof the transcript at `a` reads has its leaves aligned. -/
def TranscriptAl (m : MachineState) (a : Word) (t : Model.TState) : Prop :=
  ProofAl m (proofAddr m a) t.proof

section

variable {env : Env} {m m' : MachineState}

/-- Path `k` of phase `j`, at the addresses `ProofAt` names, has its leaf aligned. -/
theorem ProofAl.leaf {q : Word} {pf : Proof} (h : ProofAl m q pf) {j k : Nat} (hj : j < pf.openings.length)
    (hk : k < pf.openings[j].length) :
    LeafAl m (vecPtr m (vecPtr m (q + BitVec.ofNat 64 Layouts.Proof.merkle_openings) +
      BitVec.ofNat 64 (Layouts.Vec.byteSize * j)) + BitVec.ofNat 64 (Layouts.MerklePath.byteSize * k))
      pf.openings[j][k] :=
  h j hj k hk

/-- A word of a live object, `k` bytes in, is kept by a call that keeps the heap. -/
theorem getMem_live (h : HeapKept env m m') {a : Word} {n : Nat} (hl : env.Live m a n) {k : Nat}
    (hk : k + 8 ≤ n) : m'.getMem (a + BitVec.ofNat 64 k) = m.getMem (a + BitVec.ofNat 64 k) :=
  h.2 _ (by have := live_sub (k := k) (j := 8) hl hk; unfold Env.Live at this; omega)

/-- **A call keeps the leaves' alignment** of a proof whose `48` bytes it keeps: every header it reads lies below
    `NEXT` (`ProofAt`). -/
theorem ProofAl.keep {q : Word} {pf : Proof} (hp : ProofAt env m q pf) (ha : ProofAl m q pf)
    (h : HeapKept env m m') (hq : Keeps m m' q Layouts.Proof.byteSize) : ProofAl m' q pf := by
  obtain ⟨hn, -, ptr, cap, hv, hl⟩ := hp
  have e0 : vecPtr m' (q + BitVec.ofNat 64 Layouts.Proof.merkle_openings) =
      vecPtr m (q + BitVec.ofNat 64 Layouts.Proof.merkle_openings) := by
    unfold vecPtr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact keeps_get hq hn (by decide)
  intro j hj
  have hlj := ArrayAt.live_elem hl hj
  obtain ⟨ptr2, cap2, hv2, hl2⟩ := hv.elems j hj
  rw [hv.ptr_eq] at e0
  unfold PhaseAl
  rw [e0]
  have e1 : vecPtr m' (ptr + BitVec.ofNat 64 (Layouts.Vec.byteSize * j)) =
      vecPtr m (ptr + BitVec.ofNat 64 (Layouts.Vec.byteSize * j)) := by
    unfold vecPtr
    exact getMem_live h hlj (by decide)
  intro k hk
  have := ha j hj k hk
  rw [e1, hv2.ptr_eq]
  rw [hv.ptr_eq, hv2.ptr_eq] at this
  rcases this with h0 | h1
  · exact Or.inl h0
  · refine Or.inr ?_
    have hlk := ArrayAt.live_elem hl2 hk
    unfold vecPtr at h1 ⊢
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1 ⊢
    rw [getMem_live h hlk (k := Layouts.MerklePath.leaf + Layouts.Vec.ptr) (by decide)]
    exact h1

/-- **A call keeps the alignment of a transcript's leaves** when it keeps the transcript's proof reference, the
    proof's `48` bytes and the heap below `NEXT`. -/
theorem TranscriptAl.keep {a : Word} {t : Model.TState} (ht : TranscriptAt env m a t) (ha : TranscriptAl m a t)
    (hp : proofAddr m' a = proofAddr m a)
    (hq : Keeps m m' (proofAddr m a) Layouts.Proof.byteSize) (h : HeapKept env m m') : TranscriptAl m' a t := by
  unfold TranscriptAl at *
  rw [hp]
  exact ha.keep ht.proof h hq

end

end Rv64mc.Spec.Transcript
