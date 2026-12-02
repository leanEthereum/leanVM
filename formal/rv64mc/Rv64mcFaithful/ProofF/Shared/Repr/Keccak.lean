/-
  Rv64mcFaithful.ProofF.Shared.Repr.Keccak

  **Track K's types in the faithful image's memory, with the heap blocks they own** (`waves.md` section 2.2, owned by
  track K), over `Shared/Repr/Vec.lean`.

  * `keccak::Claim` (88 bytes, `GenF.Layouts.KeccakClaim`): `value` an `E`, and three `Vec<E>`s, `mu`, `point`,
    `weights`, against the statement's `KeccakClaim` (the Model's), each element as its limbs (`Model.limbs`). It owns
    its three buffers' blocks, `mu`'s first, then `point`'s, then `weights'`s: the order of their offsets, in which
    `drop<keccak::Claim>` frees them.
  * `Vec<(Vec<E>, Vec<E>)>` (48-byte elements, `GenF.Layouts.VecEVecE`): each pair's two `Vec<E>`s; it owns its
    buffer's block, then each pair's two buffers' blocks (`VecAtH`'s order).
  * A returned `Vec`'s slot (`sret`, 24 bytes) on the caller's stack, 8-aligned (`VecSlotOk`), as `from_iter` and
    `linear_transpose` ask it.

  ## Main definitions

  * `KeccakClaimAtH`, `EPairAtH`, `EVecPairsAtH`, `VecSlotOk`

  ## Main results

  * `PVecAtH.hdr_blocks`: a `Vec` of plain elements owns exactly its buffer's block
-/

import Rv64mcFaithful.ProofF.Shared.Repr.Vec
import Rv64mc.Model.KeccakGkr

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Rv64mc.Heap.Llff LeanVM.Parameters LeanVM.Protocol.Verifier

/-- **A `keccak::Claim` at `a` holding `c`, owning exactly `bs`**: its value's limbs, and the three `Vec<E>`s of its
`mu`, `point` and `weights`, owning `bm`, `bp`, `bw`, with `bs = bm ++ bp ++ bw`. -/
def KeccakClaimAtH (M : MachineState) (a : Word) (c : KeccakClaim) (bs : List Hole) : Prop :=
  ∃ bm bp bw : List Hole,
    EAtH M (a + BitVec.ofNat 64 GenF.Layouts.KeccakClaim.value) (Model.limbs c.value) ∧
    EVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.KeccakClaim.mu) (c.mu.map Model.limbs) bm ∧
    EVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.KeccakClaim.point) (c.point.map Model.limbs) bp ∧
    EVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.KeccakClaim.weights) (c.weights.map Model.limbs) bw ∧
    bs = bm ++ bp ++ bw

/-- **A pair `(Vec<E>, Vec<E>)` at `a`**, its two vectors owning `b0` and `b1`, `eb = b0 ++ b1`. -/
def EPairAtH (M : MachineState) (a : Word) (x : List E × List E) (eb : List Hole) : Prop :=
  ∃ b0 b1 : List Hole, EVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.VecEVecE.f0) (x.1.map Model.limbs) b0 ∧
    EVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.VecEVecE.f1) (x.2.map Model.limbs) b1 ∧ eb = b0 ++ b1

/-- **A `Vec<(Vec<E>, Vec<E>)>` at `a` holding `ps`, owning exactly `bs`**: its buffer's block, then each pair's
two buffers' blocks. -/
def EVecPairsAtH (M : MachineState) (a : Word) (ps : List (List E × List E)) (bs : List Hole) : Prop :=
  VecAtH GenF.Layouts.VecEVecE.byteSize EPairAtH M a ps bs

/-- **A `Vec` of plain elements owns exactly its buffer's block**: the header's words, `len ≤ cap`, the buffer
within the address space, and `BufH`. -/
theorem PVecAtH.hdr_blocks {α : Type} {sz : Nat} {ElemAt : MachineState → Word → α → Prop} {M : MachineState}
    {a : Word} {xs : List α} {bs : List Hole} (h : PVecAtH sz ElemAt M a xs bs) :
    ∃ (cap : Nat) (ptr : Word),
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 cap ∧
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = ptr ∧
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = BitVec.ofNat 64 xs.length ∧
      xs.length ≤ cap ∧ cap < 2 ^ 64 ∧ ptr.toNat + sz * cap < 2 ^ 64 ∧ BufH ptr (sz * cap) bs := by
  obtain ⟨cap, ptr, buf, ebs, h1, h2, h3, h4, h5, h6, h7, h8, h9, rfl⟩ := h
  have he : ebs.flatten = [] := by
    refine List.flatten_eq_nil_iff.2 fun l hl => ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
    exact (h9 k (by omega) hk).2
  rw [he, List.append_nil]
  exact ⟨cap, ptr, h1, h2, h3, h4, h5, h6, h7⟩

/-- **A returned `Vec`'s slot** at `a0`: its 24 bytes on the caller's stack (at or above `sp`, below the stack's
top), 8-aligned. -/
def VecSlotOk (regs : Reg → Word) : Prop :=
  (regs .x2).toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + GenF.Layouts.Vec.byteSize ≤ 0xc0000000 ∧
    (regs .x10).toNat % 8 = 0

end Rv64mc.ProofF.Shared
