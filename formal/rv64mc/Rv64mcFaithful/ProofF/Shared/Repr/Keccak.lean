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
  * `keccak::KeccakOpenings` (88 bytes, `GenF.Layouts.KeccakOpenings`), against the Model's `KeccakOpenings`: the
    inputs' point and slices, two `Vec<E>`s at `+ 0` and `+ 24`; the committed outputs at `+ 48`, an
    `Option<(Vec<E>, E)>`: the point's `Vec<E>` and the word at `+ 72`, or `None`, the niche `usize::MAX` in the
    `Vec`'s capacity word. It owns the inputs' point's blocks, then the slices', then the outputs' point's (wave K3).

  ## Main definitions

  * `KeccakClaimAtH`, `EPairAtH`, `EVecPairsAtH`, `VecSlotOk`, `KeccakOpeningsAtH`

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

/-- **`keccak::KeccakOpenings` at `a` holding `o`, owning exactly `bs`**: the inputs' point and slices (`Vec<E>`s
at `+ 0` and `+ 24`, owning `bp` and `bsl`), and the committed outputs at `+ 48`: where `some (pt, w)`, the point's
`Vec<E>` owning `bo` and the word at `+ 72`; where `none`, the niche `usize::MAX` in the capacity word and `bo = []`;
`bs = bp ++ bsl ++ bo`. -/
def KeccakOpeningsAtH (M : MachineState) (a : Word) (o : Model.KeccakOpenings) (bs : List Hole) : Prop :=
  ∃ bp bsl bo : List Hole,
    EVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.KeccakOpenings.inputs) (o.inputs.1.map Model.limbs) bp ∧
    EVecAtH M (a + BitVec.ofNat 64 (GenF.Layouts.KeccakOpenings.inputs + GenF.Layouts.Vec.byteSize))
      (o.inputs.2.map Model.limbs) bsl ∧
    (match o.outputs with
      | some (pt, w) =>
        EVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.KeccakOpenings.outputs) (pt.map Model.limbs) bo ∧
          EAtH M (a + BitVec.ofNat 64 (GenF.Layouts.KeccakOpenings.outputs + GenF.Layouts.Vec.byteSize))
            (Model.limbs w)
      | none => M.getMem (a + BitVec.ofNat 64 GenF.Layouts.KeccakOpenings.outputs) = BitVec.ofNat 64 (2 ^ 64 - 1) ∧
          bo = []) ∧
    bs = bp ++ bsl ++ bo

end Rv64mc.ProofF.Shared
