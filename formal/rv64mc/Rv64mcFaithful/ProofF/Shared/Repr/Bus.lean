/-
  Rv64mcFaithful.ProofF.Shared.Repr.Bus

  **The bus's values in the faithful image's memory** (`waves.md` section 2.2, owned by track B). A `ColumnClaim`
  (`verifier::bus::ColumnClaim`, `GenF.Layouts.ColumnClaim`) is its point's `Vec<E>` (owning its buffer's block, or
  nothing when empty), its column as a `usize`, and its value's two limbs; it is related to the Model's
  `ColumnClaim` (`Statement/LeanVmVerifier.lean`) through `Model.limbs`. A `Vec<ColumnClaim>` owns its buffer's block,
  then each claim's point buffer, in order (`VecAtH`).

  ## Main definitions

  * `ReadAtH`: bytes a callee reads, on its caller's stack or inside a block in use
  * `ColumnClaimAtH`, `ColumnClaimsAtH`
-/

import Rv64mcFaithful.ProofF.Shared.Repr.Vec
import Rv64mc.Model.Field

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Rv64mc.Heap.Llff LeanVM.Parameters LeanVM.Protocol.Verifier

/-- **`n` bytes from `a` readable and kept by an allocation**: 8-aligned, on the caller's stack (at or above `sp`)
or inside a block in use. -/
def ReadAtH (live : List Hole) (sp a : Word) (n : Nat) : Prop :=
  a.toNat % 8 = 0 ∧ ((sp.toNat ≤ a.toNat ∧ a.toNat + n ≤ 0xc0000000) ∨
    ∃ b ∈ live, b.addr ≤ a.toNat ∧ a.toNat + n ≤ b.addr + b.size)

/-- **A `ColumnClaim` at `a` owning `bs`**: the point a `Vec<E>` of its limbs at `GenF.Layouts.ColumnClaim.point`
owning `bs`, the column a `usize` below `2^64`, the value's limbs. -/
def ColumnClaimAtH (M : MachineState) (a : Word) (c : ColumnClaim) (bs : List Hole) : Prop :=
  EVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.ColumnClaim.point) (c.point.map Model.limbs) bs ∧
    c.column < 2 ^ 64 ∧ M.getMem (a + BitVec.ofNat 64 GenF.Layouts.ColumnClaim.column) = BitVec.ofNat 64 c.column ∧
    EAtH M (a + BitVec.ofNat 64 GenF.Layouts.ColumnClaim.value) (Model.limbs c.value)

/-- **A `Vec<ColumnClaim>`**: each claim owning its point's buffer. -/
def ColumnClaimsAtH (M : MachineState) (a : Word) (cs : List ColumnClaim) (bs : List Hole) : Prop :=
  VecAtH GenF.Layouts.ColumnClaim.byteSize ColumnClaimAtH M a cs bs

end Rv64mc.ProofF.Shared
