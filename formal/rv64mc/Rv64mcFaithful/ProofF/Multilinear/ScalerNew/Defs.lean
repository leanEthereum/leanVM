/-
  Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Defs

  **The contract of `<verifier::multilinear::Scaler>::new(r, uses)`** (`ScalerNewC`), adapted from the legacy
  `Spec.Multilinear.Scaler.newSpec` (`Scaled::new` is inlined: `Spec.Field.Scaled`'s table). The result's slot is
  `a0` (sret), `r`'s limbs are in `a1`, `a2`, `uses` in `a3`. Below `256` uses it writes `Plain(r)`; from `256` on
  it allocates the `16 * 1408` bytes of `Scaled`'s tables (`allocate_first_fit`, `halt` where it fails), zeroes
  them (`memset`), fills them (`Model.scaledNew`) and writes `Table(Vec { cap: 1408, ptr, len: 1408 })`.

  **Layout** (`GenF.Layouts.Scaler`): niche-encoded, 24 bytes. `Plain(r)` is the tag word `2^64 - 1` at
  `tagOffset` and `r` at `Plain.f0`; `Table(s)` is the `Scaled`'s `Vec<E>` header at `Table.f0` (its capacity,
  below `2^63`, in the tag word).

  **Heap shape `alloc`**: the call owns nothing (`own = []`); it returns the table's block (`bufs`, fresh) in the
  table case and nothing in the plain case; the live set on return is `bufs ++ live`. Peak and drift are
  `alignSize (16 * 1408)` in the table case and `0` otherwise; it stops (`HeapStop`) only without room for its peak.

  ## Main definitions

  * `ScalerAtH`: a `Scaler` in memory, owning `bufs`
  * `ScalerNewPre`, `ScalerNewPost`, `ScalerNewOut`, `scalerP`, `ScalerNewC`
-/

import Rv64mc.CoreH.Contract
import Rv64mc.Model.Multilinear
import Rv64mcFaithful.ProofF.Shared.Repr.Vec

namespace Rv64mc.ProofF.Multilinear.ScalerNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared

/-- **The `Scaler` at `a` is `s`, owning `bs`**: `Plain(r)` owns nothing and is the niche tag then `r`'s limbs;
`Table(tabs)` is the `Scaled`'s `Vec<E>` header holding `tabs` and owning its buffer (`EVecAtH`). -/
def ScalerAtH (M : MachineState) (a : Word) : Model.Scaler → List Hole → Prop
  | .plain r, bs => bs = [] ∧
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Scaler.tagOffset) = BitVec.ofNat 64 GenF.Layouts.Scaler.Plain.tag ∧
      EAtH M (a + BitVec.ofNat 64 GenF.Layouts.Scaler.Plain.f0) (Model.limbs r)
  | .table tabs, bs => EVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.Scaler.Table.f0) tabs bs

/-- **`Scaler::new`'s arguments**: it owns nothing; `r`'s limbs in `a1`, `a2`; the result's 24 bytes at `a0`,
8-aligned, in the caller's stack (`DstOk`'s stack case: at or above `sp`, below the stack window's end). -/
def ScalerNewPre (r : E) (_live own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState) : Prop :=
  own = [] ∧ regs .x11 = (Model.limbs r).1 ∧ regs .x12 = (Model.limbs r).2 ∧ (regs .x10).toNat % 8 = 0 ∧
    (regs .x2).toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + GenF.Layouts.Scaler.byteSize ≤ 0xc0000000

/-- **`Scaler::new`'s result**: `Model.Scaler.new r uses` (`uses = a3`) at `a0`, owning exactly the blocks `bufs` it
adds to the live set, each new at the call (`b ∉ live ∨ b ∈ own`). -/
def ScalerNewPost (r : E) (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState)
    (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  ∃ bufs, live' = bufs ++ live ∧ (∀ b ∈ bufs, b ∉ live ∨ b ∈ own) ∧
    ScalerAtH m' (regs .x10) (Model.Scaler.new r (regs .x13).toNat) bufs

/-- What `Scaler::new` writes besides its stack and the heap: the result's 24 bytes. -/
def ScalerNewOut (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.Scaler.byteSize

/-- **The peak and the drift**: the tables' block, `alignSize`-charged, where `uses` reaches `256`. -/
def scalerP (regs : Reg → Word) (_m : MachineState) : Nat :=
  if 256 ≤ (regs .x13).toNat then alignSize (16 * 1408) else 0

/-- **`Scaler::new(r, uses)`**, total: `ContractTH` in the `alloc` shape, for every `r`; it stops (`a0 = 2`) only
without `Room` for `scalerP`. -/
def ScalerNewC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ r, ContractTH env p i need (ScalerNewPre r) (ScalerNewPost r) ScalerNewOut scalerP scalerP

end Rv64mc.ProofF.Multilinear.ScalerNew
