/-
  Rv64mcFaithful.ProofF.Layout.Defs

  **Wave L1's track-internal contracts** (`waves.md` 3.6), over `Shared/Repr/Layout.lean`, each a total
  `ContractTH` whose value is the Model's (`Rv64mc.Model.Layout`) and whose only stop is the allocator's
  (`HeapStop`): none of the four Model functions fails, and the Rust panics only on an allocation failing.

  * `ColC`: `col(index, exponent) -> Form` (`a0` the result's slot, `a1`, `a2`), `colRust`; it allocates the
    monomial `[index]` (8 bytes) and the one-term buffer (40 bytes).
  * `ProdC`: `prod(a, b, exponent) -> Form` (`a0` the slot, `a1`, `a2`, `a3`), `prodRust`; monomial 16 bytes.
  * `SpecExtendFormC`: `Vec<Form>::spec_extend(&mut self, slice::Iter<Form>)` (`a0` the vector, `a1`, `a2` the
    slice's begin and end), `extend_from_slice`: the vector becomes `fs ++ src`, every source `Form` cloned (a
    clone has capacity its length); `do_reserve_and_handle` regrows the buffer, which is the only block owned.
  * `ConcatFormC`: `[&[Form]]::concat` on three slices (`a0` the slot, `a1` the array of three `(ptr, len)`), the
    one shape the image has: `Vec::with_capacity` of the total, then three `spec_extend`s.

  Peaks and drifts are what the call allocates (`alignSize`-charged): the frees inside it are not credited.

  ## Main definitions

  * `cloneCost`, `reserveP`, `specExtendP`, `concatP`, `colP`, `prodP`
  * `FormOut`, `FreshForm`, `ColC`, `ProdC`, `SpecExtendPre`, `SpecExtendPost`, `SpecExtendFormC`, `ConcatPre`,
    `ConcatPost`, `ConcatFormC`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Layout
import Rv64mcFaithful.ProofF.Alloc.Hyps

namespace Rv64mc.ProofF.Layout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.ProofF.Alloc.Hyps (oldBlocks)

/-- The `Form` (or `Vec`) header written at `a0`: its 24 bytes. -/
def FormOut (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.Form.byteSize

/-- **A fresh `Form` returned at `a0`**: `f` there, owning `bufs`, none in use at entry, the live set `bufs` and the
entry's up to order. -/
def FreshForm (f : Form) (live : List Hole) (regs : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  ∃ bufs, FormAtH m' (regs .x10) f bufs ∧ live'.Perm (bufs ++ live) ∧ ∀ b ∈ bufs, b ∉ live

/-- `col`'s and `prod`'s allocations: the monomial, then the one-term buffer. -/
def colP : Nat := alignSize 8 + alignSize GenF.Layouts.VecUsizeE.byteSize

def prodP : Nat := alignSize 16 + alignSize GenF.Layouts.VecUsizeE.byteSize

/-- **`col(index, exponent)`**: `colRust index exponent` at the slot `a0` (where `HdrH` says), fresh; owns nothing
at entry. -/
def ColC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ContractTH env p i need
    (fun live own _ regs _ => own = [] ∧ HdrH live own (regs .x2) (regs .x10).toNat GenF.Layouts.Form.byteSize)
    (fun live _ _ regs _ _ m' live' => FreshForm (Model.colRust (regs .x11).toNat (regs .x12).toNat) live regs m' live')
    FormOut (fun _ _ => colP) (fun _ _ => colP)

/-- **`prod(a, b, exponent)`**: `prodRust a b exponent` at the slot `a0`, fresh; owns nothing at entry. -/
def ProdC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ContractTH env p i need
    (fun live own _ regs _ => own = [] ∧ HdrH live own (regs .x2) (regs .x10).toNat GenF.Layouts.Form.byteSize)
    (fun live _ _ regs _ _ m' live' =>
      FreshForm (Model.prodRust (regs .x11).toNat (regs .x12).toNat (regs .x13).toNat) live regs m' live')
    FormOut (fun _ _ => prodP) (fun _ _ => prodP)

/-! ## `spec_extend` and `concat` -/

/-- **A `Form`'s clone**: its terms' buffer (capacity its length) and one buffer per non-empty monomial. -/
def cloneCost (f : Form) : Nat := bufCost GenF.Layouts.VecUsizeE.byteSize f.terms.length + monoCost f

/-- **`reserve(len, k)`'s allocation** on a `Vec<Form>` of capacity `cap`: none if `k` fit, else
`do_reserve_and_handle`'s capacity `max (max (2 cap) (len + k)) 4`. -/
def reserveP (cap len k : Nat) : Nat :=
  if k ≤ cap - len then 0 else alignSize (GenF.Layouts.Form.byteSize * max (max (2 * cap) (len + k)) 4)

/-- **The capacity after `reserve(len, k)`** on a `Vec<Form>` of capacity `cap`: unchanged if `k` fit, else
`do_reserve_and_handle`'s `max (max (2 cap) (len + k)) 4`. -/
def specExtendCap (cap len k : Nat) : Nat := if k ≤ cap - len then cap else max (max (2 * cap) (len + k)) 4

/-- `spec_extend`'s peak and drift: the reserve, then a clone of each source `Form`. -/
def specExtendP (fs src : List Form) (cap : Nat) : Nat :=
  reserveP cap fs.length src.length + (src.map cloneCost).sum

/-- **Where a borrowed slice of `n` bytes from `a` may lie**: empty, or 8-aligned on the caller's stack or inside a
block in use that the call does not own. -/
def SrcH (live own : List Hole) (sp : Word) (a n : Nat) : Prop := n = 0 ∨ HdrH live own sp a n

/-- **`spec_extend`'s precondition**: the vector `fs` at `a0` (its header where `HdrH` says), owning its buffer
`own` (`oldBlocks`, the only block the call may free) and its elements' blocks `ebs`, in use, not owned and apart
from the header; the source slice `src` from
`a1` to `a2`, where `SrcH` says, apart from the header where non-empty, its blocks in use and not owned. -/
def SpecExtendPre (fs src : List Form) (ebs : List Hole) (live own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  HdrH live own (regs .x2) (regs .x10).toNat GenF.Layouts.Vec.byteSize ∧
    own = oldBlocks (memNat m (regs .x10).toNat) (memNat m ((regs .x10).toNat + 8)) GenF.Layouts.Form.byteSize ∧
    FormsAtH m (regs .x10) fs (own ++ ebs) ∧
    (∀ b ∈ ebs, b ∈ live ∧ b ∉ own ∧
      ((regs .x10).toNat + GenF.Layouts.Vec.byteSize ≤ b.addr ∨ b.stop ≤ (regs .x10).toNat)) ∧
    (regs .x12).toNat = (regs .x11).toNat + GenF.Layouts.Form.byteSize * src.length ∧
    SrcH live own (regs .x2) (regs .x11).toNat (GenF.Layouts.Form.byteSize * src.length) ∧
    (src = [] ∨ (regs .x10).toNat + GenF.Layouts.Vec.byteSize ≤ (regs .x11).toNat ∨
      (regs .x12).toNat ≤ (regs .x10).toNat) ∧
    ∃ sbs, FormSliceAtH m (regs .x11) src sbs ∧ ∀ b ∈ sbs, b ∈ live ∧ b ∉ own ∧
      ((regs .x10).toNat + GenF.Layouts.Vec.byteSize ≤ b.addr ∨ b.stop ≤ (regs .x10).toNat)

/-- **`spec_extend`'s postcondition, exact**: the vector holds `fs ++ src`, owning the old elements' blocks `ebs` and
`bufs` (its buffer and the clones' blocks), fresh or recycled; the live set is `bufs` and the entry's without `own`,
up to order; the capacity is `specExtendCap`'s. -/
def SpecExtendPost (fs src : List Form) (ebs : List Hole) (live own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  ∃ bufs bs', FormsAtH m' (regs .x10) (fs ++ src) bs' ∧ bs'.Perm (bufs ++ ebs) ∧
    live'.Perm (bufs ++ live.diff own) ∧ (∀ b ∈ bufs, b ∉ live ∨ b ∈ own) ∧
    memNat m' (regs .x10).toNat = specExtendCap (memNat m (regs .x10).toNat) fs.length src.length

/-- **`<Vec<Form> as SpecExtend<&Form, slice::Iter<Form>>>::spec_extend`**: for every `fs`, `src`, `ebs`, the total
contract with `SpecExtendPre`, `SpecExtendPost`, the vector's header as `Out`, peak and drift `specExtendP`. -/
def SpecExtendFormC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (fs src : List Form) (ebs : List Hole), ContractTH env p i need (SpecExtendPre fs src ebs)
    (SpecExtendPost fs src ebs) FormOut
    (fun regs m => specExtendP fs src (memNat m (regs .x10).toNat))
    (fun regs m => specExtendP fs src (memNat m (regs .x10).toNat))

/-- `concat`'s peak and drift: the result's buffer, then a clone of each `Form`. -/
def concatP (ss : List (List Form)) : Nat :=
  bufCost GenF.Layouts.Form.byteSize ss.flatten.length + (ss.flatten.map cloneCost).sum

/-- **`concat`'s precondition**: owning nothing; the result's slot at `a0` where `HdrH` says; at `a1` (where `HdrH`
says) three slices `(ptr, len)` of 16 bytes, slice `k` the `Form`s `ss[k]` where `SrcH` says, their blocks in use. -/
def ConcatPre (ss : List (List Form)) (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  own = [] ∧ ss.length = 3 ∧ HdrH live own (regs .x2) (regs .x10).toNat GenF.Layouts.Vec.byteSize ∧
    HdrH live own (regs .x2) (regs .x11).toNat (3 * GenF.Layouts.SliceE.byteSize) ∧
    ∀ k (h : k < ss.length),
      m.getMem (regs .x11 + BitVec.ofNat 64 (GenF.Layouts.SliceE.byteSize * k + GenF.Layouts.SliceE.len)) =
        BitVec.ofNat 64 ss[k].length ∧
      SrcH live own (regs .x2)
        (m.getMem (regs .x11 + BitVec.ofNat 64 (GenF.Layouts.SliceE.byteSize * k + GenF.Layouts.SliceE.ptr))).toNat
        (GenF.Layouts.Form.byteSize * ss[k].length) ∧
      ∃ sbs, FormSliceAtH m
          (m.getMem (regs .x11 + BitVec.ofNat 64 (GenF.Layouts.SliceE.byteSize * k + GenF.Layouts.SliceE.ptr)))
          ss[k] sbs ∧ ∀ b ∈ sbs, b ∈ live

/-- **`concat`'s postcondition, exact**: the `Vec<Form>` `ss.flatten` at `a0`, fresh. -/
def ConcatPost (ss : List (List Form)) (live _own : List Hole) (_τ : Nat) (regs : Reg → Word) (_m : MachineState)
    (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  ∃ bufs, FormsAtH m' (regs .x10) ss.flatten bufs ∧ live'.Perm (bufs ++ live) ∧ ∀ b ∈ bufs, b ∉ live

/-- **`<[&[Form]] as Concat<Form>>::concat`** on three slices: for every `ss`, the total contract with `ConcatPre`,
`ConcatPost`, the result's header as `Out`, peak and drift `concatP ss`. -/
def ConcatFormC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ss : List (List Form), ContractTH env p i need (ConcatPre ss) (ConcatPost ss) FormOut
    (fun _ _ => concatP ss) (fun _ _ => concatP ss)

end Rv64mc.ProofF.Layout
