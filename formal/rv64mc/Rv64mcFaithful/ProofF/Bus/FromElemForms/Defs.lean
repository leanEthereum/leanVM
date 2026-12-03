/-
  Rv64mcFaithful.ProofF.Bus.FromElemForms.Defs

  **The contract of `<Vec<Form> as SpecFromElem>::from_elem`** (wave B2), `vec![row; n]` in `verify_bus_balance`
  (`forms = vec![vec![Form::default(); N_TREES]; layout.tables.len()]`): the Model's `List.replicate n fs`. Its
  arguments: the result's `Vec<Vec<Form>>` header (`a0`, 24 bytes), the element (`a1`, a `Vec<Form>`, consumed) and
  `n` (`a2`). For `n = 0` it drops the element (each form's monomials, each form's terms, then its buffer) and writes
  an empty `Vec`; otherwise it allocates the buffer of `n` rows, clones the element into the first `n - 1` (each clone
  a buffer of `|fs|` forms, none when `fs = []`; a form with no term clones to `Vec::new()`, allocating nothing) and
  moves the element into the last. The loops that fill the copies run their body before their exit test only behind a
  nonzero guard. It halts only where an allocation fails, so only without `Room`.

  **`Pre`.** It owns exactly the element's blocks `be`, distinct (they are freed for `n = 0`). The header's slot and
  the element 8-aligned on the caller's stack, apart: the element's header is read after the first allocation, the
  result's written last (`verify_bus_balance` passes `sp + 0x3a8` and `sp + 0x508`). The element a `Vec<Form>` of
  forms with no term (`FormsAtH`, L's), as `from_elem::<Form>` returns it; a form with a term would be cloned term by
  term, which the caller never asks. `24 n` and `24 |fs|` at most `isize::MAX` (the code multiplies without a check).

  **`Post`.** The `Vec<Vec<Form>>` of `List.replicate n fs` at `a0`, owning `bs`: each block new or one of the
  element's (`FreshBufs`, F's), none for `n = 0`, all of the element's otherwise (the element moved into the last
  row); the live set `bs ++ live.diff be`.

  ## Main definitions

  * `fromElemFormsP`, `FromElemFormsPre`, `FromElemFormsPost`, `FromElemFormsOut`, `FromElemFormsC`
-/

import Rv64mcFaithful.ProofF.Bus.Pending

namespace Rv64mc.ProofF.Bus.FromElemForms

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Bus.Pending
open LeanVM.Protocol.Verifier

/-- **The peak and drift** for `n` rows of `k` forms: the rows' buffer and `n - 1` clones' buffers (none for
`k = 0`); nothing for `n = 0`. -/
def fromElemFormsP (n k : Nat) : Nat :=
  if n = 0 then 0
  else alignSize (GenF.Layouts.Vec.byteSize * n) +
    (n - 1) * (if k = 0 then 0 else alignSize (GenF.Layouts.Form.byteSize * k))

/-- **The precondition**: it owns exactly the element's blocks `be`, distinct; the header's slot and the element
8-aligned on the caller's stack, apart; the element a `Vec<Form>` of `fs`, every form with no term; the sizes
below `isize::MAX`. -/
def FromElemFormsPre (fs : List Form) (be : List Hole) (_live own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  own = be ∧ be.Nodup ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0xc0000000 ∧
    (regs .x10).toNat % 8 = 0 ∧ (regs .x2).toNat ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 24 ≤ 0xc0000000 ∧
    (regs .x11).toNat % 8 = 0 ∧
    ((regs .x10).toNat + 24 ≤ (regs .x11).toNat ∨ (regs .x11).toNat + 24 ≤ (regs .x10).toNat) ∧
    FormsAtH m (regs .x11) fs be ∧ (∀ f ∈ fs, f.terms = []) ∧
    GenF.Layouts.Vec.byteSize * (regs .x12).toNat ≤ 2 ^ 63 - 1 ∧ GenF.Layouts.Form.byteSize * fs.length ≤ 2 ^ 63 - 1

/-- **The postcondition**: the `Vec<Vec<Form>>` of `List.replicate n fs` at `a0`, owning `bs`, each new or the
element's (`FreshBufs`); none for `n = 0`, every one of `be` otherwise. -/
def FromElemFormsPost (fs : List Form) (be : List Hole) (live _own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  ∃ bs, FreshBufs live be bs live' ∧ FormVecsAtH m' (regs .x10) (List.replicate (regs .x12).toNat fs) bs ∧
    ((regs .x12).toNat = 0 → bs = []) ∧ ((regs .x12).toNat ≠ 0 → ∀ b ∈ be, b ∈ bs) ∧
    -- the capacities: `n` rows; each clone as wide as `fs`, the last row the element itself
    m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = regs .x12 ∧
    (∀ j < (regs .x12).toNat,
      m'.getMem (m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) +
          BitVec.ofNat 64 (GenF.Layouts.Vec.byteSize * j) + BitVec.ofNat 64 GenF.Layouts.Vec.cap) =
        if j + 1 = (regs .x12).toNat then m.getMem (regs .x11 + BitVec.ofNat 64 GenF.Layouts.Vec.cap)
        else BitVec.ofNat 64 fs.length) ∧
    -- each form's terms: none in a clone (`terms.to_vec()` of no term), the element's own in the last row
    ∀ j < (regs .x12).toNat, ∀ i < fs.length,
      m'.getMem (m'.getMem (m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) +
          BitVec.ofNat 64 (GenF.Layouts.Vec.byteSize * j) + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) +
          BitVec.ofNat 64 (GenF.Layouts.Form.byteSize * i) +
          BitVec.ofNat 64 (GenF.Layouts.Form.terms + GenF.Layouts.Vec.cap)) =
        if j + 1 = (regs .x12).toNat then
          m.getMem (m.getMem (regs .x11 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) +
            BitVec.ofNat 64 (GenF.Layouts.Form.byteSize * i) +
            BitVec.ofNat 64 (GenF.Layouts.Form.terms + GenF.Layouts.Vec.cap))
        else 0

/-- **What it writes besides its stack and the heap's free bytes**: the header. -/
def FromElemFormsOut (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24

/-- **The total contract of `from_elem::<Vec<Form>>`** (owner B2). -/
def FromElemFormsC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fs be, ContractTH env p i need (FromElemFormsPre fs be) (FromElemFormsPost fs be) FromElemFormsOut
    (fun regs _ => fromElemFormsP (regs .x12).toNat fs.length)
    (fun regs _ => fromElemFormsP (regs .x12).toNat fs.length)

end Rv64mc.ProofF.Bus.FromElemForms
