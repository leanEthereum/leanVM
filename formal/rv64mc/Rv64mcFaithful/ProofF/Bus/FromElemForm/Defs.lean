/-
  Rv64mcFaithful.ProofF.Bus.FromElemForm.Defs

  **The contract of `<Form as SpecFromElem>::from_elem`** (wave B2), `vec![Form::default(); 3]` in
  `verify_bus_balance` (`N_TREES` is constant-folded): the Model's `List.replicate 3 {}`. Its arguments: the result's
  `Vec<Form>` header (`a0`, 24 bytes) and the element (`a1`, a `Form`, moved into the last copy). It allocates the
  buffer of three `Form`s (72 bytes) first, then reads the element's length; for an element with no term each clone is
  `Vec::new()` (capacity `0`, no allocation), and the element itself is moved into the third slot, keeping its
  buffer (none for `Form::default()`). It halts only where the allocation fails, so only without `Room`.

  **`Pre`.** Nothing owned. The header's slot and the element 8-aligned on the caller's stack, apart: the element is
  read after the allocation, the header written last (`verify_bus_balance` passes `sp + 0x508` and `sp + 0x520`). The
  element a `Form` with no term owning `be`, in use (`FormAtH`, L's; a clone of a term would allocate, which the
  caller never asks: it passes `Form::default()`).

  **`Post`.** The `Vec<Form>` of three empty forms at `a0`, owning its new buffer `b` (`b ∉ live`) then the element's
  blocks; the live set `b :: live`.

  ## Main definitions

  * `fromElemFormP`, `FromElemFormPre`, `FromElemFormPost`, `FromElemFormOut`, `FromElemFormC`
-/

import Rv64mcFaithful.ProofF.Bus.Pending

namespace Rv64mc.ProofF.Bus.FromElemForm

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Bus.Pending
open LeanVM.Protocol.Verifier

/-- **The peak and drift**: the buffer of three `Form`s. -/
def fromElemFormP (_regs : Reg → Word) (_m : MachineState) : Nat := alignSize (3 * GenF.Layouts.Form.byteSize)

/-- **The precondition**: nothing owned; the header's slot and the element 8-aligned on the caller's stack, apart;
the element a `Form` with no term (`FormAtH`) owning `be`, in use. -/
def FromElemFormPre (be : List Hole) (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  own = [] ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0xc0000000 ∧
    (regs .x10).toNat % 8 = 0 ∧ (regs .x2).toNat ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 24 ≤ 0xc0000000 ∧
    (regs .x11).toNat % 8 = 0 ∧
    ((regs .x10).toNat + 24 ≤ (regs .x11).toNat ∨ (regs .x11).toNat + 24 ≤ (regs .x10).toNat) ∧
    FormAtH m (regs .x11) {} be ∧ ∀ b ∈ be, b ∈ live

/-- **The postcondition**: the `Vec<Form>` of `List.replicate 3 {}` at `a0`, owning its new buffer `b` then `be`;
the live set `b :: live`. -/
def FromElemFormPost (be : List Hole) (live _own : List Hole) (_τ : Nat) (regs : Reg → Word) (m : MachineState)
    (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  ∃ b : Hole, live' = b :: live ∧ b ∉ live ∧ FormsAtH m' (regs .x10) (List.replicate 3 {}) (b :: be) ∧
    m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 3 ∧
    -- each form's terms: none in the two clones, the element's own in the last
    ∀ i < 3, m'.getMem (m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) +
        BitVec.ofNat 64 (GenF.Layouts.Form.byteSize * i) +
        BitVec.ofNat 64 (GenF.Layouts.Form.terms + GenF.Layouts.Vec.cap)) =
      if i = 2 then m.getMem (regs .x11 + BitVec.ofNat 64 (GenF.Layouts.Form.terms + GenF.Layouts.Vec.cap)) else 0

/-- **What it writes besides its stack and the heap's free bytes**: the header. -/
def FromElemFormOut (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24

/-- **The total contract of `from_elem::<Form>`** (owner B2). -/
def FromElemFormC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ be, ContractTH env p i need (FromElemFormPre be) (FromElemFormPost be) FromElemFormOut fromElemFormP
    fromElemFormP

end Rv64mc.ProofF.Bus.FromElemForm
