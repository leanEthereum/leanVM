/-
  Rv64mc.Spec.Whir.StackedOpeningR

  `verify_whir`'s and `verify_stacked_opening`'s contracts with the root in what they write. At the end of every
  level but the last, `current_root = next_root` compiles to `memcpy(root, sp + 0x1c8, 32)` (`verify_whir`'s
  template steps 608 to 613, the root's address saved at `sp + 0xb8` at step 94), so `verify_whir` writes the 32
  bytes at `a5`, and `verify_stacked_opening`, which passes its `a1` on as that `a5` (its steps 15 and 86), writes
  the 32 bytes at its `a1`. `StackedOpening.Out` (the transcript alone) is false of both. The corrected contracts
  write the transcript and the root (`OutR`, as the total contracts' `Out`), and their preconditions add what keeps
  the root's copy and the reads after it apart: the root apart from the transcript and from its proof, and, for
  `verify_whir`, the closure's captures and the `scales` header apart from both (`VerifyWhirT.PreT`'s `Apart` and
  `CapAway` conjuncts; the claims are in the heap, so apart already).

  ## Main definitions

  * `OutWhirR`, `WhirPreR`, `whirSpecR`, `OutR`, `PreR`, `specR`
-/

import Rv64mc.Spec.Whir.StackedOpening

namespace Rv64mc.Spec.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript

/-- What `verify_whir` writes besides its stack and allocations: the transcript and the root (`a5`). -/
def OutWhirR (regs : Reg → Word) (_m : MachineState) (b : Word) : Prop :=
  InRange (regs .x10) Layouts.Transcript.byteSize b ∨ InRange (regs .x15) Layouts.Digest.byteSize b

/-- The `24` bytes at `e` and at the address stored at `e + 16` apart from `[x, x + k)`. -/
def CapApart (m : MachineState) (e x : Word) (k : Nat) : Prop :=
  Apart e basisBytes x k ∧ Apart (m.getMem (e + BitVec.ofNat 64 basisScales)) Layouts.Vec.byteSize x k

def WhirPreR (env : Env) (t : Model.TState) (target : E) (root : List (BitVec 8))
    (cs : List (Model.StackWeightRust × E)) (scales : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  WhirPre env t target root cs scales regs m ∧
    Apart (regs .x15) Layouts.Digest.byteSize (regs .x10) Layouts.Transcript.byteSize ∧
    Apart (regs .x15) Layouts.Digest.byteSize (proofAddr m (regs .x10)) Layouts.Proof.byteSize ∧
    CapApart m (regs .x16) (regs .x10) Layouts.Transcript.byteSize ∧
    CapApart m (regs .x16) (regs .x15) Layouts.Digest.byteSize

/-- **`verify_whir`'s contract, writing the root.** -/
def whirSpecR (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t target root cs scales,
    Holds env p i need (WhirPreR env t target root cs scales) (WhirPost env t target root cs scales) OutWhirR

/-- What `verify_stacked_opening` writes besides its stack and allocations: the transcript and the root (`a1`). -/
def OutR (regs : Reg → Word) (_m : MachineState) (b : Word) : Prop :=
  InRange (regs .x10) Layouts.Transcript.byteSize b ∨ InRange (regs .x11) Layouts.Digest.byteSize b

def PreR (env : Env) (t : Model.TState) (root : List (BitVec 8)) (cs : List (Model.StackWeightRust × E))
    (regs : Reg → Word) (m : MachineState) : Prop :=
  Pre env t root cs regs m ∧ Apart (regs .x11) Layouts.Digest.byteSize (regs .x10) Layouts.Transcript.byteSize ∧
    Apart (regs .x11) Layouts.Digest.byteSize (proofAddr m (regs .x10)) Layouts.Proof.byteSize

/-- **`verify_stacked_opening`'s contract, writing the root.** -/
def specR (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t root cs, Holds env p i need (PreR env t root cs) (Post env t root cs) OutR

end Rv64mc.Spec.Whir.StackedOpening
