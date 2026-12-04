/-
  Rv64mcFaithful.ProofF.Shared.Contracts.Whir

  **Track W's contracts that another track consumes** (`waves.md` 3.3, wave W2): `read_ood`, which both `walk`
  (track E) and `verify_stacked_opening` (track W) call.

  * `ReadOodC` (`read_ood(transcript, vars, bits)`, `sret` slot in `a0`, transcript in `a1`, `vars` in `a2`; the
    compiled body fixes `bits = 15`, both call sites' constant): a `ContractXTH` (`alloc`). Where
    `Model.readOodRust vars 15` gives `((z, v), t')`, the `Ok` with a `Vec<E>` of `z` whose buffer (none for
    `vars = 0`) is new and in use, of capacity `vars`, the value `v` at the tuple's second field, and the transcript
    `t'`; where it is `none` without a panic, the `Err` niche in the slot's first word, a variant's discriminant at
    `Err.f0` (`ErrWordOk`) and the live set as at entry
    (the samples' buffer, allocated before `next_scalar`'s `Err`, is freed again). It stops only without `Room` for
    the samples' buffer or at `absorb`'s assertion (`readOodFail`): in `grind_check`, or in `next_scalar` after the
    samples. Peak and drift the samples' buffer.

  `Transcript::samples` and `next_scalar` are inlined into the compiled body; the samples' buffer is allocated after
  the grind, so the grind's `Err` returns with the live set as at entry.

  ## Main definitions

  * `readOodBits`, `readOodFail`, `readOodP`, `ReadOodPost`, `ReadOodC`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Transcript
import Rv64mcFaithful.ProofF.Shared.Contracts.Runtime
import Rv64mcFaithful.ProofF.Shared.Repr.Result
import Rv64mc.Model.Whir

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap.Llff LeanVM.Parameters

/-- The grind bits the compiled `read_ood` fixes (`FOLD`'s OOD grind, `15` at both call sites). -/
abbrev readOodBits : Nat := 15

/-- **`read_ood`'s panic**: `absorb`'s assertion, in the grind, or in the value's `next_scalar` after the grind and
the samples succeed. -/
def readOodFail (vars : Nat) (t : Model.TState) : Prop :=
  grindFail readOodBits t ∨ ∃ t₁, (Model.TM.grindCheck readOodBits).run t = some ((), t₁) ∧
    ∃ z t₂, (Model.TM.samples vars).run t₁ = some (z, t₂) ∧ nextScalarFail t₂

/-- **`read_ood`'s peak and drift**: the samples' buffer. -/
def readOodP (vars : Nat) : Nat := allocP (GenF.Layouts.E.byteSize * vars)

/-- **`read_ood`'s result, two-sided**: `Ok((z, v))` with `z`'s buffer new, capacity `vars`, and the transcript the
Model's; or the `Err` niche, its payload a variant (`ErrWordOk`), the live set as at entry, and no panic. -/
def ReadOodPost (env : EnvH) (t : Model.TState) (bs live : List Hole) (regs : Reg → Word) (m : MachineState)
    (m' : MachineState) (live' : List Hole) : Prop :=
  match (Model.readOodRust (regs .x12).toNat readOodBits).run t with
  | some ((z, v), t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
      EVecAtH m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.VecEE.f0) (z.map Model.limbs) bufs ∧
      m'.getMem (regs .x10 + BitVec.ofNat 64 (GenF.Layouts.VecEE.f0 + GenF.Layouts.Vec.cap)) = regs .x12 ∧
      EAtH m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.VecEE.f1) (Model.limbs v) ∧
      TranscriptAtH env m' (regs .x11) t' bs ∧ proofAddr m' (regs .x11) = proofAddr m (regs .x11)
  | none => live'.Perm live ∧
      m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecEE.tagOffset) =
        BitVec.ofNat 64 GenF.Layouts.ResultVecEE.Err.tag ∧
      ErrWordOk m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecEE.Err.f0) ∧ ¬ readOodFail (regs .x12).toNat t

/-- **`read_ood(transcript, vars, 15) -> Result<(Vec<E>, E), VerifierError>`** (`sret` slot in `a0`, transcript in
`a1`, `vars` in `a2`), owning nothing: for every transcript `t` owning `bs` (blocks in use), `ReadOodPost`; it stops
only without `Room` for `readOodP vars` or at the panic (`readOodFail`). It writes its stack, the slot, the
transcript and the heap outside the blocks in use. -/
def ReadOodC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole), ContractXTH env p i need
    (fun live own _ regs m => own = [] ∧
      TranscSlotPre env live bs (regs .x2) (regs .x11) (regs .x10) GenF.Layouts.ResultVecEE.byteSize t m)
    (fun live _ _ regs m _ m' live' => ReadOodPost env t bs live regs m m' live')
    (fun regs _ a => ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecEE.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize))
    (fun regs _ => readOodP (regs .x12).toNat) (fun regs _ => readOodP (regs .x12).toNat)
    (fun _ _ _ regs _ => readOodFail (regs .x12).toNat t)

end Rv64mc.ProofF.Shared
