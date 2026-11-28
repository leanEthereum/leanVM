/-
  Rv64mc.Spec.Whir.StackedOpeningAl

  `verify_whir`'s and `verify_stacked_opening`'s contracts with their transcript's leaves aligned (statements only).
  Both reach `Transcript::merkle` with their transcript (`verify_whir` at template steps 351 and 710; it is
  `verify_stacked_opening`'s callee), whose result in checked mode depends on the roots of the paths' leaves, hashed
  from their bytes; `WhirPreR` and `PreR` carry the paths through `TranscriptAt`, which asks no alignment of a leaf's
  buffer. So `whirSpecR` and `specR` fail on an unaligned nonempty leaf as `Merkle.specR` does
  (`Spec.Transcript.MerkleAl`). `WhirPreAl` and `PreAl` add `TranscriptAl`. Each is implied by its `R` contract.

  ## Main definitions

  * `WhirPreAl`, `whirSpecAl`, `PreAl`, `specAl`

  ## Main results

  * `whirSpecAl_of_whirSpecR`, `specAl_of_specR`
-/

import Rv64mc.Spec.Whir.StackedOpeningR
import Rv64mc.Spec.Transcript.LeafAligned

namespace Rv64mc.Spec.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript

variable {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}

/-- `WhirPreR`, the leaves of the transcript's proof aligned. -/
def WhirPreAl (env : Env) (t : Model.TState) (target : E) (root : List (BitVec 8))
    (cs : List (Model.StackWeightRust × E)) (scales : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  WhirPreR env t target root cs scales regs m ∧ TranscriptAl m (regs .x10) t

/-- **`verify_whir`'s contract, writing the root, the leaves aligned.** -/
def whirSpecAl (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t target root cs scales,
    Holds env p i need (WhirPreAl env t target root cs scales) (WhirPost env t target root cs scales) OutWhirR

theorem whirSpecAl_of_whirSpecR (h : whirSpecR env p i need) : whirSpecAl env p i need :=
  fun t target root cs scales G n Q ret top rest regs m ⟨he, hs, hst, hn, hP, hal⟩ hk =>
    h t target root cs scales G n Q ret top rest regs m ⟨he, hs, hst, hn, hP.1, hal⟩ hk

/-- `PreR`, the leaves of the transcript's proof aligned. -/
def PreAl (env : Env) (t : Model.TState) (root : List (BitVec 8)) (cs : List (Model.StackWeightRust × E))
    (regs : Reg → Word) (m : MachineState) : Prop :=
  PreR env t root cs regs m ∧ TranscriptAl m (regs .x10) t

/-- **`verify_stacked_opening`'s contract, writing the root, the leaves aligned.** -/
def specAl (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t root cs, Holds env p i need (PreAl env t root cs) (Post env t root cs) OutR

theorem specAl_of_specR (h : specR env p i need) : specAl env p i need :=
  fun t root cs G n Q ret top rest regs m ⟨he, hs, hst, hn, hP, hal⟩ hk =>
    h t root cs G n Q ret top rest regs m ⟨he, hs, hst, hn, hP.1, hal⟩ hk

end Rv64mc.Spec.Whir.StackedOpening
