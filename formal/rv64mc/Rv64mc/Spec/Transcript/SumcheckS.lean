/-
  Rv64mc.Spec.Transcript.SumcheckS

  `sumcheck`'s and `sumcheck_round_poly`'s contracts admitting equalities in the static data. Three call sites pass
  `sumcheck` a constant slice of `Option<E>` from `.rodata` (`verify_bus_balance` steps 284 and 285,
  `verify_keccak` steps 446 and 447, `verify_layer` steps 220 and 221), above `NEXT`, where `Sumcheck.Pre`'s
  `Env.Live` fails; `sumcheck` passes each element on to `sumcheck_round_poly` (its step 59), where
  `SumcheckRoundPoly.Pre`'s `Safe` (allocated before, or in a caller's frame) fails too. The corrected contracts
  admit a slice in the heap or between the heap's end and `NEXT`'s address (`InStatic`), which no call writes
  (`Env.MayWrite`), and, for `sumcheck_round_poly`, which reads its `Option<E>` before any call (its steps 18, 21,
  22), any element apart from its own stack (`OffStack`). The second contracts' preconditions are weaker, so they
  are stronger statements, not implied by the first: they are what a proof of each must establish.

  ## Main definitions

  * `InStatic`, `Sumcheck.PreS`, `Sumcheck.specS`, `SumcheckRoundPoly.PreS`, `SumcheckRoundPoly.specS`
-/

import Rv64mc.Spec.Transcript.Sumcheck
import Rv64mc.Spec.Transcript.SumcheckRoundPoly
import Rv64mc.Spec.Runtime.Mem

namespace Rv64mc.Spec.Transcript

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters

/-- `[a, a + n)` between the heap's end and `NEXT`'s address: the static data's region, which no call writes. -/
def InStatic (env : Env) (a : Word) (n : Nat) : Prop :=
  env.heapEnd.toNat ≤ a.toNat ∧ a.toNat + n ≤ env.nextAddr.toNat

namespace Sumcheck

def PreS (env : Env) (t : Model.TState) (claim : E) (eqs : List (Option E)) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  TranscriptAt env m (regs .x11) t ∧ NextScalar.SlotArgs env Layouts.ResultVecEE.byteSize regs m ∧
    regs .x12 = (Model.limbs claim).1 ∧ regs .x13 = (Model.limbs claim).2 ∧
    SliceArgs OptionsAt m (regs .x15) (regs .x16) eqs ∧
    (env.Live m (regs .x15) (Layouts.OptionE.byteSize * eqs.length) ∨
      InStatic env (regs .x15) (Layouts.OptionE.byteSize * eqs.length))

/-- **`sumcheck`'s contract, its equalities in the heap or the static data.** -/
def specS (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t claim eqs, Holds env p i need (PreS env t claim eqs) (Post env t claim eqs)
    (NextScalar.Out Layouts.ResultVecEE.byteSize)

end Sumcheck

namespace SumcheckRoundPoly

def PreS (env : Env) (t : Model.TState) (claim : E) (eq : Option E) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  TranscriptAt env m (regs .x11) t ∧ NextScalar.SlotArgs env Layouts.ResultVecE.byteSize regs m ∧
    regs .x13 = (Model.limbs claim).1 ∧ regs .x14 = (Model.limbs claim).2 ∧ OptionEAt m (regs .x15) eq ∧
    Runtime.OffStack env (regs .x2) (regs .x15) Layouts.OptionE.byteSize ∧
    (regs .x15).toNat + Layouts.OptionE.byteSize < 2 ^ 64

/-- **`sumcheck_round_poly`'s contract, its `Option<E>` anywhere apart from its stack.** -/
def specS (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t claim eq, Holds env p i need (PreS env t claim eq) (Post env t claim eq)
    (NextScalar.Out Layouts.ResultVecE.byteSize)

end SumcheckRoundPoly

end Rv64mc.Spec.Transcript
