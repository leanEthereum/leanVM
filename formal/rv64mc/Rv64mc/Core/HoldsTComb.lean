/-
  Rv64mc.Core.HoldsTComb

  Combinators of total contracts, with nothing specific to a function:

  * `HoldsT.exists_ghost`: a family of contracts indexed by a ghost value gives one whose precondition is that some
    ghost satisfies its precondition, and whose postcondition is that ghost's (so a caller's run names the contract
    once, with no ghost to instantiate: `rv_autoT … using` skips a contract with metavariables).
  * `HoldsT.and_both`: two contracts of one function, the second stopping only at the guest's abort, give one under
    both preconditions with both postconditions, the first's memory frame and stopping set.
  * `HoldsT.and_post`: the same under one precondition.

  ## Main results

  * `HoldsT.exists_ghost`, `HoldsT.and_both`, `HoldsT.and_post`
-/

import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

namespace HoldsT

variable {env : Env} {p : Lprog (Op Reg) Reg} {f need : Nat}
  {Pre Pre' : (Reg → Word) → MachineState → Prop}
  {Post Post' : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
  {Out Out' : (Reg → Word) → MachineState → Word → Prop}
  {Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}

/-- **A ghost chosen by the state**: a family of total contracts gives one whose precondition is that some ghost
    satisfies its precondition, and whose postcondition is that one such ghost's. -/
theorem exists_ghost {α : Type} {P : α → (Reg → Word) → MachineState → Prop}
    {R : α → (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    (h : ∀ g, HoldsT env p f need (P g) (R g) Out Stop) :
    HoldsT env p f need (fun regs m => ∃ g, P g regs m) (fun regs m r' m' => ∃ g, P g regs m ∧ R g regs m r' m')
      Out Stop :=
  fun Q ret top rest regs m ⟨⟨he, hs, hst, hn, ⟨g, hg⟩, hal⟩, hw⟩ hstop hk =>
    h g Q ret top rest regs m ⟨⟨he, hs, hst, hn, hg, hal⟩, hw⟩ hstop
      fun r' m' ⟨⟨ha, hf, hs', hR⟩, hc⟩ => hk r' m' ⟨⟨ha, hf, hs', ⟨g, hg, hR⟩⟩, hc⟩

/-- **Two total contracts of the same function** give one under both preconditions with both postconditions. -/
theorem and_both (h : HoldsT env p f need Pre Post Out Stop) (h' : HoldsT env p f need Pre' Post' Out' AbortStop) :
    HoldsT env p f need (fun regs m => Pre regs m ∧ Pre' regs m)
      (fun regs m r' m' => Post regs m r' m' ∧ Post' regs m r' m') Out Stop :=
  (h.of_holds h'.holds_abort).mono
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, hP'⟩, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hn, ⟨hP, hP', he.2 ▸ hw⟩, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

/-- **Two total contracts of the same function under the same precondition** give one with both postconditions. -/
theorem and_post (h : HoldsT env p f need Pre Post Out Stop) (h' : HoldsT env p f need Pre Post' Out' AbortStop) :
    HoldsT env p f need Pre (fun regs m r' m' => Post regs m r' m' ∧ Post' regs m r' m') Out Stop :=
  (h.and_both h').mono
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hn, ⟨hP, hP⟩, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

end HoldsT

end Rv64mc
