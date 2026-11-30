/-
  Rv64mc.Proof.Runtime.InputWordB

  `Input::word`'s second contract toward `MainSpecB`: on a nonempty slice it does not abort. Its total contract
  (`InputWordT.InputWordSpecT`) stops only with the slice empty (`WordStop`), which `WordPreB` rules out, so the
  stopping set narrows to none (`HoldsT.mono_stop` with the entry's precondition). It does not allocate: with its
  `NEXT`-keeping partial contract (`InputWordSpecN`) it returns with `NEXT` as at entry (`keepsNext`), budget `0`.

  ## Main definitions

  * `WordPreB`, `InputWordSpecB`

  ## Main results

  * `noAbort`, `keepsNext`
-/

import Rv64mc.Proof.Runtime.InputWordT
import Rv64mc.Spec.Runtime.KeepsNext
import Rv64mc.Core.HoldsTOfHolds

namespace Rv64mc.Proof.Runtime.InputWordB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.InputWordT (WordPreT WordStop InputWordSpecT)

/-- `Input::word`'s no-abort precondition: `WordPreT`, and the reader's slice not empty. -/
def WordPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  WordPreT env regs m ∧ m.getMem (inputLenAt (regs .x10)) ≠ 0

/-- **`Input::word` with no abort**: `InputWordSpecT`'s contract with no stopping set, under `WordPreB`. -/
def InputWordSpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (WordPreB env) WordPost WordOut

variable {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}

/-- **`Input::word` does not abort on a nonempty slice**: its only stop reads the slice empty. -/
theorem noAbort (h : InputWordSpecT env p i need) : InputWordSpecB env p i need := by
  have h' : HoldsT env p i need (WordPreB env) WordPost WordOut WordStop :=
    fun Q ret top rest regs m ⟨⟨he, hs, hst, hn, hp, hal⟩, hw⟩ hstop hk =>
      h Q ret top rest regs m ⟨⟨he, hs, hst, hn, hp.1, hal⟩, hw⟩ hstop hk
  exact h'.mono_stop fun _ _ _ _ hp hs => hp.2 hs.2

/-- **`Input::word` keeps `NEXT`** (budget `0`), from its `NEXT`-keeping partial contract. -/
theorem keepsNext (h : InputWordSpecB env p i need) (hn : InputWordSpecN env p i need) :
    HoldsT env p i need (WordPreB env)
      (fun regs m r' m' => WordPost regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) WordOut :=
  Isa.TContract.mono (h.of_holds hn)
    (fun _ _ _ _ ⟨⟨he, hs, hst, hnx, hp, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hnx, ⟨hp, hp.1.1⟩, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hq, _, he⟩, hc⟩ => ⟨⟨ha, hf, hs, hq, by rw [he]; omega⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Runtime.InputWordB

/-- info: 'Rv64mc.Proof.Runtime.InputWordB.noAbort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.InputWordB.noAbort

/-- info: 'Rv64mc.Proof.Runtime.InputWordB.keepsNext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.InputWordB.keepsNext
