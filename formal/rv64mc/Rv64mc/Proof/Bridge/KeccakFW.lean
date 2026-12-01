/-
  Rv64mc.Proof.Bridge.KeccakFW

  `keccak_f`'s windowed partial contract (`HoldsW`): from `KeccakFT.KeccakPreT` (the state 8-byte aligned, in a
  window apart from the stack below the stack pointer), `Spec.Hash.KeccakF.Pre` (the 25 lanes, the state a caller's)
  and `Windows`, it leaves `Model.keccakFRust`'s lanes (`Spec.Hash.KeccakF.Post`), writing at most the state, with the
  code map kept. It comes from the functional total contract `Proof.Hash.KeccakF.entry_ok`, which has no stopping
  state.

  ## Main definitions

  * `PreW`, `specT`, `specW`

  ## Main results

  * `ofT`
-/

import Rv64mc.Proof.Hash.KeccakF.Entry
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Bridge.KeccakFW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Hash.KeccakF

/-- The precondition: the total one and the partial one. -/
def PreW (env : Env) (ws : List Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  Hash.KeccakFT.KeccakPreT env regs m ∧ Pre env ws regs m

/-- **The functional total contract of `keccak_f`**, for every state. -/
def specT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws, HoldsT env p i need (PreW env ws) (Post ws) Out

/-- **The windowed partial contract of `keccak_f`**, for every state. -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws, HoldsW env p i need (PreW env ws) (Post ws) Out

/-- The functional total contract gives the windowed partial one. -/
theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specT env p i need) : specW env p i need :=
  fun ws => (h ws).holds_stop_code fun _ _ _ _ _ h => h.elim

end Rv64mc.Proof.Bridge.KeccakFW

/-- info: 'Rv64mc.Proof.Bridge.KeccakFW.ofT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bridge.KeccakFW.ofT
