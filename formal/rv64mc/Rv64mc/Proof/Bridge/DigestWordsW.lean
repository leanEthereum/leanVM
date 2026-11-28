/-
  Rv64mc.Proof.Bridge.DigestWordsW

  `Digest::words`'s windowed partial contract (`HoldsW`), from its total contract (`DigestWordsT.specT`), whose
  postcondition is the partial one's (`Spec.Hash.DigestWords.Post`) and which has no stopping state. The precondition
  is the total one's (`DigestWordsT.PreT`: `DigestWords.Pre`, the slot in a window, the digest in a window and apart
  from the stack below the stack pointer, the corrected partial precondition's `OffStack`); the memory frame is
  `DigestWords.Out`. Unlike `Table.Hash.digestWords`, it does not rest on `memcpy`'s partial contract.

  ## Main definitions

  * `specW`

  ## Main results

  * `ofT`
-/

import Rv64mc.Proof.Hash.DigestWordsT
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Bridge.DigestWordsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Proof.Hash Rv64mc.Spec.Hash.DigestWords

/-- **The windowed partial contract of `Digest::words`**, for every digest. -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ d, HoldsW env p i need (DigestWordsT.PreT env d) (Post d) Out

/-- `Digest::words`' total contract gives its windowed partial one. -/
theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : DigestWordsT.specT env p i need) :
    specW env p i need := fun d =>
  (h d).holds_stop_code fun _ _ _ _ _ h => h.elim

end Rv64mc.Proof.Bridge.DigestWordsW

/-- info: 'Rv64mc.Proof.Bridge.DigestWordsW.ofT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bridge.DigestWordsW.ofT
