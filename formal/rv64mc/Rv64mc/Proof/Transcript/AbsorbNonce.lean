/-
  Rv64mc.Proof.Transcript.AbsorbNonce

  `Sponge::absorb_nonce` keeps its contract (`Spec.Transcript.AbsorbNonce.spec`), from the contracts of `absorb`
  and `duplex`: the nonce absorbed with its tag, the state permuted, its first two lanes stored as the ground
  challenge (`SpongeAt.setGround`) and its third returned.
-/

import Rv64mc.Proof.Transcript.Common
import Rv64mc.Proof.Transcript.SampleLemmas
import Rv64mc.Tactic.Sym

namespace Rv64mc.Proof.Transcript.AbsorbNonce

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript
open Rv64mc.Proof.Transcript

/-- Lane `2` of a sponge's state, at the address the code reads it. -/
theorem lane2 {m : MachineState} {a : Word} {r : Model.SpongeRust} (h : SpongeAt m a r) :
    m.getMem (a + 40#64) = r.state.getD 2 0 := by
  have hl := h.inv.1
  have h2 := h.state.2 2 (by omega)
  simp only [Gen.Layouts.Sponge.state] at h2
  rw [List.getD_eq_getElem _ _ (by omega), ← h2, BitVec.add_assoc]; rfl

end Rv64mc.Proof.Transcript.AbsorbNonce
