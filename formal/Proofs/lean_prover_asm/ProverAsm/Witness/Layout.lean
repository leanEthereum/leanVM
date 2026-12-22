module

public import Bridge.ProverAsm.Statement.Transcript.Layout

/-!
# Every sponge the transcript reaches has a state

`StateBytes` is not vacuous: a sponge with at most `rateScalars` scalars waiting has bytes that are
a state of it, so the hypothesis `StateAt` of the entry points' statements asks for nothing
impossible of the sponge.
-/

public section

namespace ProverAsm.Witness

open LeanVM.Parameters LeanVM.Protocol.Compile ProverAsm.Statement.Transcript

/-- A sponge with at most `rateScalars` scalars waiting has a state. -/
theorem stateBytes_exists (sponge : Sponge) (h : sponge.pending.length ≤ rateScalars) :
    ∃ bytes, StateBytes bytes sponge :=
  ⟨_, h, List.replicate scalarSize 0, List.length_replicate, rfl⟩

end ProverAsm.Witness

end
