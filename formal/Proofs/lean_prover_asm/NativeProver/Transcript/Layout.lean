module

public import Bridge.ProverAsm.Statement.Transcript.Layout
public import NativeProver.Transcript.Model

/-!
# The state's bytes and the three values a step works on

`ProverAsm.Statement.Transcript.StateBytes` says the 240 bytes are a state of a sponge. A proof
over the machine code reads them as the lanes, the count and the challenge `Holds` relates to the
sponge (`holds_of_stateBytes`), and gives the bytes it leaves back (`stateBytes_of_holds`).
-/

public section

namespace NativeProver.Transcript

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash
open ProverAsm.Statement.Transcript

variable {lanes : KeccakState} {n : UInt64} {ground : Option E} {sponge : Sponge}

/-- The bytes of three values that hold a sponge are a state of it, whatever the 24 bytes after
the tag of an absent challenge. -/
theorem stateBytes_of_holds (h : Holds lanes n ground sponge) {spare : List UInt8}
    (hspare : spare.length = scalarSize) :
    StateBytes (groundBytes ground spare ++ lanesBytes lanes ++ wordBytes n) sponge := by
  refine ⟨h.bound, spare, hspare, ?_⟩
  have hn : n = sponge.pending.length.toUInt64 := by
    rw [← h.nPending]
    simp
  rw [h.lanes, h.ground, hn]

/-- A state of a sponge is the bytes of three values that hold it. -/
theorem holds_of_stateBytes {bytes : List UInt8} (h : StateBytes bytes sponge) :
    ∃ spare : List UInt8, spare.length = scalarSize ∧
      Holds (duplexInput sponge) sponge.pending.length.toUInt64 sponge.ground sponge ∧
      bytes = groundBytes sponge.ground spare ++ lanesBytes (duplexInput sponge) ++
        wordBytes sponge.pending.length.toUInt64 := by
  obtain ⟨hbound, spare, hspare, hbytes⟩ := h
  refine ⟨spare, hspare, ⟨rfl, ?_, hbound, rfl⟩, hbytes⟩
  have : sponge.pending.length ≤ 4 := hbound
  simp only [Nat.toUInt64, UInt64.toNat_ofNat']
  omega

end NativeProver.Transcript

end
