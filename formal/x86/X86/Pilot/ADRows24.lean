module

public import X86.Pilot.ADRows23

/-!
# `aggregate_deferred_claims`'s rows: `rowsOk`

The rows' step (333 after the tenth round to 472) composed: the rows' vector, the low challenges' `eq` table and its
scalars, the division, the buffer, `dispatch`, the copy, `free`, the weights' vector.
-/

namespace X86.Pilot.ADRows

open X86 X86.Model X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADLR

@[expose] public section

/-- **The rows' step**, given that the low `eq` table's block ends below `2^64` and `dispatch`'s frames fit in the
callees' stack. -/
theorem rowsOk [XHost] [AllocModel] {k K Kc D : Nat} (hEB : EndBelow k K Kc) (hD : D + 200 ≤ Kc) :
    RowsOk k K Kc D := fun hp hc m hpre n _ hA =>
  Eventually.bind (step333r hp hc hpre hA) fun _ h1 =>
  Eventually.bind (step344 hp hc hpre h1) fun st2 h2 =>
  Eventually.bind (step349 hp hc hpre h2 (hEB m n st2 hpre h2)) fun _ h3 =>
  Eventually.bind (step356 hp hc hpre h3) fun _ h4 =>
  Eventually.bind (step360 hp hpre h4) fun _ h5 =>
  Eventually.bind (stepDiv hp hpre h5) fun _ h6 =>
  Eventually.bind (step378 hp hc hpre h6) fun _ ⟨_, h7⟩ =>
  Eventually.bind (step398 hp hpre h7) fun _ h8 =>
  Eventually.bind (step403 hp hc hpre hD h8) fun _ h9 =>
  Eventually.bind (step421 hp hpre h9) fun _ h10 =>
  Eventually.bind (copyLoop hp hpre h10) fun _ h11 =>
  Eventually.bind (step444 hp hc hpre h11) fun _ h12 =>
  Eventually.bind (step450 hp hpre h12) fun _ h13 =>
  Eventually.bind (step451 hp hc hpre h13) fun _ h14 =>
  Eventually.mono (step455 hp hpre h14) fun _ h => .inl h

end

end X86.Pilot.ADRows
