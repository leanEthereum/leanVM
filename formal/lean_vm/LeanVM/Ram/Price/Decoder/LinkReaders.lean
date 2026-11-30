module

public import LeanVM.Ram.Decoder.CompiledEntry

/-!
# The decoder's readers within their bounds: the contract

The fast decoder's readers, compiled (the seed `decSeedRC`, the statement `decStmtRC`, the witness
`decWitRC`), on the dictionary the replay of a valid execution of the guest leaves
(`replayDict`), the fallback logarithm the decoder passes them (`dlFallback`) priced at most `Dl`
at every point: each within `c₀ + c₁·2^κ` and `Dl` for each of at most `l₀ + l₁·2^κ` fallback
logarithms (`RBound.at`), `2^κ` the memory's words. `ReaderParts` collects the three bounds; the
decoder's price is bounded against it.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.DecodeR LeanVM.Ram.Decoder

@[expose] public section

/-- A reader's price bound: `c₀ + c₁·2^κ`, and `l₀ + l₁·2^κ` fallback logarithms. -/
structure RBound where
  c₀ : ℕ
  c₁ : ℕ
  l₀ : ℕ
  l₁ : ℕ

/-- The bound at a memory of `2^κ` words, a fallback logarithm priced at most `Dl`. -/
def RBound.at (b : RBound) (κ Dl : ℕ) : ℕ := b.c₀ + b.c₁ * 2 ^ κ + Dl * (b.l₀ + b.l₁ * 2 ^ κ)

/-- The fallback logarithm the decoder passes its readers. -/
noncomputable abbrev dlFallback : K → Option ℕ :=
  Extraction.Fast.discreteLogWith Extraction.Fast.discreteLogTables

/-- **The dictionary the replay of `t` leaves**, from the empty one: the lane and pc tables, the
entry map. -/
noncomputable def replayDict (t : Execution guestProgram) : Dict :=
  replayR dlFallback guestProgram t.memory Fast.genPows t.stepCount
    (tablesR Dict.empty t.logMemorySize guestProgram) Registers.initial

/-- **The readers' prices**, on a valid execution's replay dictionary, the fallback logarithm
priced at most `Dl`: the seed within `seed`, the statement within `stmt`, the witness within
`wit`. -/
structure ReaderParts (seed stmt wit : RBound) : Prop where
  seed : ∀ {input : PublicInput} {t : Execution guestProgram}, ValidExecution guestProgram input t →
    decSeedRC.price cellTabs (replayDict t) t.memory ≤ seed.at t.logMemorySize 0
  stmt : ∀ {input : PublicInput} {t : Execution guestProgram}, ValidExecution guestProgram input t →
    ∀ (pdl₀ : K → ℕ) (Dl : ℕ), (∀ x, pdl₀ x ≤ Dl) →
      decStmtRC.price cellTabs (replayDict t) t.memory dlFallback pdl₀ ≤ stmt.at t.logMemorySize Dl
  wit : ∀ {input : PublicInput} {t : Execution guestProgram}, ValidExecution guestProgram input t →
    ∀ (pdl₀ : K → ℕ) (Dl : ℕ), (∀ x, pdl₀ x ≤ Dl) →
      decWitRC.price cellTabs Fast.whirTabs (replayDict t) t.memory dlFallback pdl₀ ≤
        wit.at t.logMemorySize Dl

end

end LeanVM.Ram.Price.Dec
