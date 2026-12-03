/-
  Rv64mcFaithful.ProofF.Whir.SampleQueriesFrame

  **`sample_queries` changes only the sponge** (`sampleQueries_frame`), the Model half of chaining
  `SampleQueriesC`'s post, which restates only the sponge, into the next transcript call; the memory
  half is `TranscriptAtH.of_sponge`, announced in `Shared/Lemmas/Transcript.lean`.

  ## Main definitions

  * `SpongeOnly`

  ## Main results

  * `sampleQueries_frame`
-/

import Rv64mc.Model.Whir

namespace Rv64mc.ProofF.Whir

open Rv64mc.Model

/-- **Two transcript states that differ at most in the sponge.** -/
def SpongeOnly (t t' : TState) : Prop := t' = { t with sponge := t'.sponge }

theorem SpongeOnly.refl (t : TState) : SpongeOnly t t := by cases t; rfl

theorem SpongeOnly.trans {a b c : TState} (h₁ : SpongeOnly a b) (h₂ : SpongeOnly b c) : SpongeOnly a c := by
  cases a; cases b; cases c; simp only [SpongeOnly, TState.mk.injEq] at *; simp_all

theorem sampleQueriesLoop_frame (bl : BitVec 64) (d count : ℕ) : ∀ (fuel : ℕ) (res : List (BitVec 64))
    (t t' : TState) qs, (sampleQueriesLoop bl d count fuel res).run t = some (qs, t') → SpongeOnly t t'
  | 0, res, t, t', qs, h => by
    simp only [sampleQueriesLoop] at h
    cases h; exact SpongeOnly.refl _
  | fuel + 1, res, t, t', qs, h => by
    simp only [sampleQueriesLoop] at h
    split at h
    · exact SpongeOnly.trans (by cases t; rfl)
        (sampleQueriesLoop_frame bl d count fuel _ { t with sponge := t.sponge.sample.2 } t' qs h)
    · cases h; exact SpongeOnly.refl _

/-- **`sample_queries` changes only the sponge.** -/
theorem sampleQueries_frame {bl : BitVec 64} {count : ℕ} {t t' : TState} {qs : List (BitVec 64)}
    (h : (sampleQueriesRust bl count).run t = some (qs, t')) : SpongeOnly t t' := by
  unfold sampleQueriesRust at h
  cases hd : log2StrictRust bl with
  | none =>
    simp only [hd, TM.ofOption, StateT.run, bind, StateT.bind] at h
    exact absurd h (by intro h; cases h)
  | some d =>
    simp only [hd, TM.ofOption, StateT.run, bind, StateT.bind] at h
    exact sampleQueriesLoop_frame bl d count count [] t t' qs h

end Rv64mc.ProofF.Whir

/-- info: 'Rv64mc.ProofF.Whir.sampleQueries_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Whir.sampleQueries_frame
