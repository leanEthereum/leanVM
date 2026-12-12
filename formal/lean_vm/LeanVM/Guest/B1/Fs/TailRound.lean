/-
  LeanVM.Guest.B1.Fs.TailRound

  B1 for `opening_tail_round`: its core IR computes its meaning (`TailRoundP.lean`), in every
  program that finds it and at the guest's `coreProgram`.
-/

module

public import LeanVM.Guest.B1.Fs.TailRoundP
import LeanVM.Guest.B1.Common.Find
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.CoreFind
import LeanVM.Guest.B1.Common.Vc
public import LeanVM.Guest.Pack.P13.Core
import LeanVM.Guest.Vc

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **`opening_tail_round` is its meaning**, in every program that finds it: `vc` computes its
condition, the two stream words, the five loads, the permutation and its output run's address. -/
theorem opening_tail_round_holdsP (P : Program)
    [Finds P fn_idx% «opening_tail_round» Fn.«opening_tail_round».core] : opening_tail_round_SpecP P := by
  intro rd args rets
  rw [rel_iff_fnSem (Finds.find (P := P) (fn := Fn.«opening_tail_round».core))]
  rcases args with _ | ⟨fs0, _ | ⟨cur, _ | ⟨claim, _ | ⟨tabs, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_four] <;>
    simp only [MeaningOpeningTailRound]
  simp (disch := simp) only [ofWords_absorbAll_squeeze]
  constructor
  · rintro ⟨x4, h4, x7, h7, x10, h10, x11, h11, x12, h12, x13, h13, x14, h14, x33, hK, hst, hr⟩
    exact ⟨x4, x7, readsAt_two.mpr ⟨h4, h7⟩, [x10, x11, x12, x13, x14],
      capAt_iff.mpr ⟨_, _, _, _, _, rfl, h10, h11, h12, h13, h14⟩, x33, stateAt_iff.mpr ⟨hK, hst⟩,
      hr.symm⟩
  · rintro ⟨c0, c2, hr, ws, hw, p, hs, rfl⟩
    obtain ⟨w0, w1, w2, w3, w4, rfl, h0, h1, h2, h3, h4⟩ := capAt_iff.mp hw
    obtain ⟨hc0, hc2⟩ := readsAt_two.mp hr
    exact ⟨c0, hc0, c2, hc2, w0, h0, w1, h1, w2, h2, w3, h3, w4, h4, p, (stateAt_iff.mp hs).1,
      (stateAt_iff.mp hs).2, rfl⟩

/-- `opening_tail_round`'s core IR is its meaning. -/
abbrev opening_tail_round_Spec : Prop := opening_tail_round_SpecP coreProgram

theorem find_opening_tail_round : coreProgram.find? fn_idx% «opening_tail_round» = some
    fn% «opening_tail_round» :=
  coreProgram_find?_at (j := idx% «opening_tail_round») rfl

instance finds_opening_tail_round : Finds coreProgram fn_idx% «opening_tail_round» Fn.«opening_tail_round».core :=
  ⟨find_opening_tail_round⟩

/-- **`opening_tail_round`'s core IR is its meaning.** -/
theorem opening_tail_round_holds : opening_tail_round_Spec := opening_tail_round_holdsP coreProgram

end
end LeanVM.Guest.B1
