/-
  LeanVM.Guest.B1.Fs.PlainRound

  B1 for `plain_round`: its core IR computes its meaning (`PlainRoundP.lean`), in every program
  that finds it and at the guest's `coreProgram`.
-/

module

public import LeanVM.Guest.B1.Fs.PlainRoundP
import LeanVM.Guest.B1.Common.Find
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.CoreFind
import LeanVM.Guest.B1.Common.Vc
public import LeanVM.Guest.Pack.P0.Core
import LeanVM.Guest.Vc

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **`plain_round` is its meaning**, in every program that finds it: `vc` computes its condition,
the two stream words and their packed cells, the five loads, the permutation, the challenge and its
output run's address. -/
theorem plain_round_holdsP (P : Program)
    [Finds P fn_idx% «plain_round» Fn.«plain_round».core] : plain_round_SpecP P := by
  intro rd args rets
  rw [rel_iff_fnSem (Finds.find (P := P) (fn := Fn.«plain_round».core))]
  rcases args with _ | ⟨fs0, _ | ⟨cur, _ | ⟨claim, _ | ⟨_, _⟩⟩⟩⟩ <;>
    vc [word_zero, word_one, word_four, word_y_sq] <;>
    simp only [MeaningPlainRound]
  simp (disch := simp) only [ofWords_absorbAll_squeeze, pendCells, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.length_cons,
    List.length_nil, List.replicate, Keccak.challengeOf_cells, dsObserve]
  constructor
  · rintro ⟨x3, h3, x6, k6, -, x12, h12, x15, k15, -, x21, h21, x22, h22, x23, h23, x24, h24, x25,
      h25, t3, -, t12, -, -, -, -, -, t21, t22, t23, t24, t25, x47, hK, hst, hr⟩
    obtain ⟨e3, e6⟩ := fsPack_pin k6 t3 1
    obtain ⟨e12, e15⟩ := fsPack_pin k15 t12 1
    rw [e3, e6, e12, e15] at hst hr
    exact ⟨x3, x12, readsAt_two.mpr ⟨h3, h12⟩, [x21, x22, x23, x24, x25],
      capAt_iff.mpr ⟨_, _, _, _, _, rfl, h21, h22, h23, h24, h25, t21, t22, t23, t24, t25⟩, x47,
      stateAt_iff.mpr ⟨hK, hst⟩, hr.symm⟩
  · rintro ⟨c0, c2, hr, ws, hw, p, hs, rfl⟩
    obtain ⟨w0, w1, w2, w3, w4, rfl, h0, h1, h2, h3, h4, t0, t1, t2, t3, t4⟩ := capAt_iff.mp hw
    obtain ⟨hc0, hc2⟩ := readsAt_two.mp hr
    obtain ⟨k0, z0, z0'⟩ := fsPack_honest c0 1
    obtain ⟨k2, z2, z2'⟩ := fsPack_honest c2 1
    obtain ⟨e0, e1⟩ := fsPack_pin k0 z0 1
    obtain ⟨e2, e3⟩ := fsPack_pin k2 z2 1
    refine ⟨c0, hc0, _, k0, k0, c2, hc2, _, k2, k2, w0, h0, w1, h1, w2, h2, w3, h3, w4, h4, z0, z0',
      z2, z2', limb_zero 2, limb_zero 2, limb_zero 2, limb_zero 2, t0, t1, t2, t3, t4, p, ?_⟩
    rw [e0, e1, e2, e3]
    exact ⟨(stateAt_iff.mp hs).1, (stateAt_iff.mp hs).2, rfl⟩

/-- **`fs_next`'s and `challenge_from_state`'s templates are the guest's**: `plain_round`'s first
ten statements are `fsNextT` of its first stream word, and its challenge is `challengeT` of the
permutation's first two cells. -/
theorem plain_round_templates :
    stmtsEqb ((fn% «plain_round»).body.take 10) (fsNextT (.n 1) 0 3) = true ∧
      stmtsEqb (((fn% «plain_round»).body.drop 31).take 3) (challengeT (.n 31) (.n 32) 44) = true := by
  decide +kernel

/-- `plain_round`'s core IR is its meaning. -/
abbrev plain_round_Spec : Prop := plain_round_SpecP coreProgram

theorem find_plain_round : coreProgram.find? fn_idx% «plain_round» = some fn% «plain_round» :=
  coreProgram_find?_at (j := idx% «plain_round») rfl

instance finds_plain_round : Finds coreProgram fn_idx% «plain_round» Fn.«plain_round».core :=
  ⟨find_plain_round⟩

/-- **`plain_round`'s core IR is its meaning.** -/
theorem plain_round_holds : plain_round_Spec := plain_round_holdsP coreProgram

end
end LeanVM.Guest.B1
