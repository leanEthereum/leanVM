module

public import X86.Pilot.CovStep46
public import X86.Pilot.CovStep64
public import X86.Pilot.CovStep84
public import X86.Pilot.CovStep90
public import X86.Pilot.CovStep101
public import X86.Pilot.CovStep122
public import X86.Pilot.CovStep143

/-!
# `coverage::sorted_firsts`: the merge passes

The loops, innermost first, each by its measure: the comparison (`cmpLoop`, the bytes left), a block's slots
(`slotLoop`, `hi` minus the slot), a pass's blocks (`blockLoop`, the blocks left), the passes (`passLoop`, `n - w`):
from a pass's head to `free`'s return with the sorted order.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill
open X86.Code.F.Coverage_sorted_firsts (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {m0 : MachineData}

/-- **The comparison** to the slot it chooses. -/
theorem cmpLoop (hp : Placed code k) : ∀ (c : Nat) (g : Nat → BitVec 64) (st : MachineState), 64 - posOf g = c →
    At2H k m0 176 (allocO m0 176 120) c122 (P122 m0) g st →
    Eventually stepX (fun st' => ∃ g', (At2H k m0 176 (allocO m0 176 120) c90 (P90 m0) g' st' ∨
      At2H k m0 176 (allocO m0 176 120) c136 (P136 m0) g' st') ∧ ∀ j, 25 ≤ j → j ≤ 44 → g' j = g j) st
  | c, g, st, hc, hA => by
    refine X86.Eventually.bind (step122 hp hA) fun st' ⟨g', h, he⟩ => ?_
    rcases h with ⟨hA', hlt⟩ | hA' | hA'
    · exact X86.Eventually.mono (cmpLoop hp (64 - posOf g') g' st' rfl hA') fun _ ⟨g'', h2, he2⟩ =>
        ⟨g'', h2, fun j h1 h3 => (he2 j h1 h3).trans (he j h1 h3)⟩
    · exact .done _ ⟨g', .inl hA', he⟩
    · exact .done _ ⟨g', .inr hA', he⟩
  termination_by c => c
  decreasing_by omega

/-- The slot's measure. -/
abbrev slotM (g : Nat → BitVec 64) : Nat := (g 42).toNat - slotOf g

/-- **A slot written**, then the next one or the block's end. -/
theorem slotNext (hp : Placed code k) {g g1 : Nat → BitVec 64} {st : MachineState}
    (he : ∀ j, 25 ≤ j → j ≤ 44 → g1 j = g j)
    (hA : At2H k m0 176 (allocO m0 176 120) c90 (P90 m0) g1 st ∨
      At2H k m0 176 (allocO m0 176 120) c136 (P136 m0) g1 st) :
    Eventually stepX (fun st' => ∃ g', ((At2H k m0 176 (allocO m0 176 120) c84 (P84 m0) g' st' ∧
      slotM g' < slotM g) ∨ At2H k m0 176 (allocO m0 176 120) c143 (P143 m0) g' st') ∧ g' 32 = g 32 ∧
      g' 33 = g 33) st := by
  have hm : slotM g1 = slotM g := by
    unfold slotM slotOf
    rw [he 42 (by decide) (by decide), he 43 (by decide) (by decide), he 44 (by decide) (by decide),
      he 41 (by decide) (by decide)]
  rcases hA with hA | hA
  · exact X86.Eventually.mono (step90 hp hA) fun _ ⟨g', h, h32, h33⟩ =>
      ⟨g', h.imp (fun h => ⟨h.1, by unfold slotM at hm ⊢; omega⟩) id, h32.trans (he 32 (by decide) (by decide)),
        h33.trans (he 33 (by decide) (by decide))⟩
  · exact X86.Eventually.mono (step136 hp hA) fun _ ⟨g', h, h32, h33⟩ =>
      ⟨g', h.imp (fun h => ⟨h.1, by unfold slotM at hm ⊢; omega⟩) id, h32.trans (he 32 (by decide) (by decide)),
        h33.trans (he 33 (by decide) (by decide))⟩

/-- **A block's slots** to its end. -/
theorem slotLoop (hp : Placed code k) : ∀ (c : Nat) (g : Nat → BitVec 64) (st : MachineState), slotM g = c →
    At2H k m0 176 (allocO m0 176 120) c84 (P84 m0) g st →
    Eventually stepX (fun st' => ∃ g', At2H k m0 176 (allocO m0 176 120) c143 (P143 m0) g' st' ∧ g' 32 = g 32 ∧
      g' 33 = g 33) st
  | c, g, st, hc, hA => by
    have cont : ∀ st1 (g1 : Nat → BitVec 64), (∀ j, 25 ≤ j → j ≤ 44 → g1 j = g j) →
        (At2H k m0 176 (allocO m0 176 120) c90 (P90 m0) g1 st1 ∨
          At2H k m0 176 (allocO m0 176 120) c136 (P136 m0) g1 st1) →
        Eventually stepX (fun st' => ∃ g', At2H k m0 176 (allocO m0 176 120) c143 (P143 m0) g' st' ∧
          g' 32 = g 32 ∧ g' 33 = g 33) st1 := fun st1 g1 he h1 =>
      X86.Eventually.bind (slotNext hp he h1) fun st2 ⟨g2, h2, h32, h33⟩ => by
        rcases h2 with ⟨hA2, hlt⟩ | hA2
        · exact X86.Eventually.mono (slotLoop hp (slotM g2) g2 st2 rfl hA2) fun _ ⟨g3, h3, e32, e33⟩ =>
            ⟨g3, h3, e32.trans h32, e33.trans h33⟩
        · exact .done _ ⟨g2, hA2, h32, h33⟩
    refine X86.Eventually.bind (step84 hp hA) fun st1 ⟨g1, h1, he1⟩ => ?_
    rcases h1 with h1 | h1 | h1
    · exact cont st1 g1 he1 (.inl h1)
    · exact X86.Eventually.bind (step101 hp h1) fun st2 ⟨g2, h2, he2⟩ =>
        X86.Eventually.bind (cmpLoop hp _ g2 st2 rfl h2) fun st3 ⟨g3, h3, he3⟩ =>
          cont st3 g3 (fun j a b => (he3 j a b).trans ((he2 j a b).trans (he1 j a b))) h3
    · exact cont st1 g1 he1 (.inr h1)
  termination_by c => c
  decreasing_by all_goals omega

/-- **A pass's blocks** to the next pass or `free`'s return. -/
theorem blockLoop (hp : Placed code k) (hpre : Pre m0) (hfree : Spec (Labels.label "free") FreePre FreePost) :
    ∀ (c : Nat) (g : Nat → BitVec 64) (st : MachineState), (g 33).toNat = c →
    At2H k m0 176 (allocO m0 176 120) c64 (P64 m0) g st →
    Eventually stepX (fun st' => (∃ g', At2H k m0 176 (allocO m0 176 120) c46 (P46 m0) g' st' ∧
      nOf m0 - wOf g' < nOf m0 - wOf g) ∨ ∃ g', At2H k m0 176 (allocO m0 176 120) c171 (P171 m0) g' st') st
  | c, g, st, hc, hA => by
    refine X86.Eventually.bind (step64 hp hA) fun st1 ⟨g1, h1, e32, e33⟩ => ?_
    refine X86.Eventually.bind (slotLoop hp _ g1 st1 rfl h1) fun st2 ⟨g2, h2, f32, f33⟩ => ?_
    refine X86.Eventually.bind (step143 hp hpre hfree h2) fun st3 h3 => ?_
    have hw : wOf g2 = wOf g := by unfold wOf; rw [f32, e32]
    rcases h3 with ⟨g3, h3, h32, h33⟩ | ⟨g3, h3, hlt⟩ | h3
    · have hw3 : wOf g3 = wOf g := by unfold wOf at hw ⊢; rw [h32]; exact hw
      exact X86.Eventually.mono (blockLoop hp hpre hfree _ g3 st3 rfl h3) fun _ h => by
        rcases h with ⟨g4, h4, hl⟩ | h
        · rw [hw3] at hl
          exact .inl ⟨g4, h4, hl⟩
        · exact .inr h
    · exact .done _ (.inl ⟨g3, h3, by rw [← hw]; exact hlt⟩)
    · exact .done _ (.inr h3)
  termination_by c => c
  decreasing_by
    first
    | exact h33
    | (rw [f33, e33] at h33; omega)

/-- **The passes**: from a pass's head to `free`'s return. -/
theorem passLoop (hp : Placed code k) (hpre : Pre m0) (hfree : Spec (Labels.label "free") FreePre FreePost) :
    ∀ (c : Nat) (g : Nat → BitVec 64) (st : MachineState), nOf m0 - wOf g = c →
    At2H k m0 176 (allocO m0 176 120) c46 (P46 m0) g st →
    Eventually stepX (fun st' => ∃ g', At2H k m0 176 (allocO m0 176 120) c171 (P171 m0) g' st') st
  | c, g, st, hc, hA => by
    refine X86.Eventually.bind (step46 hp hA) fun st1 ⟨g1, h1, e32⟩ => ?_
    refine X86.Eventually.bind (blockLoop hp hpre hfree _ g1 st1 rfl h1) fun st2 h2 => ?_
    rcases h2 with ⟨g2, h2, hlt⟩ | h2
    · exact passLoop hp hpre hfree _ g2 st2 rfl h2
    · exact .done _ h2
  termination_by c => c
  decreasing_by
    have : wOf g1 = wOf g := by unfold wOf; rw [e32]
    omega

end

end

end X86.Pilot.CovPass
