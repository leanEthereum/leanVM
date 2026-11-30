module

public import X86.Pilot.CovDStep228

/-!
# `coverage::sorted_firsts`: the dedup's loops

Phase one (`phase1`, by `n - r`, its comparison `cmp1` by the bytes left), phase two (`phase2`, by `n - c`,
`cmp2`): from `free`'s return to the exit's cut (`dedupRun`).
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill X86.Pilot.CovDedup
open X86.Code.F.Coverage_sorted_firsts (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {m0 : MachineData}

/-- Where the dedup goes. -/
abbrev DOut (k : Nat) (m0 : MachineData) (st : MachineState) : Prop :=
  (∃ g', At2H k m0 176 (allocO m0 176 120) c210 (P210 m0) g' st) ∨
    ∃ g', At2H k m0 176 (allocO m0 176 120) c238 (P238 m0) g' st

theorem cmp1 (hp : Placed code k) : ∀ (c : Nat) (g : Nat → BitVec 64) (st : MachineState), 64 - (g 59).toNat = c →
    At2H k m0 176 (allocO m0 176 120) c197 (P197 m0) g st →
    Eventually stepX (fun st' => (∃ g', At2H k m0 176 (allocO m0 176 120) c180 (P180 m0) g' st' ∧
      (g' 54).toNat = (g 54).toNat + 1) ∨ DOut k m0 st') st
  | c, g, st, hc, hA => by
    refine X86.Eventually.bind (step197 hp hA) fun st' ⟨g', h⟩ => ?_
    rcases h with ⟨h1, e54, hlt⟩ | ⟨h1, t54⟩ | h1 | h1
    · exact X86.Eventually.mono (cmp1 hp _ g' st' rfl h1) fun _ h => h.imp (fun ⟨g'', h2, t⟩ => ⟨g'', h2, by
        rw [t, e54]⟩) id
    · exact .done _ (.inl ⟨g', h1, t54⟩)
    · exact .done _ (.inr (.inl ⟨g', h1⟩))
    · exact .done _ (.inr (.inr ⟨g', h1⟩))
  termination_by c => c
  decreasing_by omega

theorem phase1 (hp : Placed code k) : ∀ (c : Nat) (g : Nat → BitVec 64) (st : MachineState),
    nOf m0 - (g 54).toNat = c → At2H k m0 176 (allocO m0 176 120) c180 (P180 m0) g st →
    Eventually stepX (DOut k m0) st
  | c, g, st, hc, hA => by
    have hrn := hA.p.2.rn
    refine X86.Eventually.bind (step180 hp hA) fun st1 ⟨g1, h1, e54⟩ => ?_
    refine X86.Eventually.bind (cmp1 hp _ g1 st1 rfl h1) fun st2 h2 => ?_
    rcases h2 with ⟨g2, h2, t54⟩ | h2
    · exact phase1 hp _ g2 st2 rfl h2
    · exact .done _ h2
  termination_by c => c
  decreasing_by
    rw [e54] at t54
    have := h2.p.2.rn
    omega

theorem cmp2 (hp : Placed code k) : ∀ (c : Nat) (g : Nat → BitVec 64) (st : MachineState), 64 - (g 64).toNat = c →
    At2H k m0 176 (allocO m0 176 120) c228 (P228 m0) g st →
    Eventually stepX (fun st' => (∃ g', At2H k m0 176 (allocO m0 176 120) c210 (P210 m0) g' st' ∧
      (g' 60).toNat = (g 60).toNat + 1) ∨ ∃ g', At2H k m0 176 (allocO m0 176 120) c238 (P238 m0) g' st') st
  | c, g, st, hc, hA => by
    refine X86.Eventually.bind (step228 hp hA) fun st' ⟨g', h⟩ => ?_
    rcases h with ⟨h1, e60, hlt⟩ | ⟨h1, t60⟩ | h1
    · exact X86.Eventually.mono (cmp2 hp _ g' st' rfl h1) fun _ h => h.imp (fun ⟨g'', h2, t⟩ => ⟨g'', h2, by
        rw [t, e60]⟩) id
    · exact .done _ (.inl ⟨g', h1, t60⟩)
    · exact .done _ (.inr ⟨g', h1⟩)
  termination_by c => c
  decreasing_by omega

theorem phase2 (hp : Placed code k) : ∀ (c : Nat) (g : Nat → BitVec 64) (st : MachineState),
    nOf m0 - (g 60).toNat = c → At2H k m0 176 (allocO m0 176 120) c210 (P210 m0) g st →
    Eventually stepX (fun st' => ∃ g', At2H k m0 176 (allocO m0 176 120) c238 (P238 m0) g' st') st
  | c, g, st, hc, hA => by
    refine X86.Eventually.bind (step210 hp hA) fun st1 ⟨g1, h1, e54, e60⟩ => ?_
    refine X86.Eventually.bind (cmp2 hp _ g1 st1 rfl h1) fun st2 h2 => ?_
    rcases h2 with ⟨g2, h2, t60⟩ | h2
    · exact phase2 hp _ g2 st2 rfl h2
    · exact .done _ h2
  termination_by c => c
  decreasing_by
    rw [e60] at t60
    obtain ⟨_, K, hk⟩ := h2.p
    have := hk.cn
    omega

/-- **The dedup**: from `free`'s return to the exit's cut. -/
theorem dedupRun (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m0 176 (allocO m0 176 120) c171 (P171 m0) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m0 176 (allocO m0 176 120) c238 (P238 m0) g' st') st :=
  X86.Eventually.bind (step171 hp hA) fun st1 ⟨g1, h1⟩ =>
    X86.Eventually.bind (phase1 hp _ g1 st1 rfl h1) fun st2 h2 => by
      rcases h2 with ⟨g2, h2⟩ | h2
      · exact phase2 hp _ g2 st2 rfl h2
      · exact .done _ h2

end

end

end X86.Pilot.CovPass
