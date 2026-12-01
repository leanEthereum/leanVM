module

public import X86.Pilot.WitPHeadCuts

/-!
# `Witness::prove`'s head (84 to 423): the steps and their composition

One `Prop` per step between the head's cuts (`WitPHeadCuts`); `headOk_of` composes them into `HeadOk`, the weights'
loop by induction on the turns left. `headOk` states `HeadOk` for `headC` and `headR`, the callees whose head the
steps' proofs fix.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts

@[expose] public section

variable (C : Callees) (R : Rep C)

section
variable [XHostV] [AllocModel]

/-- A step from cut `P` to cut `Q`, for the entry's precondition. -/
def HStep (K : Nat) (P Q : MachineData → List V → List V → MachineState → Prop) : Prop :=
  ∀ m, Pre C R K m → ∀ seg rl st, P m seg rl st → Eventually stepX (Q m seg rl) st

/-- **The head's steps.** -/
structure HSteps (K k : Nat) : Prop where
  s84 : HStep C R K (At84 C R K k) (H90 C R K k)
  s90 : HStep C R K (H90 C R K k) (H96 C R K k)
  s96 : HStep C R K (H96 C R K k) (H119 C R K k)
  s119 : HStep C R K (H119 C R K k) (H150 C R K k)
  s150 : HStep C R K (H150 C R K k) fun m seg rl => H162 C R K k m seg rl 0
  s162 : ∀ j, HStep C R K (fun m seg rl => H162 C R K k m seg rl j) fun m seg rl => H175 C R K k m seg rl j
  s175 : ∀ j, HStep C R K (fun m seg rl => H175 C R K k m seg rl j) fun m seg rl st =>
    (j + 1 < 1600 ∧ H162 C R K k m seg rl (j + 1) st) ∨ (j + 1 = 1600 ∧ H209 C R K k m seg rl st)
  s209 : HStep C R K (H209 C R K k) (H219 C R K k)
  s219 : HStep C R K (H219 C R K k) (H265 C R K k)
  s265 : HStep C R K (H265 C R K k) (H324 C R K k)
  s324 : HStep C R K (H324 C R K k) (H328 C R K k)
  s328 : HStep C R K (H328 C R K k) (H336 C R K k)
  s336 : HStep C R K (H336 C R K k) (H343 C R K k)
  s343 : HStep C R K (H343 C R K k) fun m seg rl => H388 C R K k m seg rl 0
  s388 : ∀ i, HStep C R K (fun m seg rl => H388 C R K k m seg rl i) fun m seg rl st =>
    (i = 0 ∧ H388 C R K k m seg rl 1 st) ∨ (i = 1 ∧ H414 C R K k m seg rl st)
  s414 : HStep C R K (H414 C R K k) fun m _ _ st => ∃ words ws c t, At423 C R K k m words ws 0 c t st

variable {C R}

/-- **The weights' loop**: from turn `j`, `n = 1600 - j` turns left, to cut 209. -/
theorem wloop {K k : Nat} (hs : HSteps C R K k) {m : MachineData} (hpre : Pre C R K m) (seg rl : List V) :
    ∀ n j st, 1600 - j = n → H162 C R K k m seg rl j st → Eventually stepX (H209 C R K k m seg rl) st := by
  intro n
  induction n with
  | zero => intro j st hn h; have := h.wl.lt; omega
  | succ n ih =>
    intro j st hn h
    refine Eventually.bind (hs.s162 j m hpre seg rl st h) fun st1 h1 => ?_
    refine Eventually.bind (hs.s175 j m hpre seg rl st1 h1) fun st2 h2 => ?_
    rcases h2 with ⟨-, h3⟩ | ⟨-, h3⟩
    · exact ih (j + 1) st2 (by omega) h3
    · exact .done _ h3

/-- **`HeadOk` from the head's steps.** -/
theorem headOk_of {K k : Nat} (hs : HSteps C R K k) : HeadOk C R K k := by
  intro m hpre seg rl st h84
  refine Eventually.bind (hs.s84 m hpre seg rl st h84) fun st h => ?_
  refine Eventually.bind (hs.s90 m hpre seg rl st h) fun st h => ?_
  refine Eventually.bind (hs.s96 m hpre seg rl st h) fun st h => ?_
  refine Eventually.bind (hs.s119 m hpre seg rl st h) fun st h => ?_
  refine Eventually.bind (hs.s150 m hpre seg rl st h) fun st h => ?_
  refine Eventually.bind (wloop hs hpre seg rl _ 0 st rfl h) fun st h => ?_
  refine Eventually.bind (hs.s209 m hpre seg rl st h) fun st h => ?_
  refine Eventually.bind (hs.s219 m hpre seg rl st h) fun st h => ?_
  refine Eventually.bind (hs.s265 m hpre seg rl st h) fun st h => ?_
  refine Eventually.bind (hs.s324 m hpre seg rl st h) fun st h => ?_
  refine Eventually.bind (hs.s328 m hpre seg rl st h) fun st h => ?_
  refine Eventually.bind (hs.s336 m hpre seg rl st h) fun st h => ?_
  refine Eventually.bind (hs.s343 m hpre seg rl st h) fun st h => ?_
  refine Eventually.bind (hs.s388 0 m hpre seg rl st h) fun st h => ?_
  obtain ⟨-, h⟩ | ⟨h0, -⟩ := h
  · refine Eventually.bind (hs.s388 1 m hpre seg rl st h) fun st h => ?_
    obtain ⟨h1, -⟩ | ⟨-, h⟩ := h
    · exact absurd h1 (by decide)
    · exact hs.s414 m hpre seg rl st h
  · exact absurd h0 (by decide)

end

end

end X86.Pilot.WitPHead
