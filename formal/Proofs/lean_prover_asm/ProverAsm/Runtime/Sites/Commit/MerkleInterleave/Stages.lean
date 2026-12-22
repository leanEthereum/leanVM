module

public import ProverAsm.Model.Merkle.Complete.Stage

/-!
# The stages of a tree's completion

A tree of `2^h` leaves, absorbed in blocks of `2^b` leaves, cut at level `c`, with batches of `lanes`
hashes (`Shape`): every block's `complete` goes through the same stages. Stage `s` takes groups of
`2^K s` nodes of level `L s` (stage `0`: a block at the cut); a group climbs `H s` levels
(`climbHeight`) and arrives into its unit of `2^K (s + 1)` nodes, which is a group of stage `s + 1`
(`R s` groups of stage `s` to a unit). The top stage (`Top`) holds the whole level, which climbs to
the root. These are the numbers `complete` computes (`Complete/Stage.lean`'s `unit_shape`), named
once so that every block's path through them is the same: stage `s` is a stage (`IsStage`) when no
stage before it is the top, there are at most `64` of them (`IsStage.le`), and the levels at which
stages arrive are distinct (`arrival_lt`).
-/

namespace ProverAsm.Runtime

open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder

@[expose] public section

/-- A tree's shape: `2^h` leaves, blocks of `2^b`, the cut `c`, the batch width `lanes`. -/
structure Shape where
  h : Nat
  b : Nat
  c : Nat
  lanes : Nat
  lanes_pos : 0 < lanes
  lanes_le : lanes ≤ 512
  h_le : h ≤ 62
  c_le_b : c ≤ b
  b_le_h : b ≤ h
  c_le : c ≤ 8

namespace Shape

variable (sh : Shape)

/-- Stage `s`'s level and group exponent. -/
def LK : Nat → Nat × Nat
  | 0 => (sh.c, sh.b - sh.c)
  | s + 1 => ((LK s).1 + climbHeight sh.lanes (2 ^ (LK s).2),
      min 10 (sh.h - (LK s).1 - climbHeight sh.lanes (2 ^ (LK s).2)))

/-- The level of stage `s`'s groups. -/
def L (s : Nat) : Nat := (sh.LK s).1

/-- Stage `s`'s groups are `2^K s` nodes. -/
def K (s : Nat) : Nat := (sh.LK s).2

/-- The levels stage `s`'s groups climb before they arrive. -/
def H (s : Nat) : Nat := climbHeight sh.lanes (2 ^ sh.K s)

/-- Stage `s` is the top: its one group is the whole level. -/
def Top (s : Nat) : Prop := sh.L s + sh.K s = sh.h

instance (s : Nat) : Decidable (sh.Top s) := inferInstanceAs (Decidable (_ = _))

/-- Stage `s` is reached: no stage before it is the top. -/
def IsStage (s : Nat) : Prop := ∀ s' < s, ¬ sh.Top s'

/-- The groups of stage `s`. -/
def G (s : Nat) : Nat := 2 ^ (sh.h - sh.L s - sh.K s)

/-- The groups of stage `s` in a unit, a group of stage `s + 1`. -/
def R (s : Nat) : Nat := 2 ^ (sh.K (s + 1) - (sh.K s - sh.H s))

/-- The levels stage `s`'s groups climb: to their arrival, or to the root at the top. -/
def bandH (s : Nat) : Nat := if sh.L s + sh.K s = sh.h then sh.K s else sh.H s

variable {sh}

theorem L_zero : sh.L 0 = sh.c := rfl

theorem K_zero : sh.K 0 = sh.b - sh.c := rfl

theorem L_succ (s : Nat) : sh.L (s + 1) = sh.L s + sh.H s := rfl

theorem K_succ (s : Nat) : sh.K (s + 1) = min 10 (sh.h - sh.L s - sh.H s) := rfl

theorem H_le (s : Nat) : sh.H s ≤ sh.K s ∧ sh.K s ≤ sh.H s + 9 :=
  climbHeight_bounds sh.lanes_pos sh.lanes_le (sh.K s)

theorem isStage_zero : sh.IsStage 0 := fun _ h ↦ absurd h (Nat.not_lt_zero _)

theorem isStage_succ {s : Nat} : sh.IsStage (s + 1) ↔ sh.IsStage s ∧ ¬ sh.Top s :=
  ⟨fun h ↦ ⟨fun s' hs ↦ h s' (by omega), h s (by omega)⟩,
    fun ⟨h1, h2⟩ s' hs ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | rfl
      · exact h1 s' hs
      · exact h2⟩

/-- A stage's groups fit the tree. -/
theorem le_h : ∀ {s : Nat}, sh.IsStage s → sh.L s + sh.K s ≤ sh.h
  | 0, _ => by rw [L_zero, K_zero]; have := sh.c_le_b; have := sh.b_le_h; omega
  | s + 1, hs => by
    obtain ⟨hs, ht⟩ := isStage_succ.mp hs
    have := le_h hs
    have := H_le (sh := sh) s
    unfold Top at ht
    rw [L_succ, K_succ]
    omega

theorem lt_h {s : Nat} (hs : sh.IsStage s) (ht : ¬ sh.Top s) : sh.L s + sh.K s < sh.h := by
  have := le_h hs; unfold Top at ht; omega

/-- A stage below the top arrives into units no smaller than its arrivals. -/
theorem K_succ_ge {s : Nat} (hs : sh.IsStage s) (ht : ¬ sh.Top s) :
    sh.K s - sh.H s ≤ sh.K (s + 1) ∧ sh.L (s + 1) + sh.K (s + 1) ≤ sh.h := by
  have := lt_h hs ht
  have := H_le (sh := sh) s
  rw [K_succ, L_succ]
  omega

/-- After stage `0`, a stage below the top takes whole units of `2^10` nodes. -/
theorem K_ten {s : Nat} (hs : sh.IsStage (s + 1)) (ht : ¬ sh.Top (s + 1)) : sh.K (s + 1) = 10 := by
  have := lt_h hs ht
  rw [L_succ] at this
  rw [K_succ] at this ⊢
  omega

/-- After stage `0`, a stage below the top climbs at least a level. -/
theorem H_pos {s : Nat} (hs : sh.IsStage (s + 1)) (ht : ¬ sh.Top (s + 1)) : 1 ≤ sh.H (s + 1) := by
  have := K_ten hs ht
  have := H_le (sh := sh) (s + 1)
  omega

theorem L_mono : ∀ {s s' : Nat}, s ≤ s' → sh.L s ≤ sh.L s'
  | s, 0, h => by obtain rfl : s = 0 := by omega
                  exact Nat.le_refl _
  | s, s' + 1, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le h) with h | h
    · have := L_mono (s := s) (s' := s') (by omega); rw [L_succ]; omega
    · rw [h]; exact Nat.le_refl _

theorem le_L_succ : ∀ {s : Nat}, sh.IsStage s → s ≤ sh.L s + 1
  | 0, _ => Nat.zero_le _
  | s + 1, hs => by
    obtain ⟨hs', ht⟩ := isStage_succ.mp hs
    have ih := le_L_succ hs'
    rw [L_succ]
    cases s with
    | zero => omega
    | succ s => have := H_pos hs' ht; omega

/-- **At most `64` stages.** -/
theorem IsStage.le {s : Nat} (hs : sh.IsStage s) : s ≤ 63 := by
  have := le_L_succ hs
  have := le_h hs
  have := sh.h_le
  omega

/-- **Stages arrive at distinct levels.** -/
theorem arrival_lt {s s' : Nat} (hs' : sh.IsStage s') (ht' : ¬ sh.Top s') (hlt : s < s') :
    sh.L s + sh.H s < sh.L s' + sh.H s' := by
  obtain ⟨s', rfl⟩ : ∃ s'', s' = s'' + 1 := ⟨s' - 1, by omega⟩
  have h1 := H_pos hs' ht'
  have h2 : sh.L (s + 1) ≤ sh.L (s' + 1) := L_mono (by omega)
  rw [L_succ] at h2
  omega

theorem arrival_ne {s s' : Nat} (hs : sh.IsStage s) (ht : ¬ sh.Top s) (hs' : sh.IsStage s')
    (ht' : ¬ sh.Top s') (hne : s ≠ s') : sh.L s + sh.H s ≠ sh.L s' + sh.H s' := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact Nat.ne_of_lt (arrival_lt hs' ht' h)
  · exact Nat.ne_of_gt (arrival_lt hs ht h)

/-- The groups of a stage below the top, by units. -/
theorem G_succ {s : Nat} (hs : sh.IsStage s) (ht : ¬ sh.Top s) : sh.G s = sh.G (s + 1) * sh.R s := by
  have := K_succ_ge hs ht
  have := H_le (sh := sh) s
  have := lt_h hs ht
  unfold G R
  rw [← Nat.pow_add, L_succ]
  congr 1
  rw [L_succ] at *
  omega

theorem G_top {s : Nat} (ht : sh.Top s) : sh.G s = 1 := by
  unfold G; unfold Top at ht; rw [show sh.h - sh.L s - sh.K s = 0 by omega]

theorem R_pos (s : Nat) : 0 < sh.R s := Nat.two_pow_pos _

theorem bandH_top {s : Nat} (ht : sh.Top s) : sh.bandH s = sh.K s := by
  unfold bandH; unfold Top at ht; rw [ite_eq_left ht]

theorem bandH_not_top {s : Nat} (ht : ¬ sh.Top s) : sh.bandH s = sh.H s := by
  unfold bandH; unfold Top at ht; rw [ite_eq_right ht]

/-- A unit's size: `min UNIT (2^h >>> level)` at the level stage `s` arrives at. -/
theorem unit_eq {s : Nat} (hs : sh.IsStage s) (ht : ¬ sh.Top s) :
    min unitNodes (2 ^ sh.h >>> (sh.L s + sh.H s)) = 2 ^ sh.K (s + 1) := by
  have := lt_h hs ht
  have := H_le (sh := sh) s
  rw [K_succ, Nat.shiftRight_eq_div_pow, Nat.pow_div (by omega) (by decide)]
  show min (2 ^ 10) _ = _
  rcases Nat.le_total 10 (sh.h - (sh.L s + sh.H s)) with h | h
  · rw [Nat.min_eq_left (Nat.pow_le_pow_right (by decide) h),
      Nat.min_eq_left (by omega : 10 ≤ sh.h - sh.L s - sh.H s)]
  · rw [Nat.min_eq_right (Nat.pow_le_pow_right (by decide) h),
      Nat.min_eq_right (by omega : sh.h - sh.L s - sh.H s ≤ 10)]
    congr 1; omega

/-- A group's arrival index: its unit. -/
theorem arrive_unit {s : Nat} (hs : sh.IsStage s) (ht : ¬ sh.Top s) (g : Nat) :
    g * 2 ^ (sh.K s - sh.H s) / 2 ^ sh.K (s + 1) = g / sh.R s := by
  have := K_succ_ge hs ht
  have e : 2 ^ sh.K (s + 1) = sh.R s * 2 ^ (sh.K s - sh.H s) := by
    unfold R; rw [← Nat.pow_add]; congr 1; omega
  rw [e, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]

end Shape

end

end ProverAsm.Runtime
