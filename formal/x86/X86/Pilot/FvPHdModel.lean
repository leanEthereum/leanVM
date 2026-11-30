module

public import X86.Pilot.FvPGuestCuts

/-!
# `leanvm_fv_prove`'s guest: the model at 512

Every record read (`hintsPre` of the hint count): `programR`'s run is its values (`prog_run`), the instructions' count
is the header's (`ops_len`), and `compiledOf` is `none` where bytes are left or the count's check fails, else the
program (`cmp_rest`, `cmp_cnt`, `cmp_ok`).
-/

namespace X86.Pilot.FvPHd

open X86 X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts

@[expose] public section

theorem run_bind {α β : Type} {x : Rd α} {f : α → Rd β} {s : List UInt8} {b : β} {r : List UInt8} :
    (x >>= f).run s = some (b, r) ↔ ∃ a s', x.run s = some (a, s') ∧ (f a).run s' = some (b, r) := by
  rw [StateT.run_bind]
  constructor
  · intro h
    obtain ⟨⟨a, s'⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨a, s', h1, h2⟩
  · rintro ⟨a, s', h1, h2⟩
    exact Option.bind_eq_some_iff.mpr ⟨(a, s'), h1, h2⟩

theorem run_pure {α : Type} {a b : α} {s r : List UInt8} : (pure a : Rd α).run s = some (b, r) ↔ a = b ∧ s = r := by
  show some (a, s) = some (b, r) ↔ _
  simp

/-- `hintsR` is `hintsA` without the last pc. -/
theorem hintsR_eq (n : Nat) : ∀ k last hs, hintsR n k last hs = (·.2) <$> hintsA n k last hs
  | 0, last, hs => by simp [hintsR, hintsA]
  | k + 1, last, hs => by
    simp only [hintsR, hintsA, map_bind]
    congr 1
    funext w
    split
    · rfl
    · simp only [map_bind]
      congr 1
      funext h
      exact hintsR_eq n k _ _

theorem loopR_len {α : Type} (f : Rd α) : ∀ n acc s xs r, (loopR f n acc).run s = some (xs, r) →
    xs.length = acc.length + n
  | 0, acc, s, xs, r, h => by
    obtain ⟨rfl, -⟩ := run_pure.mp h
    rfl
  | n + 1, acc, s, xs, r, h => by
    obtain ⟨a, s', -, h2⟩ := run_bind.mp h
    have := loopR_len f n _ _ _ _ h2
    simp only [List.length_append, List.length_singleton] at this
    omega

section
variable {j : Nat} {g : List UInt8} {r : List Nat × List (List Nat) × Nat × List (Nat × List HintV)}
  {rest : List UInt8}

theorem hd_run (h : (hintsPre j).run g = some (r, rest)) : ∃ g1, (wordsR 3).run g = some (r.1, g1) := by
  obtain ⟨hd, g1, h1, h2⟩ := run_bind.mp h
  obtain ⟨ops, g2, -, h3⟩ := run_bind.mp h2
  obtain ⟨lh, g3, -, h4⟩ := run_bind.mp h3
  obtain ⟨e, -⟩ := run_pure.mp h4
  exact ⟨g1, by rw [h1, ← e]⟩

theorem ops_len (h : (hintsPre j).run g = some (r, rest)) : r.2.1.length = r.1.getD 1 0 := by
  obtain ⟨hd, g1, -, h2⟩ := run_bind.mp h
  obtain ⟨ops, g2, h3, h3'⟩ := run_bind.mp h2
  obtain ⟨lh, g3, -, h4⟩ := run_bind.mp h3'
  obtain ⟨e, -⟩ := run_pure.mp h4
  rw [← e]
  simpa using loopR_len opR _ [] _ _ _ h3

/-- **`programR`'s run** is the values read, the hint count the header's. -/
theorem prog_run (h : (hintsPre j).run g = some (r, rest)) (hj : j = r.1.getD 2 0) :
    programR.run g = some (⟨r.1.getD 0 0, r.2.1, r.2.2.2⟩, rest) := by
  obtain ⟨hd, g1, h1, h2⟩ := run_bind.mp h
  obtain ⟨ops, g2, h3, h3'⟩ := run_bind.mp h2
  obtain ⟨lh, g3, h4, h4'⟩ := run_bind.mp h3'
  obtain ⟨e, rfl⟩ := run_pure.mp h4'
  subst e
  subst hj
  refine run_bind.mpr ⟨hd, g1, h1, run_bind.mpr ⟨ops, g2, h3, run_bind.mpr ⟨lh.2, g3, ?_, run_pure.mpr ⟨rfl, rfl⟩⟩⟩⟩
  rw [hintsR_eq, StateT.run_map, h4]
  rfl

end

/-! ## `compiledOf` -/

section
variable {g : List UInt8} {c : CompiledV}

theorem cmp_rest {rest : List UInt8} (hp : programR.run g = some (c, rest)) (h : rest ≠ []) : compiledOf g = none := by
  unfold compiledOf
  rw [hp]
  cases rest with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

theorem cmp_cnt (hp : programR.run g = some (c, []))
    (h : ¬(c.ops.length ≠ 0 ∧ c.ops.length &&& (c.ops.length - 1) = 0 ∧ c.ops.length ≤ 2 ^ 30)) :
    compiledOf g = none := by
  unfold compiledOf
  rw [hp]
  exact ite_eq_right_of_eq_false _ _ (eq_false h)

theorem cmp_ok (hp : programR.run g = some (c, []))
    (h : c.ops.length ≠ 0 ∧ c.ops.length &&& (c.ops.length - 1) = 0 ∧ c.ops.length ≤ 2 ^ 30) :
    compiledOf g = some c := by
  unfold compiledOf
  rw [hp]
  exact ite_eq_left_of_eq_true _ _ (eq_true h)

theorem ans_guest {M : Ms} {m : MachineData} (h : compiledOf (guestOf m) = none) : ans M m = .error .guest := by
  unfold ans fvModel
  rw [h]

end

end

end X86.Pilot.FvPHd
