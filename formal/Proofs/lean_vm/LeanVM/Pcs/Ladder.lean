module

public import Spec.Schemes.LeanPcsVerifier

/-!
# The levels of a valid shape

Facts about `LeanPcs.ladder` that the proofs of leanPCS share, checked once for the 68 valid shapes
by the kernel (`ladder_facts`).
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters

/-- **What the levels of a valid shape satisfy.** -/
structure LadderFacts (shape : Shape) (levels : List Level) : Prop where
  /-- There are three to seven levels. -/
  three_le_length : 3 ≤ levels.length
  length_le : levels.length ≤ 7
  /-- The pairs `(ℓ_i, ν_i)` are leanVM's ladder shape. -/
  shape_eq : levels.map (fun level ↦ (level.whir.fold, level.whir.logInvRate)) =
    Whir.ladderShape shape.n shape.logInvRate
  /-- Every level folds `4` to `6` variables, queries `1` to `292` positions and grinds at most
  `16` bits before a fold challenge. -/
  level_bounds : ∀ level ∈ levels, 4 ≤ level.whir.fold ∧ level.whir.fold ≤ 6 ∧
    1 ≤ level.whir.queries ∧ level.whir.queries ≤ 292 ∧ level.foldGrindingBits ≤ 16
  /-- The first level has the shape's rate and folds the `2^6` lanes. -/
  first : ∀ level ∈ levels.head?, level.whir.logInvRate = shape.logInvRate ∧
    level.whir.fold = Whir.initialFold
  /-- The later levels fold four variables. -/
  rest : ∀ level ∈ levels.tail, level.whir.fold = 4
  /-- The folds leave `2` to `5` variables. -/
  sum_fold : (levels.map (·.whir.fold)).sum + 2 ≤ shape.n ∧
    shape.n ≤ (levels.map (·.whir.fold)).sum + 5

instance (shape : Shape) (levels : List Level) : Decidable (LadderFacts shape levels) :=
  decidable_of_iff (3 ≤ levels.length ∧ levels.length ≤ 7 ∧
    levels.map (fun level ↦ (level.whir.fold, level.whir.logInvRate)) =
      Whir.ladderShape shape.n shape.logInvRate ∧
    (∀ level ∈ levels, 4 ≤ level.whir.fold ∧ level.whir.fold ≤ 6 ∧
      1 ≤ level.whir.queries ∧ level.whir.queries ≤ 292 ∧ level.foldGrindingBits ≤ 16) ∧
    (∀ level ∈ levels.head?, level.whir.logInvRate = shape.logInvRate ∧
      level.whir.fold = Whir.initialFold) ∧
    (∀ level ∈ levels.tail, level.whir.fold = 4) ∧
    ((levels.map (·.whir.fold)).sum + 2 ≤ shape.n ∧
      shape.n ≤ (levels.map (·.whir.fold)).sum + 5))
    ⟨fun ⟨a, b, c, d, e, f, g⟩ ↦ ⟨a, b, c, d, e, f, g⟩,
      fun ⟨a, b, c, d, e, f, g⟩ ↦ ⟨a, b, c, d, e, f, g⟩⟩

/-- Whether the ladder of the shape `(n, logInvRate)` is `some` levels with `LadderFacts`. -/
def checkShape (n logInvRate : Nat) : Bool :=
  match ladder n logInvRate with
  | some levels => decide (LadderFacts ⟨n, logInvRate⟩ levels)
  | none => false

theorem checkShape_all :
    (List.range' 16 17).all (fun n ↦ (List.range' 1 4).all (checkShape n)) = true := by
  decide +kernel

/-- **The ladder of a valid shape is `some levels`, and `levels` satisfies `LadderFacts`.** -/
theorem ladder_facts {shape : Shape} (h : shape.Valid) :
    ∃ levels, ladder shape.n shape.logInvRate = some levels ∧ LadderFacts shape levels := by
  obtain ⟨n, r⟩ := shape
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4
  unfold minVariables at h1
  unfold maxVariables at h2
  have hc := List.all_eq_true.1 checkShape_all n (List.mem_range'_1.2 (by omega))
  have hc := List.all_eq_true.1 hc r (List.mem_range'_1.2 (by omega))
  unfold checkShape at hc
  split at hc
  · rename_i levels hl
    exact ⟨levels, hl, of_decide_eq_true hc⟩
  · exact absurd hc (by simp)

/-- The ladder of a valid shape is not `none`. -/
theorem ladder_ne_none {shape : Shape} (h : shape.Valid) :
    ladder shape.n shape.logInvRate ≠ none := by
  obtain ⟨levels, hl, -⟩ := ladder_facts h
  simp [hl]

/-- A shape with levels is valid. -/
theorem valid_of_ladder {n logInvRate : Nat} {levels : List Level}
    (h : ladder n logInvRate = some levels) : Shape.Valid ⟨n, logInvRate⟩ := by
  unfold ladder at h
  split at h
  · assumption
  · exact absurd h (by simp)

/-- Every level of a valid shape folds at least one variable. -/
theorem fold_pos {shape : Shape} (h : shape.Valid) {levels : List Level}
    (hl : ladder shape.n shape.logInvRate = some levels) (level : Level) (hm : level ∈ levels) :
    1 ≤ level.whir.fold := by
  obtain ⟨levels', hl', hf⟩ := ladder_facts h
  obtain rfl := Option.some.inj (hl.symm.trans hl')
  have := (hf.level_bounds level hm).1
  omega

/-- `K.ofBits` is injective below `2^64`: distinct leaf indices of a domain of at most `2^64`
points are distinct domain points. -/
theorem K_ofBits_inj {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : K.ofBits x = K.ofBits y) :
    x = y := by
  have := congrArg (fun k : K ↦ k.lane.toNat) h
  simpa [K.ofBits, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using this

end LeanPcs
