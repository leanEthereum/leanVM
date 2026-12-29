module

public import NativeRustcVm.Whir.Model
public import Batteries.Data.Array.Lemmas
public import NativeRustcVm.Top.Phases
public import NativeRustcVm.Rodata
public import NativeVm.Math.Whir.Roots
public import NativeRustcVm.Transcript.Merkle

/-!
# `whir_levels`' model, level by level (arch-independent)

The ladder of the window (`ladderW`, `ladder_eq`): inside it (`Whir.Admissible μ r`),
`Whir.ladder μ r` has `nOf μ` levels, level `i` folding `foldAt i` variables at rate `r + 3 i`
with `qAt μ r i` queries, checked on the window by `decide +kernel`. Before level `k` the state
holds `alphasAt k` challenges and `k` glue records. `foldRounds` appends its plain challenges
and keeps the roots; `nextLevelM` keeps the challenges, installs one glue record and reads one root.
`whirLevels` from level `k` after its fold rounds
(`run_none`, `run_final`, `run_next`). The same facts as the AArch64 proof's
(`NativeRustcVmArm.Layout.Ladder.Table`, `NativeRustcVmArm.Whir.WhirLevels.Model`), restated here
so that the x86-64 proofs import no AArch64 module.
-/

namespace NativeRustcVmX64.Whir.Levels

open NativeVm.Model LeanVM.Parameters NativeRustcVm.Whir NativeVm.Math NativeRustcVm

@[expose] public section

/-- The level count of a `μ`-variable stack. -/
def nOf (μ : Nat) : Nat := if μ < 20 then 3 else if μ < 24 then 4 else if μ < 28 then 5 else if μ < 32 then 6 else 7

/-- `QUERY_TABLE`'s `i`th query count of the entry `(r - 1, μ - 16)`. -/
def qAt (μ r i : Nat) : Nat :=
  Data.queryTable.flatten.flatten.getD (119 * (r - 1) + 7 * (μ - 16) + i) 0

/-- Level `i`'s fold. -/
def foldAt (i : Nat) : Nat := if i = 0 then 6 else 4

/-- The ladder of the window. -/
def ladderW (μ r : Nat) : List Whir.Level :=
  (List.range (nOf μ)).map fun i ↦ ⟨foldAt i, r + 3 * i, qAt μ r i⟩

/-- Level `k` of the ladder `ladderW μ r`. -/
abbrev lvl (μ r k : Nat) : Whir.Level := ⟨foldAt k, r + 3 * k, qAt μ r k⟩

/-- The `α`s before level `k` of a ladder: `6` for level `1`, `4` for each later one. -/
def alphasAt (k : Nat) : Nat := if k = 0 then 0 else 4 * k + 2

/-- A result of a step satisfies `P`. -/
def Yields {α : Type} (P : α → Prop) (m : VM α) : Prop :=
  ∀ s y s', m.run s = some (y, s') → P y

end

public section

theorem ladder_table : ∀ μ < 33, ∀ r < 5, Whir.Admissible μ r →
    Whir.ladder μ r = some (ladderW μ r) := by
  decide +kernel

theorem queries_le : ∀ j < 476, Data.queryTable.flatten.flatten.getD j 0 ≤ queryCap := by
  decide +kernel

theorem length_table : Data.queryTable.flatten.flatten.length = 476 := by decide +kernel

theorem admissible_iff {μ r : Nat} : Whir.Admissible μ r ↔ 16 ≤ μ ∧ μ ≤ 32 ∧ 1 ≤ r ∧ r ≤ 4 :=
  Iff.rfl

theorem ladder_eq {μ r : Nat} (h : Whir.Admissible μ r) :
    Whir.ladder μ r = some (ladderW μ r) := by
  have := admissible_iff.mp h
  exact ladder_table μ (by omega) r (by omega) h

theorem ladder_none {μ r : Nat} (h : ¬Whir.Admissible μ r) : Whir.ladder μ r = none := by
  simp [Whir.ladder, h]

theorem qAt_le (μ r i : Nat) : qAt μ r i ≤ queryCap := by
  unfold qAt
  rcases Nat.lt_or_ge (119 * (r - 1) + 7 * (μ - 16) + i) 476 with h | h
  · exact queries_le _ h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_table]; exact h)]
    simp

theorem nOf_le (μ : Nat) : 3 ≤ nOf μ ∧ nOf μ ≤ 7 := by
  unfold nOf; split_ifs <;> omega

theorem length_ladderW (μ r : Nat) : (ladderW μ r).length = nOf μ := by
  simp [ladderW]

theorem ladderW_getElem {μ r i : Nat} (h : i < (ladderW μ r).length) :
    (ladderW μ r)[i] = lvl μ r i := by
  simp [ladderW]

theorem drop_cons {α : Type} {l : List α} {k : Nat} (h : k < l.length) :
    l.drop k = l[k] :: l.drop (k + 1) :=
  List.drop_eq_getElem_cons h

theorem alphasAt_succ (k : Nat) : alphasAt k + foldAt k = alphasAt (k + 1) := by
  unfold alphasAt foldAt; split_ifs <;> omega

/-- The variables left at the final level `nOf μ - 1`, after its fold rounds: at most `5`. -/
theorem mu_final {μ : Nat} (h16 : 16 ≤ μ) (h : μ ≤ 32) : μ - alphasAt (nOf μ) ≤ 5 := by
  have h3 := (nOf_le μ).1
  unfold alphasAt
  simp only [show ¬nOf μ = 0 by omega, ↓reduceIte]
  unfold nOf
  split_ifs <;> omega

/-- The ladder never folds more variables than the current message has. -/
theorem alphas_le {μ k : Nat} (h16 : 16 ≤ μ) (h : μ ≤ 32) (hk : k + 1 ≤ nOf μ) :
    alphasAt (k + 1) ≤ μ := by
  unfold alphasAt nOf at *
  split_ifs at * <;> omega

theorem Yields.bind {α β : Type} {P : β → Prop} {m : VM α} {f : α → VM β}
    (hf : ∀ a, Yields P (f a)) : Yields P (m >>= f) := by
  intro s y s' h
  simp only [StateT.run_bind, Option.bind_eq_bind] at h
  cases hr : m.run s with
  | none => rw [hr] at h; cases h
  | some p => rw [hr, Option.bind_some] at h; exact hf p.1 _ _ _ h

theorem Yields.pure {α : Type} {P : α → Prop} {a : α} (h : P a) : Yields P (pure a : VM α) := by
  intro s y s' hr
  cases hr
  exact h

/-! ## Fold rounds -/

/-- Plain sumcheck appends exactly this level's challenges and leaves its roots and glue alone. -/
theorem foldRounds_facts {n : Nat} {w w' : WhirStateW} {xs : Array EW} {s s' : TState}
    (h : (foldRounds n w).run s = some ((w', xs), s')) :
    w'.alphas.size = w.alphas.size + n ∧ w'.glued = w.glued ∧ s'.roots = s.roots ∧
      xs = w'.alphas.extract w.alphas.size w'.alphas.size := by
  have hr := (NativeVm.Math.Whir.foldRounds_roots n w).keeps s _ s' h
  simp only [foldRounds, StateT.run_bind, Option.bind_eq_bind] at h
  cases hp : (sumcheckPlain w.claim 3 n).run s with
  | none => simp [hp] at h
  | some p =>
    obtain ⟨⟨ys, claim⟩, t⟩ := p
    have hs := (NativeRustcVm.Top.sumcheck_size w.claim 3 (Array.replicate n none)).gives _ _ _ hp
    simp only [Array.size_replicate] at hs
    rw [hp, Option.bind_some] at h
    cases h
    refine ⟨by simp [hs], rfl, hr, ?_⟩
    rw [Array.extract_append_of_size_left_le_start (le_refl _)]
    simp

/-! ## The next level -/

/-- `next_level` after its commitment keeps the roots. -/
theorem nextLevel_tail_keeps (index : Nat) (level : Whir.Level) (mu : Nat) (w : WhirStateW)
    (rounds : Array EW) (depth : Nat) :
    KeepsRoots (do
      let oodPoint ← sampleChallenges mu
      let oodValue ← readScalar
      grind Whir.queryGrindingBits
      let queries ← sampleQueries depth level.queries
      let lam ← sampleChallenge
      let rows ← queryOpenings index queries
      let words ← liftOpt (queries.mapM rows.leaf)
      pure (glueLevel w lam oodPoint oodValue queries (batchedOf index rounds words lam)) : VM WhirStateW) :=
  (KeepsRoots.sampleChallenges _).bind fun _ ↦ KeepsRoots.readScalar.bind fun _ ↦
    (KeepsRoots.grind _).bind fun _ ↦ (NativeVm.Math.Whir.sampleQueries_keepsRoots _ _).bind fun _ ↦
    KeepsRoots.sampleChallenge.bind fun _ ↦ (NativeVm.Math.Whir.queryOpenings_keeps _ _).bind fun _ ↦
    (KeepsRoots.liftOpt _).bind fun _ ↦ KeepsRoots.pure _

theorem nextLevelM_roots (index : Nat) (level next : Whir.Level) (mu : Nat) (w : WhirStateW)
    (rounds : Array EW) : GrowsRoots 1 (nextLevelM index level next mu w rounds) := by
  unfold nextLevelM
  dsimp only [levelShape]
  refine (GrowsRoots.bind (b := 0) (readCommitment_roots _ _ _) fun _ ↦ KeepsRoots.grows ?_).mono
    (by omega)
  exact nextLevel_tail_keeps _ _ _ _ _ _

theorem nextLevelM_yields (index : Nat) (level next : Whir.Level) (mu : Nat) (w : WhirStateW)
    (rounds : Array EW) :
    Yields (fun w' : WhirStateW ↦ w'.alphas = w.alphas ∧ w'.glued.size = w.glued.size + 1 ∧
      ((∀ g ∈ w.glued, g.foldStart ≤ w.alphas.size) →
        ∀ g ∈ w'.glued, g.foldStart ≤ w'.alphas.size))
      (nextLevelM index level next mu w rounds) := by
  unfold nextLevelM
  dsimp only [levelShape]
  refine Yields.bind fun _ ↦ Yields.bind fun _ ↦ Yields.bind fun _ ↦ Yields.bind fun _ ↦
    Yields.bind fun _ ↦ Yields.bind fun _ ↦ Yields.bind fun _ ↦ Yields.bind fun _ ↦
    Yields.pure ⟨rfl, by simp [glueLevel], ?_⟩
  intro h g hg
  simp only [glueLevel, Array.mem_push] at hg
  rcases hg with hg | rfl
  · exact h g hg
  · exact le_rfl

/-- One new glue slot shares the suffix beginning at the current challenge count. -/
theorem nextLevelM_facts {index : Nat} {level next : Whir.Level} {mu : Nat} {w w' : WhirStateW}
    {rounds : Array EW} {s s' : TState}
    (h : (nextLevelM index level next mu w rounds).run s = some (w', s')) :
    w'.alphas = w.alphas ∧ w'.glued.size = w.glued.size + 1 ∧
      s'.roots.size ≤ s.roots.size + 1 ∧ ((∀ g ∈ w.glued, g.foldStart ≤ w.alphas.size) →
        ∀ g ∈ w'.glued, g.foldStart ≤ w'.alphas.size) := by
  obtain ⟨ha, hg, hf⟩ := nextLevelM_yields index level next mu w rounds s w' s' h
  exact ⟨ha, hg, (nextLevelM_roots index level next mu w rounds).grows s w' s' h, hf⟩

/-- `next_level` gets the next level as its fold and rate exponent. -/
theorem nextLevelM_next (index : Nat) (level next : Whir.Level) (mu : Nat) (w : WhirStateW)
    (rounds : Array EW) :
    nextLevelM index level ⟨next.fold, next.logInvRate, 0⟩ mu w rounds =
      nextLevelM index level next mu w rounds := rfl

/-! ## The roots' widths -/

/-- A step after which every root is at most `n` words wide when every root before it was. -/
structure KeepsNarrow {α : Type} (n : Nat) (m : VM α) : Prop where
  narrow : ∀ t x t', m.run t = some (x, t') → (∀ r ∈ t.roots, r.width ≤ n) →
    ∀ r ∈ t'.roots, r.width ≤ n

theorem narrow_of_keeps {α : Type} {m : VM α} (h : KeepsRoots m) (n : Nat) : KeepsNarrow n m :=
  ⟨fun t x t' hr hn ↦ by rw [h.keeps t x t' hr]; exact hn⟩

theorem KeepsNarrow.bind {α β : Type} {n : Nat} {m : VM α} {f : α → VM β} (hm : KeepsNarrow n m)
    (hf : ∀ x, KeepsNarrow n (f x)) : KeepsNarrow n (m >>= f) := by
  refine ⟨fun t x t' h hn ↦ ?_⟩
  simp only [StateT.run_bind, Option.bind_eq_bind] at h
  cases hr : m.run t with
  | none => rw [hr] at h; cases h
  | some p =>
    rw [hr, Option.bind_some] at h
    exact (hf p.1).narrow _ _ _ h (hm.narrow t p.1 p.2 hr hn)

/-- A commitment at most `n` words wide. -/
theorem readCommitment_narrow {height width row n : Nat} (hw : width ≤ n) :
    KeepsNarrow n (readCommitment height width row) := by
  unfold readCommitment
  refine (narrow_of_keeps KeepsRoots.readDigest n).bind fun _ ↦ ⟨fun t x t' h hn ↦ ?_⟩
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  intro r hr
  simp only [Array.mem_push] at hr
  rcases hr with hr | rfl
  · exact hn r hr
  · exact hw

/-- `next_level` reads a commitment whose row fits in the opening buffer. -/
theorem nextLevelM_narrow (index : Nat) (level next : Whir.Level) (mu : Nat) (w : WhirStateW)
    (rounds : Array EW) {n : Nat} (hn : 3 * 2 ^ next.fold ≤ n) :
    KeepsNarrow n (nextLevelM index level next mu w rounds) := by
  unfold nextLevelM
  dsimp only [levelShape]
  exact (readCommitment_narrow hn).bind fun _ ↦ narrow_of_keeps (nextLevel_tail_keeps _ _ _ _ _ _) n

/-- Every non-first commitment has 16 cubic field elements per row. -/
theorem foldAt_succ_narrow (k : Nat) : 3 * 2 ^ foldAt (k + 1) ≤ NativeRustcVm.Transcript.maxLeafWords := by
  simp [foldAt, NativeRustcVm.Transcript.maxLeafWords]

/-! ## The levels from `k` -/

variable {logN laneFolds index : Nat} {basis : BasisW} {level : Whir.Level} {s s' : TState}
  {w w' : WhirStateW} {rs : Array EW}

/-- Rejected fold rounds reject. -/
theorem run_none {rest : List Whir.Level} (h : (foldRounds level.fold w).run s = none) :
    (whirLevels logN laneFolds basis index (level :: rest) w).run s = none := by
  cases rest with
  | nil => rw [whirLevels_single, StateT.run_bind, h]; rfl
  | cons next rest => rw [whirLevels_cons_cons, StateT.run_bind, h]; rfl

/-- **The last level** after its fold rounds. -/
theorem run_final (h : (foldRounds level.fold w).run s = some ((w', rs), s')) :
    (whirLevels logN laneFolds basis index [level] w).run s =
      (finalLevelM index level (logN - w'.alphas.size) laneFolds basis w' rs).run s' := by
  rw [whirLevels_single, StateT.run_bind, h]; rfl

/-- **A level before the last** after its fold rounds. -/
theorem run_next {next : Whir.Level} {rest : List Whir.Level}
    (h : (foldRounds level.fold w).run s = some ((w', rs), s')) :
    (whirLevels logN laneFolds basis index (level :: next :: rest) w).run s =
      ((nextLevelM index level next (logN - w'.alphas.size) w' rs).run s').bind fun p ↦
        (whirLevels logN laneFolds basis (index + 1) (next :: rest) p.1).run p.2 := by
  rw [whirLevels_cons_cons, StateT.run_bind, h]
  rfl

end

end NativeRustcVmX64.Whir.Levels
