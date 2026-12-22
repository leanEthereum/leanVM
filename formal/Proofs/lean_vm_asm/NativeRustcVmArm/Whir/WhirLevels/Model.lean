module

public import NativeRustcVm.Whir.Model
public import NativeRustcVmArm.Layout.Ladder.Table
public import NativeVm.Math.Whir.Roots
public import NativeRustcVm.Transcript.Merkle
public import NativeRustcVm.Top.Phases

/-!
# `whir_levels`' model, level by level

The ladder of the window (`ladderW`): level `k` folds `foldAt k`, so before level `k` the state
holds `alphasAt k` `α`s and `k` glued slots, and at most `6` levels. A run's results:
`foldRounds` adds its `n` `α`s and keeps the glued claims and the roots (`foldRounds_facts`),
`nextLevelM` keeps the `α`s, appends one glued slot and reads one root (`nextLevelM_facts`). `whirLevels`
from level `k` after its fold rounds (`run_none`, `run_final`, `run_next`).
-/

namespace NativeRustcVmArm.Whir.WhirLevels

open NativeVm.Model LeanVM.Parameters NativeRustcVm.Whir NativeVm.Math
open NativeRustcVmArm.Layout.Ladder

@[expose] public section

/-- The `α`s before level `k` of a ladder: `6` for level `0`, `4` for each later one. -/
def alphasAt (k : Nat) : Nat := if k = 0 then 0 else 4 * k + 2

/-- A result of a step satisfies `P`. -/
def Yields {α : Type} (P : α → Prop) (m : VM α) : Prop :=
  ∀ s y s', m.run s = some (y, s') → P y

end

public section

theorem alphasAt_succ (k : Nat) : alphasAt k + foldAt k = alphasAt (k + 1) := by
  unfold alphasAt foldAt; split_ifs <;> omega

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

/-! ## The ladder -/

theorem ladderW_getElem {μ r i : Nat} (h : i < (ladderW μ r).length) :
    (ladderW μ r)[i] = ⟨foldAt i, r + 3 * i, qAt μ r i⟩ := by
  simp [ladderW]

theorem drop_cons {α : Type} {l : List α} {k : Nat} (h : k < l.length) :
    l.drop k = l[k] :: l.drop (k + 1) :=
  List.drop_eq_getElem_cons h

/-- The variables left at the final level `nOf μ - 1`, after its fold rounds: at most `5`. -/
theorem mu_final {μ : Nat} (h16 : 16 ≤ μ) (h : μ ≤ 30) : μ - alphasAt (nOf μ) ≤ 5 := by
  have h3 := (nOf_le μ).1
  unfold alphasAt
  simp only [show ¬nOf μ = 0 by omega, ↓reduceIte]
  unfold nOf
  split_ifs <;> omega

/-- Every rung's consumed challenges fit the stack's log-size. -/
theorem alphasAt_le {μ k : Nat} (h16 : 16 ≤ μ) (hk : k + 1 ≤ nOf μ) :
    alphasAt (k + 1) ≤ μ := by
  simp only [alphasAt, Nat.succ_ne_zero, ↓reduceIte]
  unfold nOf at hk
  split_ifs at hk <;> omega

private theorem queries_le_cap : ∀ j < 360,
    NativeRustcVm.Data.queryTable.flatten.flatten.getD j 0 ≤ queryCap := by
  decide +kernel

theorem qAt_le_cap (μ r k : Nat) : qAt μ r k ≤ queryCap := by
  unfold qAt
  rcases Nat.lt_or_ge (90 * (r - 1) + 6 * (μ - 16) + k) 360 with h | h
  · exact queries_le_cap _ h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_table]; exact h)]
    simp

/-! ## Fold rounds -/

/-- The fold call appends precisely the new challenges. Later calls take that suffix. -/
theorem foldRounds_facts {n : Nat} {w w' : WhirStateW} {rs : Array EW} {s s' : TState}
    (h : (foldRounds n w).run s = some ((w', rs), s')) :
    w'.alphas.size = w.alphas.size + n ∧ w'.glued = w.glued ∧ s'.roots = s.roots ∧
      w'.alphas.extract w.alphas.size w'.alphas.size = rs := by
  have hr := (NativeVm.Math.Whir.foldRounds_roots n w).keeps s _ s' h
  simp only [foldRounds, StateT.run_bind, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨xs, claim⟩, hsc, hout⟩ := h
  have hxs : xs.1.size = n := by
    have hs := (NativeRustcVm.Top.sumcheck_size w.claim 3 (Array.replicate n none)).gives s xs claim hsc
    simpa using hs
  change some (({w with claim := xs.2, alphas := w.alphas ++ xs.1}, xs.1), claim) = _ at hout
  cases hout
  refine ⟨by simp [hxs], rfl, hr, ?_⟩
  rw [Array.size_append, Array.extract_append_right]
  simp

/-! ## The next level -/

/-- `next_level` after its commitment keeps the roots. -/
theorem nextLevel_tail_keeps (index : Nat) (level : Whir.Level) (mu : Nat) (w : WhirStateW)
    (rounds : Array EW) :
    KeepsRoots (do
      let oodPoint ← sampleChallenges mu
      let oodValue ← readScalar
      grind Whir.queryGrindingBits
      let queries ← sampleQueries (mu + level.logInvRate) level.queries
      let lam ← sampleChallenge
      let rows ← queryOpenings index queries
      let words ← liftOpt (queries.mapM rows.leaf)
      pure (glueLevel w lam oodPoint oodValue queries (batchedOf index rounds words lam)) :
        VM WhirStateW) :=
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
  exact nextLevel_tail_keeps _ _ _ _ _

theorem nextLevelM_yields (index : Nat) (level next : Whir.Level) (mu : Nat) (w : WhirStateW)
    (rounds : Array EW) :
    Yields (fun w' : WhirStateW ↦ w'.alphas = w.alphas ∧ w'.glued.size = w.glued.size + 1 ∧
      ((∀ g ∈ w.glued, g.foldStart ≤ w.alphas.size) →
        (∀ g ∈ w'.glued, g.foldStart ≤ w'.alphas.size)))
      (nextLevelM index level next mu w rounds) := by
  unfold nextLevelM
  dsimp only [levelShape]
  refine Yields.bind fun _ ↦ Yields.bind fun _ ↦ Yields.bind fun _ ↦ Yields.bind fun _ ↦
    Yields.bind fun _ ↦ Yields.bind fun _ ↦ Yields.bind fun _ ↦ Yields.bind fun _ ↦
    Yields.pure ?_
  refine ⟨rfl, by simp [glueLevel], fun h g hg ↦ ?_⟩
  simp only [glueLevel, Array.mem_push] at hg
  rcases hg with hg | rfl
  · exact h g hg
  · exact le_rfl

/-- The next level keeps the `α`s, appends one glued slot and reads at most one root. -/
theorem nextLevelM_facts {index : Nat} {level next : Whir.Level} {mu : Nat} {w w' : WhirStateW}
    {rounds : Array EW} {s s' : TState}
    (h : (nextLevelM index level next mu w rounds).run s = some (w', s')) :
    w'.alphas = w.alphas ∧ w'.glued.size = w.glued.size + 1 ∧
      s'.roots.size ≤ s.roots.size + 1 ∧
      ((∀ g ∈ w.glued, g.foldStart ≤ w.alphas.size) →
        ∀ g ∈ w'.glued, g.foldStart ≤ w'.alphas.size) := by
  obtain ⟨ha, hg, hs⟩ := nextLevelM_yields index level next mu w rounds s w' s' h
  exact ⟨ha, hg, (nextLevelM_roots index level next mu w rounds).grows s w' s' h, hs⟩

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
  simp at h
  obtain ⟨-, rfl⟩ := h
  intro r hr
  simp only [Array.mem_push] at hr
  rcases hr with hr | rfl
  · exact hn r hr
  · exact hw

/-- The next commitment is `3 · 2^fold` words wide for the next level's fold. -/
theorem nextLevelM_narrow (index : Nat) (level next : Whir.Level) (mu : Nat) (w : WhirStateW)
    (rounds : Array EW) {n : Nat} (hn : 3 * 2 ^ next.fold ≤ n) :
    KeepsNarrow n (nextLevelM index level next mu w rounds) := by
  unfold nextLevelM
  dsimp only [levelShape]
  exact (readCommitment_narrow hn).bind fun _ ↦ narrow_of_keeps (nextLevel_tail_keeps _ _ _ _ _) n

/-- A non-first level's fold is `4`, so its commitment is `48` words wide. -/
theorem foldAt_succ_narrow (k : Nat) :
    3 * 2 ^ foldAt (k + 1) ≤ NativeRustcVm.Transcript.maxLeafWords := by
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

end NativeRustcVmArm.Whir.WhirLevels
