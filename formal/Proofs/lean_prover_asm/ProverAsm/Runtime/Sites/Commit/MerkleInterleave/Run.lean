module

public import ProverAsm.Runtime.Sites.Commit.MerkleInterleave.Step

/-!
# Any run of the absorbs' steps

`Run x B0 C B φ`: the invariant (`Inv`), with the blocks begun before the dispatch (`B0`) and the
steps each task has taken in it (`C`): a block not begun still stands at its first step (`fresh`),
a task past the tree's blocks has nothing to do (`outside`), the begun blocks are the earlier ones and
those whose task has stepped twice (`bdef`: the claim, then the block's leaves; a block not begun is
claimed after one step, `freshPc`), and a task that holds a group of stage `s` has taken `2 + 2s` steps
(`3 + 2s` once climbed).

Every step of every task keeps it (`Run.step`), so does every sequence of steps (`Run.steps`), and a
sequence in which each task takes no step or at least `130` leaves no task holding a group
(`Run.quiescent`): the builder is then fixed by the blocks begun (`Run.builder_unique`), whatever the
order of the steps (`runLabels_perm`).
-/

namespace ProverAsm.Runtime

open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder LeanVM.Parameters LeanVM.Semantics
  LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

@[expose] public section

namespace Ctx

variable (cx : Ctx)

/-- The tree's blocks. -/
def G0 : Nat := 2 ^ (cx.sh.h - cx.sh.b)

/-- Each block's task at its first step; no task past the blocks. -/
def initPcs : Nat → AbsorbPc :=
  fun t ↦ if t < cx.G0 then .start (t * 2 ^ cx.sh.b) (cx.rows t) else .done

/-- A block's task not begun after `k` steps: at its first step, or claimed after one. -/
def freshPc (k t : Nat) : AbsorbPc :=
  if k = 0 then .start (t * 2 ^ cx.sh.b) (cx.rows t) else .claimed (t * 2 ^ cx.sh.b) (cx.rows t)

/-- **Any run of the absorbs' steps**: see the module docstring. -/
structure Run (x : MerkleConf) (B0 : Nat → Bool) (C : Nat → Nat) (B : Nat → Bool) (φ : Nat → Nat → GS) :
    Prop where
  inv : cx.Inv x B φ (fun _ ↦ true)
  fresh : ∀ t, t < cx.G0 → B t = false → x.2 t = cx.freshPc (C t) t
  outside : ∀ t, cx.G0 ≤ t → x.2 t = .done
  bdef : ∀ t, B t = (B0 t || (decide (t < cx.G0) && decide (2 ≤ C t)))
  heldC : ∀ s g t, φ s g = .held t → B0 t = false ∧ C t = 2 + 2 * s
  climbedC : ∀ s g t, φ s g = .climbed t → B0 t = false ∧ C t = 3 + 2 * s

/-- The steps the tasks of `ℓ` take, in that order. -/
def runLabels (ℓ : List Nat) (x : MerkleConf) : MerkleConf := ℓ.foldl (fun x t ↦ cx.advStep t x) x

/-- One more step of task `t`. -/
def bump (C : Nat → Nat) (t : Nat) : Nat → Nat := fun t' ↦ if t' = t then C t' + 1 else C t'

variable {cx}

theorem advStep_done {x : MerkleConf} {t : Nat} (h : x.2 t = .done) : cx.advStep t x = x := by
  unfold advStep
  rw [h]
  refine Prod.ext rfl (funext fun t' ↦ ?_)
  simp only [upd]
  split
  · rename_i e; rw [e, h]; rfl
  · rfl

theorem advStep_start {x : MerkleConf} {t : Nat} (h : x.2 t = .start (t * 2 ^ cx.sh.b) (cx.rows t)) :
    cx.advStep t x = (x.1, upd x.2 t (.claimed (t * 2 ^ cx.sh.b) (cx.rows t))) := by
  unfold advStep; rw [h]; rfl

theorem advStep_claimed {x : MerkleConf} {t : Nat} (h : x.2 t = .claimed (t * 2 ^ cx.sh.b) (cx.rows t)) :
    cx.advStep t x = cx.beginStep t x := by
  unfold advStep beginStep; rw [h]

theorem freshPc_ne_done (k t : Nat) : cx.freshPc k t ≠ .done := by
  unfold freshPc; split <;> exact AbsorbPc.noConfusion

theorem advStep_other (x : MerkleConf) {t t' : Nat} (h : t' ≠ t) : (cx.advStep t x).2 t' = x.2 t' := by
  show upd x.2 t _ t' = _; simp [upd, h]

theorem Run.blocks_lt {x : MerkleConf} {B0 : Nat → Bool} {C : Nat → Nat} {B : Nat → Bool}
    {φ : Nat → Nat → GS} (hR : cx.Run x B0 C B φ) {t : Nat} (h : B t = true) : t < cx.G0 :=
  hR.inv.blocks t h

/-- A holder's place is not done. -/
theorem Run.holder_not_done {x : MerkleConf} {B0 : Nat → Bool} {C : Nat → Nat} {B : Nat → Bool}
    {φ : Nat → Nat → GS} (hR : cx.Run x B0 C B φ) {s g t : Nat} (h : (φ s g).Holds t) :
    x.2 t ≠ .done := by
  cases hφ : φ s g with
  | pend => rw [hφ] at h; exact h.elim
  | arr => rw [hφ] at h; exact h.elim
  | held t' =>
    rw [hφ] at h
    have ht : t' = t := h
    subst t'
    rw [hR.inv.held s g t hφ]; exact AbsorbPc.noConfusion
  | climbed t' =>
    rw [hφ] at h
    have ht : t' = t := h
    subst t'
    rw [hR.inv.climbed s g t hφ]; exact AbsorbPc.noConfusion

/-- **A step keeps the run's invariant**, from the step's invariant and how the holders change. -/
theorem Run.of_inv {x x' : MerkleConf} {B0 : Nat → Bool} {C : Nat → Nat} {B B' : Nat → Bool}
    {φ φ' : Nat → Nat → GS} (hR : cx.Run x B0 C B φ) {t : Nat}
    (hI : cx.Inv x' B' φ' (fun _ ↦ true))
    (hpc : ∀ t', t' ≠ t → x'.2 t' = x.2 t') (hB : ∀ t', t' ≠ t → B' t' = B t')
    (hBt : B' t = (B0 t || (decide (t < cx.G0) && decide (2 ≤ C t + 1))))
    (hfresh : t < cx.G0 → B' t = false → x'.2 t = cx.freshPc (C t + 1) t)
    (hout : cx.G0 ≤ t → x'.2 t = .done)
    (hheld : ∀ s g t', φ' s g = .held t' →
      (t' ≠ t ∧ φ s g = .held t') ∨ (t' = t ∧ B0 t = false ∧ C t + 1 = 2 + 2 * s))
    (hclimbed : ∀ s g t', φ' s g = .climbed t' →
      (t' ≠ t ∧ φ s g = .climbed t') ∨ (t' = t ∧ B0 t = false ∧ C t + 1 = 3 + 2 * s)) :
    cx.Run x' B0 (bump C t) B' φ' where
  inv := hI
  fresh := fun t' h1 h2 ↦ by
    by_cases ht : t' = t
    · subst t'; simp only [bump, ite_true]; exact hfresh h1 h2
    · simp only [bump, ite_eq_right ht]; rw [hpc t' ht]
      exact hR.fresh t' h1 (by rw [← hB t' ht]; exact h2)
  outside := fun t' h ↦ by
    by_cases ht : t' = t
    · subst t'; exact hout h
    · rw [hpc t' ht]; exact hR.outside t' h
  bdef := fun t' ↦ by
    by_cases ht : t' = t
    · subst t'; simp only [bump, ite_true]; exact hBt
    · simp only [bump, ite_eq_right ht]; rw [hB t' ht]; exact hR.bdef t'
  heldC := fun s g t' h ↦ by
    rcases hheld s g t' h with ⟨ht, h'⟩ | ⟨rfl, h1, h2⟩
    · simp only [bump, ite_eq_right ht]; exact hR.heldC s g t' h'
    · simp only [bump, ite_true]; exact ⟨h1, h2⟩
  climbedC := fun s g t' h ↦ by
    rcases hclimbed s g t' h with ⟨ht, h'⟩ | ⟨rfl, h1, h2⟩
    · simp only [bump, ite_eq_right ht]; exact hR.climbedC s g t' h'
    · simp only [bump, ite_true]; exact ⟨h1, h2⟩

/-- **Every step keeps the run's invariant.** -/
theorem Run.step {x : MerkleConf} {B0 : Nat → Bool} {C : Nat → Nat} {B : Nat → Bool}
    {φ : Nat → Nat → GS} (hR : cx.Run x B0 C B φ) (t : Nat) :
    ∃ B' φ', cx.Run (cx.advStep t x) B0 (bump C t) B' φ' := by
  have hbt := hR.bdef t
  by_cases hd : x.2 t = .done
  · -- Nothing to do: the configuration stays.
    rw [advStep_done hd]
    have hnh : ∀ s g, ¬ (φ s g).Holds t := fun s g h ↦ hR.holder_not_done h hd
    refine ⟨B, φ, hR.of_inv hR.inv (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_ (fun h ↦ ?_) (fun _ ↦ hd)
      (fun s g t' h ↦ .inl ⟨fun e ↦ hnh s g (by rw [h, e]; rfl), h⟩)
      (fun s g t' h ↦ .inl ⟨fun e ↦ hnh s g (by rw [h, e]; rfl), h⟩)⟩
    · rw [hbt]
      by_cases hl : t < cx.G0
      · cases hB : B t
        · exact absurd (hR.fresh t hl hB) (by rw [hd]; exact (freshPc_ne_done _ _).symm)
        · rw [hbt] at hB; simp only [decide_eq_true hl, Bool.true_and] at hB ⊢
          cases hb0 : B0 t
          · rw [hb0] at hB; simp at hB; simp; omega
          · rfl
      · simp [hl]
    · intro hB
      exact absurd (hR.fresh t h hB) (by rw [hd]; exact (freshPc_ne_done _ _).symm)
  · by_cases hB : B t = false
    · have hl : t < cx.G0 := Decidable.byContradiction fun h ↦ hd (hR.outside t (by omega))
      obtain ⟨hb00, hC1⟩ : B0 t = false ∧ C t ≤ 1 := by
        rw [hB] at hbt
        simp only [decide_eq_true hl, Bool.true_and] at hbt
        cases hb : B0 t
        · rw [hb] at hbt; simp at hbt; exact ⟨rfl, by omega⟩
        · rw [hb] at hbt; cases hbt
      have hnot : ∀ s g, ¬ (φ s g).Holds t := fun s g h ↦ by
        have := (hR.inv.task s g t h).1; rw [hB] at this; cases this
      have hfr := hR.fresh t hl hB
      by_cases hC0 : C t = 0
      · -- The claim: the task is claimed, nothing else changes.
        rw [hC0, freshPc, ite_eq_left rfl] at hfr
        rw [advStep_start hfr]
        refine ⟨B, φ, hR.of_inv (hR.inv.place hB _) (fun t' ht ↦ by simp [upd, ht]) (fun _ _ ↦ rfl)
          ?_ (fun _ _ ↦ ?_) (fun h ↦ absurd hl (by omega))
          (fun s g t' h ↦ .inl ⟨fun e ↦ hnot s g (by rw [h, e]; rfl), h⟩)
          (fun s g t' h ↦ .inl ⟨fun e ↦ hnot s g (by rw [h, e]; rfl), h⟩)⟩
        · rw [hB, hb00, hC0]; simp
        · simp [upd, freshPc]
      -- The block's leaves: its first step after the claim.
      rw [freshPc, ite_eq_right hC0] at hfr
      rw [advStep_claimed hfr]
      have hI := hR.inv.begin (β := t) rfl hB hl
      have hC2 : C t = 1 := by omega
      refine ⟨_, _, hR.of_inv hI (fun t' ht ↦ ?_) (fun t' ht ↦ ?_)
        ?_ (fun _ h ↦ by simp at h) (fun h ↦ absurd hl (by omega)) ?_ ?_⟩
      · show upd x.2 t _ t' = _; simp [upd, ht]
      · simp [ht]
      · simp [hl, hb00, hC2]
      · intro s g t' h
        by_cases h0 : s = 0 ∧ g = t
        · obtain ⟨e1, e2⟩ := h0; subst s g
          rw [setφ_same] at h
          have e : t = t' := GS.held.inj h
          subst t'
          exact .inr ⟨rfl, hb00, by omega⟩
        · rw [setφ_other _ h0] at h
          exact .inl ⟨fun e ↦ hnot s g (by rw [h, e]; rfl), h⟩
      · intro s g t' h
        by_cases h0 : s = 0 ∧ g = t
        · obtain ⟨e1, e2⟩ := h0; subst s g
          rw [setφ_same] at h; cases h
        · rw [setφ_other _ h0] at h
          exact .inl ⟨fun e ↦ hnot s g (by rw [h, e]; rfl), h⟩
    · -- A begun block's task holds a group.
      have hBt : B t = true := by cases h : B t <;> simp_all
      have hl := hR.blocks_lt hBt
      obtain ⟨s, g, hh⟩ := (hR.inv.done t rfl hBt).resolve_right hd
      have hnot : ∀ s' g', ¬ (s' = s ∧ g' = g) → ¬ (φ s' g').Holds t := by
        intro s' g' h hh'
        have := hR.inv.inj s g s' g' t hh hh'
        exact h ⟨this.1.symm, this.2.symm⟩
      have hBt' : (B0 t || (decide (t < cx.G0) && decide (2 ≤ C t + 1))) = true := by
        have h := hbt.symm.trans hBt
        simp only [decide_eq_true hl, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
        exact h.imp id fun h ↦ by omega
      cases hφ : φ s g with
      | pend => rw [hφ] at hh; exact hh.elim
      | arr => rw [hφ] at hh; exact hh.elim
      | held t' =>
        rw [hφ] at hh
        have ht'' : t' = t := hh
        subst t'
        have hc := hR.heldC s g t hφ
        refine ⟨B, _, hR.of_inv (hR.inv.climb hφ) (fun t' ht ↦ advStep_other x ht) (fun _ _ ↦ rfl)
          (by rw [hBt', hBt]) (fun _ h ↦ by rw [hBt] at h; cases h) (fun h ↦ absurd hl (by omega)) ?_ ?_⟩
        · intro s' g' t'' h
          by_cases h0 : s' = s ∧ g' = g
          · obtain ⟨e1, e2⟩ := h0; subst s' g'
            rw [setφ_same] at h; split at h <;> cases h
          · rw [setφ_other _ h0] at h
            exact .inl ⟨fun e ↦ hnot s' g' h0 (by rw [h, e]; rfl), h⟩
        · intro s' g' t'' h
          by_cases h0 : s' = s ∧ g' = g
          · obtain ⟨e1, e2⟩ := h0; subst s' g'
            rw [setφ_same] at h
            split at h
            · cases h
            · cases h; exact .inr ⟨rfl, hc.1, by rw [hc.2]; omega⟩
          · rw [setφ_other _ h0] at h
            exact .inl ⟨fun e ↦ hnot s' g' h0 (by rw [h, e]; rfl), h⟩
      | climbed t' =>
        rw [hφ] at hh
        have ht'' : t' = t := hh
        subst t'
        have hc := hR.climbedC s g t hφ
        refine ⟨B, _, hR.of_inv (hR.inv.arrive hφ) (fun t' ht ↦ advStep_other x ht) (fun _ _ ↦ rfl)
          (by rw [hBt', hBt]) (fun _ h ↦ by rw [hBt] at h; cases h) (fun h ↦ absurd hl (by omega)) ?_ ?_⟩
        · intro s' g' t'' h
          split at h
          · by_cases h1 : s' = s + 1 ∧ g' = g / cx.sh.R s
            · obtain ⟨e1, e2⟩ := h1; subst s' g'
              rw [setφ_same] at h; cases h
              exact .inr ⟨rfl, hc.1, by rw [hc.2]; omega⟩
            · rw [setφ_other _ h1] at h
              by_cases h0 : s' = s ∧ g' = g
              · obtain ⟨e1, e2⟩ := h0; subst s' g'; rw [setφ_same] at h; cases h
              · rw [setφ_other _ h0] at h
                exact .inl ⟨fun e ↦ hnot s' g' h0 (by rw [h, e]; rfl), h⟩
          · by_cases h0 : s' = s ∧ g' = g
            · obtain ⟨e1, e2⟩ := h0; subst s' g'; rw [setφ_same] at h; cases h
            · rw [setφ_other _ h0] at h
              exact .inl ⟨fun e ↦ hnot s' g' h0 (by rw [h, e]; rfl), h⟩
        · intro s' g' t'' h
          have h' : φ s' g' = .climbed t'' ∧ ¬ (s' = s ∧ g' = g) := by
            split at h
            · by_cases h1 : s' = s + 1 ∧ g' = g / cx.sh.R s
              · obtain ⟨e1, e2⟩ := h1; subst s' g'; rw [setφ_same] at h; cases h
              · rw [setφ_other _ h1] at h
                by_cases h0 : s' = s ∧ g' = g
                · obtain ⟨e1, e2⟩ := h0; subst s' g'; rw [setφ_same] at h; cases h
                · rw [setφ_other _ h0] at h; exact ⟨h, h0⟩
            · by_cases h0 : s' = s ∧ g' = g
              · obtain ⟨e1, e2⟩ := h0; subst s' g'; rw [setφ_same] at h; cases h
              · rw [setφ_other _ h0] at h; exact ⟨h, h0⟩
          exact .inl ⟨fun e ↦ hnot s' g' h'.2 (by rw [h'.1, e]; rfl), h'.1⟩

/-- **Every sequence of steps keeps the run's invariant**, each task's count grown by its steps. -/
theorem Run.steps : ∀ (ℓ : List Nat) {x : MerkleConf} {B0 : Nat → Bool} {C : Nat → Nat} {B : Nat → Bool}
    {φ : Nat → Nat → GS}, cx.Run x B0 C B φ →
      ∃ B' φ', cx.Run (cx.runLabels ℓ x) B0 (fun t ↦ C t + ℓ.count t) B' φ'
  | [], _, _, C, B, φ, hR => ⟨B, φ, by simpa [runLabels] using hR⟩
  | t :: ℓ, x, B0, C, B, φ, hR => by
    obtain ⟨B1, φ1, h1⟩ := hR.step t
    obtain ⟨B', φ', h'⟩ := Run.steps ℓ h1
    refine ⟨B', φ', ?_⟩
    have e : (fun t' ↦ bump C t t' + ℓ.count t') = fun t' ↦ C t' + (t :: ℓ).count t' := by
      funext t'
      simp only [bump, List.count_cons, beq_iff_eq]
      by_cases h : t' = t
      · subst h; simp; omega
      · simp [h, Ne.symm h]
    rw [← e]
    exact h'

/-- A run in which each task took no step or at least `130` leaves no holder. -/
theorem Run.quiescent {x : MerkleConf} {B0 : Nat → Bool} {C : Nat → Nat} {B : Nat → Bool}
    {φ : Nat → Nat → GS} (hR : cx.Run x B0 C B φ) (hC : ∀ t, C t = 0 ∨ 130 ≤ C t) :
    Quiescent φ := by
  intro s g t h
  have hs : cx.sh.IsStage s := (hR.inv.rng s g (GS.ne_pend_of_holds h)).1
  have h63 := Shape.IsStage.le hs
  cases hφ : φ s g with
  | pend => rw [hφ] at h; exact h
  | arr => rw [hφ] at h; exact h
  | held t' =>
    rw [hφ] at h
    have := (hR.heldC s g t' hφ).2
    rcases hC t' with h0 | h0 <;> omega
  | climbed t' =>
    rw [hφ] at h
    have := (hR.climbedC s g t' hφ).2
    rcases hC t' with h0 | h0 <;> omega

/-- **The builder of a run without holders is fixed** by the blocks begun before and the counts. -/
theorem Run.builder_unique {x y : MerkleConf} {B0 : Nat → Bool} {C : Nat → Nat} {B B' : Nat → Bool}
    {φ φ' : Nat → Nat → GS} (hx : cx.Run x B0 C B φ) (hy : cx.Run y B0 C B' φ')
    (hC : ∀ t, C t = 0 ∨ 130 ≤ C t) : x.1 = y.1 := by
  have hB : B = B' := funext fun t ↦ (hx.bdef t).trans (hy.bdef t).symm
  subst hB
  exact hx.inv.builder_eq hy.inv (hx.quiescent hC) (hy.quiescent hC)

/-- In a run in which each task took no step or at least `130`, a block not begun is at its first
step (not claimed). -/
theorem Run.fresh_start {x : MerkleConf} {B0 : Nat → Bool} {C : Nat → Nat} {B : Nat → Bool}
    {φ : Nat → Nat → GS} (hR : cx.Run x B0 C B φ) (hC : ∀ t, C t = 0 ∨ 130 ≤ C t) {t : Nat}
    (hl : t < cx.G0) (hB : B t = false) : x.2 t = .start (t * 2 ^ cx.sh.b) (cx.rows t) := by
  have hC0 : C t = 0 := by
    have hb := hR.bdef t
    rw [hB] at hb
    rcases hC t with h | h
    · exact h
    · simp [decide_eq_true hl, show 2 ≤ C t by omega] at hb
  rw [hR.fresh t hl hB, hC0]; rfl

/-- A run without holders, every block not begun at its first step (none claimed), starts another: its
begun blocks are the earlier ones. -/
theorem Run.restart {x : MerkleConf} {B0 : Nat → Bool} {C : Nat → Nat} {B : Nat → Bool}
    {φ : Nat → Nat → GS} (hR : cx.Run x B0 C B φ) (hq : Quiescent φ)
    (hs : ∀ t, t < cx.G0 → B t = false → x.2 t = .start (t * 2 ^ cx.sh.b) (cx.rows t)) :
    cx.Run x B (fun _ ↦ 0) B φ where
  inv := hR.inv
  fresh := hs
  outside := hR.outside
  bdef := fun t ↦ by simp
  heldC := fun s g t h ↦ absurd (show (φ s g).Holds t by rw [h]; rfl) (hq s g t)
  climbedC := fun s g t h ↦ absurd (show (φ s g).Holds t by rw [h]; rfl) (hq s g t)

/-- The state a dispatch starts from: a run with no step taken yet. -/
def Pre (x : MerkleConf) : Prop := ∃ B0 φ, cx.Run x B0 (fun _ ↦ 0) B0 φ

/-- **Without holders, each task's place is fixed by the blocks begun**: done once begun or past
the blocks, else at its first step. -/
theorem Run.pcs_eq {x : MerkleConf} {B0 : Nat → Bool} {C : Nat → Nat} {B : Nat → Bool}
    {φ : Nat → Nat → GS} (hR : cx.Run x B0 C B φ) (hC : ∀ t, C t = 0 ∨ 130 ≤ C t) (t : Nat) :
    x.2 t = if B t = true ∨ cx.G0 ≤ t then .done else .start (t * 2 ^ cx.sh.b) (cx.rows t) := by
  by_cases hB : B t = true
  · rw [ite_eq_left (.inl hB)]
    rcases hR.inv.done t rfl hB with ⟨s, g, hh⟩ | hd
    · exact absurd hh (hR.quiescent hC s g t)
    · exact hd
  · by_cases hl : cx.G0 ≤ t
    · rw [ite_eq_left (.inr hl)]; exact hR.outside t hl
    · rw [ite_eq_right (fun h ↦ h.elim hB hl)]
      exact hR.fresh_start hC (by omega) (by simpa using hB)

/-- **Any two orders of the same steps end in the same configuration**, builder and places, from a
dispatch's start, when each task takes no step or at least `130`. -/
theorem runLabels_perm_conf {x : MerkleConf} (hx : cx.Pre x) {ℓ ℓ' : List Nat} (hp : ℓ.Perm ℓ')
    (hc : ∀ t, ℓ.count t = 0 ∨ 130 ≤ ℓ.count t) : cx.runLabels ℓ x = cx.runLabels ℓ' x := by
  obtain ⟨B0, φ0, hR⟩ := hx
  obtain ⟨B1, φ1, h1⟩ := Run.steps ℓ hR
  obtain ⟨B2, φ2, h2⟩ := Run.steps ℓ' hR
  have e : (fun t ↦ 0 + ℓ'.count t) = fun t ↦ 0 + ℓ.count t := by
    funext t; rw [hp.count_eq]
  rw [e] at h2
  have hC : ∀ t, 0 + ℓ.count t = 0 ∨ 130 ≤ 0 + ℓ.count t := fun t ↦ by simpa using hc t
  have hB : B1 = B2 := funext fun t ↦ (h1.bdef t).trans (h2.bdef t).symm
  subst hB
  refine Prod.ext (h1.builder_unique h2 hC) (funext fun t ↦ ?_)
  rw [h1.pcs_eq hC, h2.pcs_eq hC]

/-- **Any two orders of the same steps end with the same builder**, from a dispatch's start, when
each task takes no step or at least `130`. -/
theorem runLabels_perm {x : MerkleConf} (hx : cx.Pre x) {ℓ ℓ' : List Nat} (hp : ℓ.Perm ℓ')
    (hc : ∀ t, ℓ.count t = 0 ∨ 130 ≤ ℓ.count t) : (cx.runLabels ℓ x).1 = (cx.runLabels ℓ' x).1 :=
  congrArg Prod.fst (runLabels_perm_conf hx hp hc)

/-- A dispatch's end, without holders, is the next dispatch's start. -/
theorem Pre.runLabels {x : MerkleConf} (hx : cx.Pre x) (ℓ : List Nat)
    (hc : ∀ t, ℓ.count t = 0 ∨ 130 ≤ ℓ.count t) : cx.Pre (cx.runLabels ℓ x) := by
  obtain ⟨B0, φ0, hR⟩ := hx
  obtain ⟨B1, φ1, h1⟩ := Run.steps ℓ hR
  have hC : ∀ t, 0 + ℓ.count t = 0 ∨ 130 ≤ 0 + ℓ.count t := fun t ↦ by simpa using hc t
  exact ⟨B1, φ1, h1.restart (h1.quiescent hC) fun _ hl hB ↦ h1.fresh_start hC hl hB⟩

/-! ## The start -/

/-- **A new builder, every block at its first step, starts a run** with no block begun, the
builder made with the shape's cut, batch width and leaf hasher. -/
theorem run_new (rowWords dataWords leafWords : Nat)
    (hcut : (Builder.new (2 ^ cx.sh.h) rowWords dataWords leafWords cx.sh.lanes).cut = cx.sh.c)
    (hlh : cx.lh = LeafHasher.new (8 * rowWords) (8 * dataWords) (8 * leafWords)) :
    cx.Run (Builder.new (2 ^ cx.sh.h) rowWords dataWords leafWords cx.sh.lanes, cx.initPcs)
      (fun _ ↦ false) (fun _ ↦ 0) (fun _ ↦ false) (fun _ _ ↦ .pend) := by
  have hcnt : ∀ s u, cx.cnt (fun _ _ ↦ .pend) s u = 0 := by
    intro s u; unfold cnt; simp
  refine {
    inv := {
      numLeaves := rfl, lanes := rfl, cut := hcut, leaves := hlh.symm,
      good := good_new _ _ _ _ _, blocks := fun _ h ↦ (by cases h),
      rng := fun _ _ h ↦ absurd rfl h, top := fun _ _ _ h ↦ (by cases h),
      live := fun s g _ _ hav ↦ ?_, base := fun _ _ h ↦ absurd rfl h,
      held := fun _ _ _ h ↦ (by cases h), climbed := fun _ _ _ h ↦ (by cases h),
      inj := fun _ _ _ _ _ h ↦ h.elim, task := fun _ _ _ h ↦ h.elim,
      done := fun _ _ h ↦ (by cases h),
      count := fun s u _ _ ↦ (by rw [hcnt]; rfl), count0 := fun _ _ _ ↦ rfl,
      nodes := fun j i ↦ ?_ },
    fresh := fun t h _ ↦ (by simp [initPcs, freshPc, h]),
    outside := fun t h ↦ (by simp [initPcs]; omega),
    bdef := fun t ↦ (by simp),
    heldC := fun _ _ _ h ↦ (by cases h),
    climbedC := fun _ _ _ h ↦ (by cases h) }
  · cases s with
    | zero => cases hav
    | succ s => cases hav 0 (cx.sh.R_pos s)
  · simp [Written, Builder.new, GS.Climbed]

/-- The builder of the shape with nothing written and every counter `0`. -/
def emptyBuilder (cx : Ctx) : Builder :=
  ⟨2 ^ cx.sh.h, cx.sh.c, cx.lh, cx.sh.lanes, fun _ _ ↦ none, fun _ _ ↦ 0⟩

/-- **The empty builder, every block at its first step, starts a run** with no block begun. -/
theorem run_empty :
    cx.Run (cx.emptyBuilder, cx.initPcs) (fun _ ↦ false) (fun _ ↦ 0) (fun _ ↦ false) (fun _ _ ↦ .pend) := by
  have hcnt : ∀ s u, cx.cnt (fun _ _ ↦ .pend) s u = 0 := by
    intro s u; unfold cnt; simp
  refine {
    inv := {
      numLeaves := rfl, lanes := rfl, cut := rfl, leaves := rfl,
      good := fun _ _ _ h ↦ (by cases h), blocks := fun _ h ↦ (by cases h),
      rng := fun _ _ h ↦ absurd rfl h, top := fun _ _ _ h ↦ (by cases h),
      live := fun s g _ _ hav ↦ ?_, base := fun _ _ h ↦ absurd rfl h,
      held := fun _ _ _ h ↦ (by cases h), climbed := fun _ _ _ h ↦ (by cases h),
      inj := fun _ _ _ _ _ h ↦ h.elim, task := fun _ _ _ h ↦ h.elim,
      done := fun _ _ h ↦ (by cases h),
      count := fun s u _ _ ↦ (by rw [hcnt]; rfl), count0 := fun _ _ _ ↦ rfl,
      nodes := fun j i ↦ ?_ },
    fresh := fun t h _ ↦ (by simp [initPcs, freshPc, h]),
    outside := fun t h ↦ (by simp [initPcs]; omega),
    bdef := fun t ↦ (by simp),
    heldC := fun _ _ _ h ↦ (by cases h),
    climbedC := fun _ _ _ h ↦ (by cases h) }
  · cases s with
    | zero => cases hav
    | succ s => cases hav 0 (cx.sh.R_pos s)
  · simp [Written, emptyBuilder, GS.Climbed]

/-- A new builder, every block at its first step, is a dispatch's start. -/
theorem pre_new (rowWords dataWords leafWords : Nat)
    (hcut : (Builder.new (2 ^ cx.sh.h) rowWords dataWords leafWords cx.sh.lanes).cut = cx.sh.c)
    (hlh : cx.lh = LeafHasher.new (8 * rowWords) (8 * dataWords) (8 * leafWords)) :
    cx.Pre (Builder.new (2 ^ cx.sh.h) rowWords dataWords leafWords cx.sh.lanes, cx.initPcs) :=
  ⟨_, _, run_new rowWords dataWords leafWords hcut hlh⟩

end Ctx

end

end ProverAsm.Runtime
