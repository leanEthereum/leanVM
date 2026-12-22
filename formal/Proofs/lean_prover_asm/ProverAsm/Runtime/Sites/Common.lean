module

public import ProverAsm.Runtime.Reduce

/-!
# The shapes of the dispatch sites

The schemas of `Order` and `Reduce` in the shapes that the prover's dispatch sites take
(`ProverAsm/Runtime/Sites.md`):

- `mapRange lo hi g t`: task `t` updates each slot `j` of its range `[lo t, hi t)` in place by
  `g j`. Tasks with disjoint ranges commute, and every tiling and order of the tasks below `n` gives
  `g j` on each slot that a task covers (`mapRange_deterministic`). Its instances: the chunks of
  `chunks_mut`, `for_each_mut` and `fill` (`chunks_deterministic`, a range of `w` slots per task),
  one slot per task (`slots_deterministic`, `map_collect` and `for_each` over blocks), and ranges
  that follow each other (`consecutive_deterministic`).
- `reduceStateClaim`: a reduction whose workers also keep scratch state (`map_reduce_with_state`,
  `fold_reduce`), which leaves the accumulators as `reduceClaim` does when a task's value does not
  depend on the scratch (`reduceState_deterministic`).
- `pairEff`: a task that writes its own slots and folds into its worker's accumulator
  (`map_reduce_chunks_mut`, or a reduction that publishes rows): both parts run independently
  (`runClaims_pairEff`).
-/

namespace ProverAsm.Runtime

@[expose] public section

variable {β : Type}

/-- A task that updates each slot `j` of its range `[lo t, hi t)` by `g j`, in place. -/
def mapRange (lo hi : Nat → Nat) (g : Nat → β → β) (t : Nat) (v : Nat → β) : Nat → β :=
  fun j ↦ if lo t ≤ j ∧ j < hi t then g j (v j) else v j

/-- The ranges of different tasks are disjoint. -/
def RangesDisjoint (lo hi : Nat → Nat) : Prop :=
  ∀ t t', t ≠ t' → ∀ j, lo t ≤ j → j < hi t → ¬ (lo t' ≤ j ∧ j < hi t')

theorem mapRange_comm {lo hi : Nat → Nat} (g : Nat → β → β) (hd : RangesDisjoint lo hi) :
    ∀ t t', t ≠ t' → ∀ v, mapRange lo hi g t (mapRange lo hi g t' v) =
      mapRange lo hi g t' (mapRange lo hi g t v) := by
  intro t t' htt v
  funext j
  simp only [mapRange]
  by_cases h : lo t ≤ j ∧ j < hi t <;> by_cases h' : lo t' ≤ j ∧ j < hi t'
  · exact absurd h' (hd t t' htt j h.1 h.2)
  · simp only [ite_eq_left h, ite_eq_right h']
  · simp only [ite_eq_right h, ite_eq_left h']
  · simp only [ite_eq_right h, ite_eq_right h']

theorem mapRange_prefix {lo hi : Nat → Nat} (g : Nat → β → β) (hd : RangesDisjoint lo hi) :
    ∀ (n : Nat) (v : Nat → β),
      (List.range n).foldl (fun d t ↦ mapRange lo hi g t d) v =
        fun j ↦ if ∃ t, t < n ∧ lo t ≤ j ∧ j < hi t then g j (v j) else v j
  | 0, v => by funext j; simp
  | n + 1, v => by
    rw [List.range_succ, List.foldl_append, mapRange_prefix g hd n v, List.foldl_cons,
      List.foldl_nil]
    funext j
    simp only [mapRange]
    by_cases h : lo n ≤ j ∧ j < hi n
    · have hn : ¬ ∃ t, t < n ∧ lo t ≤ j ∧ j < hi t := fun ⟨t, ht, h'⟩ ↦
        hd n t (by omega) j h.1 h.2 h'
      rw [ite_eq_left h, ite_eq_right hn, ite_eq_left ⟨n, by omega, h⟩]
    · have he : (∃ t, t < n + 1 ∧ lo t ≤ j ∧ j < hi t) ↔ ∃ t, t < n ∧ lo t ≤ j ∧ j < hi t :=
        ⟨fun ⟨t, ht, h'⟩ ↦ ⟨t, by
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
          · exact ht
          · exact absurd h' h, h'⟩,
          fun ⟨t, ht, h'⟩ ↦ ⟨t, by omega, h'⟩⟩
      rw [ite_eq_right h]
      by_cases h' : ∃ t, t < n ∧ lo t ≤ j ∧ j < hi t
      · rw [ite_eq_left h', ite_eq_left (he.mpr h')]
      · rw [ite_eq_right h', ite_eq_right (fun h'' ↦ h' (he.mp h''))]

/-- **Tasks that update disjoint ranges in place are deterministic**: every tiling of the `n`
tasks among `T` workers, in every order that keeps each worker's claims in order, updates each
slot that a task covers by `g`, and leaves the others. -/
theorem mapRange_deterministic {lo hi : Nat → Nat} (g : Nat → β → β) (hd : RangesDisjoint lo hi)
    {T n : Nat} {cs π : List Claim} (ht : Tiles T 0 n cs) (hr : Reorder cs π) (v : Nat → β) :
    runClaims (loopEff (mapRange lo hi g)) π v =
      fun j ↦ if ∃ t, t < n ∧ lo t ≤ j ∧ j < hi t then g j (v j) else v j := by
  rw [forEach_deterministic _ (mapRange_comm g hd) ht hr, mapRange_prefix g hd]

/-! ## Chunks of `w` slots -/

/-- Chunk `t` of `w` slots among `len`: `[t·w, min ((t + 1)·w) len)`. -/
def chunkLo (w : Nat) (t : Nat) : Nat := t * w

def chunkHi (w len : Nat) (t : Nat) : Nat := min ((t + 1) * w) len

theorem chunks_disjoint (w len : Nat) : RangesDisjoint (chunkLo w) (chunkHi w len) := by
  intro t t' htt j h1 h2 ⟨h1', h2'⟩
  simp only [chunkLo, chunkHi, Nat.lt_min] at h1 h2 h1' h2'
  exact htt ((Nat.div_eq_of_lt_le h1 h2.1).symm.trans (Nat.div_eq_of_lt_le h1' h2'.1))

/-- The chunks of `w > 0` slots, `⌈len / w⌉` of them, cover exactly the slots below `len`. -/
theorem chunks_covered {w len : Nat} (hw : 0 < w) (j : Nat) :
    (∃ t, t < (len + w - 1) / w ∧ chunkLo w t ≤ j ∧ j < chunkHi w len t) ↔ j < len := by
  constructor
  · rintro ⟨t, -, -, h⟩
    exact Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)
  · intro hj
    refine ⟨j / w, ?_, Nat.div_mul_le_self j w, Nat.lt_min.mpr ⟨?_, hj⟩⟩
    · rw [Nat.div_lt_iff_lt_mul hw, Nat.mul_comm]
      have h1 := Nat.div_add_mod (len + w - 1) w
      have h2 := Nat.mod_lt (len + w - 1) hw
      generalize w * ((len + w - 1) / w) = x at *
      omega
    · rw [Nat.mul_comm]
      exact Nat.lt_mul_div_succ j hw

/-- **`chunks_mut`, `for_each_mut` and `fill` are deterministic**: the `⌈len / w⌉` chunks of
`w > 0` slots, each updated in place by `g`, update every slot below `len`. -/
theorem chunks_deterministic {w len : Nat} (hw : 0 < w) (g : Nat → β → β) {T : Nat}
    {cs π : List Claim} (ht : Tiles T 0 ((len + w - 1) / w) cs) (hr : Reorder cs π)
    (v : Nat → β) :
    runClaims (loopEff (mapRange (chunkLo w) (chunkHi w len) g)) π v =
      fun j ↦ if j < len then g j (v j) else v j := by
  rw [mapRange_deterministic g (chunks_disjoint w len) ht hr]
  funext j
  by_cases h : j < len
  · rw [ite_eq_left h, ite_eq_left ((chunks_covered hw j).mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h ((chunks_covered hw j).mp h'))]

/-- **One slot per task is deterministic** (`map_collect`, a `for_each` over blocks): every slot
below `n` gets `g`. -/
theorem slots_deterministic (g : Nat → β → β) {T n : Nat} {cs π : List Claim}
    (ht : Tiles T 0 n cs) (hr : Reorder cs π) (v : Nat → β) :
    runClaims (loopEff (mapRange id (· + 1) g)) π v =
      fun j ↦ if j < n then g j (v j) else v j := by
  rw [mapRange_deterministic g (fun t t' h j h1 h2 h' ↦ h (by simp only [id] at *; omega)) ht hr]
  funext j
  by_cases h : j < n
  · rw [ite_eq_left h, ite_eq_left ⟨j, h, Nat.le_refl j, Nat.lt_succ_self j⟩]
  · rw [ite_eq_right h, ite_eq_right (fun ⟨t, ht, h1, h2⟩ ↦ h (by simp only [id] at h1; omega))]

/-- Ranges that follow each other: task `t` covers `len t` slots from `pos t`, and the next task
starts where it stops. -/
def Consecutive (pos len : Nat → Nat) : Prop := ∀ t, pos (t + 1) = pos t + len t

theorem Consecutive.le {pos len : Nat → Nat} (h : Consecutive pos len) {t t' : Nat} (htt : t < t') :
    pos t + len t ≤ pos t' := by
  induction t' with
  | zero => omega
  | succ t' ih =>
    rw [h t']
    rcases Nat.lt_succ_iff_lt_or_eq.mp htt with htt | rfl
    · have := ih htt; omega
    · omega

theorem Consecutive.disjoint {pos len : Nat → Nat} (h : Consecutive pos len) :
    RangesDisjoint pos (fun t ↦ pos t + len t) := by
  intro t t' htt j h1 h2 ⟨h1', h2'⟩
  simp only at h2 h2'
  rcases Nat.lt_or_gt_of_ne htt with hlt | hlt
  · have := h.le hlt; omega
  · have := h.le hlt; omega

theorem Consecutive.covered {pos len : Nat → Nat} (h : Consecutive pos len) :
    ∀ n j, pos 0 ≤ j → j < pos n → ∃ t, t < n ∧ pos t ≤ j ∧ j < pos t + len t
  | 0, _, h1, h2 => absurd h2 (by omega)
  | n + 1, j, h1, h2 => by
    by_cases hj : j < pos n
    · obtain ⟨t, htn, h'⟩ := h.covered n j h1 hj
      exact ⟨t, by omega, h'⟩
    · have := h n
      exact ⟨n, by omega, by omega, by omega⟩

/-- **Tasks over consecutive ranges are deterministic**: they update every slot from `pos 0` to
`pos n`. -/
theorem consecutive_deterministic {pos len : Nat → Nat} (h : Consecutive pos len) (g : Nat → β → β)
    {T n : Nat} {cs π : List Claim} (ht : Tiles T 0 n cs) (hr : Reorder cs π) (v : Nat → β) :
    runClaims (loopEff (mapRange pos (fun t ↦ pos t + len t) g)) π v =
      fun j ↦ if pos 0 ≤ j ∧ j < pos n then g j (v j) else v j := by
  rw [mapRange_deterministic g h.disjoint ht hr]
  funext j
  have hmono : ∀ t, pos 0 ≤ pos t := fun t ↦ by
    cases t with
    | zero => exact Nat.le_refl _
    | succ t => have := h.le (t := 0) (t' := t + 1) (by omega); omega
  have hcov : (∃ t, t < n ∧ pos t ≤ j ∧ j < pos t + len t) ↔ pos 0 ≤ j ∧ j < pos n := by
    constructor
    · rintro ⟨t, htn, h1, h2⟩
      refine ⟨Nat.le_trans (hmono t) h1, ?_⟩
      have := h.le htn; omega
    · rintro ⟨h1, h2⟩
      exact h.covered n j h1 h2
  by_cases hj : pos 0 ≤ j ∧ j < pos n
  · rw [ite_eq_left hj, ite_eq_left (hcov.mpr hj)]
  · rw [ite_eq_right hj, ite_eq_right (fun h' ↦ hj (hcov.mp h'))]

/-! ## Reductions with scratch state -/

variable {S : Type} {op : β → β → β} {e : β}

/-- A claim of `map_reduce_with_state`: the worker's scratch goes through `scr` for each task, and
the worker's accumulator folds the task's value, which does not depend on the scratch. -/
def reduceStateClaim (op : β → β → β) (value : Nat → β) (scr : Nat → S → S) (c : Claim)
    (s : Nat → S × β) : Nat → S × β :=
  fun w ↦ if w = c.worker then
    ((List.range' c.start (c.stop - c.start)).foldl (fun x i ↦ scr i x) (s w).1,
      fold op (s w).2 ((List.range' c.start (c.stop - c.start)).map value))
  else s w

theorem runClaims_reduceState_snd (op : β → β → β) (value : Nat → β) (scr : Nat → S → S) :
    ∀ (π : List Claim) (s : Nat → S × β),
      (fun w ↦ (runClaims (reduceStateClaim op value scr) π s w).2) =
        runClaims (reduceClaim op value) π (fun w ↦ (s w).2)
  | [], _ => rfl
  | c :: π, s => by
    rw [runClaims, runClaims, runClaims_reduceState_snd op value scr π]
    congr 1
    funext w
    simp only [reduceStateClaim, reduceClaim]
    by_cases h : w = c.worker <;> simp [h]

/-- **A reduction with scratch state is deterministic**: from any scratch and neutral
accumulators, the accumulators combine to the fold of every task's value. -/
theorem reduceState_deterministic (h : CommOp op e) (value : Nat → β) (scr : Nat → S → S)
    {T n : Nat} {cs π : List Claim} (ht : Tiles T 0 n cs) (hr : Reorder cs π) (s0 : Nat → S) :
    combine op e T (fun w ↦ (runClaims (reduceStateClaim op value scr) π
        (fun w ↦ (s0 w, e)) w).2) =
      fold op e ((List.range n).map value) := by
  rw [runClaims_reduceState_snd]
  exact reduce_deterministic h value ht hr

/-! ## A task with two parts -/

/-- A task with two independent parts: one on `α`, one on `γ`. -/
def pairEff {α γ : Type} (f : Claim → α → α) (g : Claim → γ → γ) (c : Claim) (x : α × γ) : α × γ :=
  (f c x.1, g c x.2)

theorem runClaims_pairEff {α γ : Type} (f : Claim → α → α) (g : Claim → γ → γ) :
    ∀ (π : List Claim) (x : α × γ),
      runClaims (pairEff f g) π x = (runClaims f π x.1, runClaims g π x.2)
  | [], _ => rfl
  | _ :: π, _ => runClaims_pairEff f g π _

end

end ProverAsm.Runtime
