module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.PartMath
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.InsertMath
public import ProverAsm.Model.Sort.Run

/-!
# `drift::sort`'s runs, on lists

`drift::sort` keeps `v`'s words before the scan as a stack of runs, each encoded `2 len + sorted`
(`DriftsortRun`). `RunsAt sizes k eager rs ws`: `ws` is the concatenation of the runs `rs`, bottom
first, each `RunOk`: sorted by `KeyLe sizes` when its encoding is odd, else at most `k` words (the
scratch's) and the sort lazy.

- A run from `find_existing_run`: non-descending (`sorted_of_adj`) or strictly descending, then
  reversed (`sorted_rev_of_adj`).
- A logical merge of two unsorted runs that fit the scratch is unsorted (`runOk_logical`); a physical
  one sorts both (`keySort_of_runOk`) and merges them into the sort of their words (`merge_runs`).
- At the end the stack is the empty sorted run and one run of all the words; sorted, it is their
  sort (`eq_keySort`).
- The depths on the stack strictly increase and are at most `64`: at most `65` of them
  (`length_le_of_lt`).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort

open ProverAsm.Model.Sort

variable {sizes : List Nat} {k : Nat} {eager : Bool}

/-- The words `a` of one run, encoded `r`: `r / 2` of them; sorted by `KeyLe sizes` when `r` is odd,
else at most `k` and the sort lazy. -/
def RunOk (sizes : List Nat) (k : Nat) (eager : Bool) (r : Nat) (a : List Nat) : Prop :=
  a.length = r / 2 ∧ (r % 2 = 1 → a.Pairwise (KeyLe sizes)) ∧ (r % 2 = 0 → a.length ≤ k ∧ eager = false)

/-- `ws` is the concatenation of the runs encoded `rs`, bottom first, each `RunOk`. -/
def RunsAt (sizes : List Nat) (k : Nat) (eager : Bool) : List Nat → List Nat → Prop
  | [], ws => ws = []
  | r :: rs, ws => ∃ a b, ws = a ++ b ∧ RunOk sizes k eager r a ∧ RunsAt sizes k eager rs b

theorem runsAt_append : ∀ {rs rs' : List Nat} {ws : List Nat},
    RunsAt sizes k eager (rs ++ rs') ws ↔
      ∃ a b, ws = a ++ b ∧ RunsAt sizes k eager rs a ∧ RunsAt sizes k eager rs' b
  | [], rs', ws => by simp [RunsAt]
  | r :: rs, rs', ws => by
    simp only [List.cons_append, RunsAt]
    constructor
    · rintro ⟨a, b, rfl, ha, hb⟩
      obtain ⟨b1, b2, rfl, h1, h2⟩ := runsAt_append.mp hb
      exact ⟨a ++ b1, b2, by simp, ⟨a, b1, rfl, ha, h1⟩, h2⟩
    · rintro ⟨_, b, rfl, ⟨a, b1, rfl, ha, h1⟩, h2⟩
      exact ⟨a, b1 ++ b, by simp, ha, runsAt_append.mpr ⟨b1, b, rfl, h1, h2⟩⟩

theorem runsAt_one {r : Nat} {ws : List Nat} : RunsAt sizes k eager [r] ws ↔ RunOk sizes k eager r ws := by
  simp [RunsAt]

theorem runsAt_two {l r : Nat} {ws : List Nat} :
    RunsAt sizes k eager [l, r] ws ↔ ∃ x y, ws = x ++ y ∧ RunOk sizes k eager l x ∧ RunOk sizes k eager r y := by
  simp [RunsAt]

/-- **A sorted run**: its words sorted, encoded `2 len + 1`. -/
theorem runOk_sorted {a : List Nat} (h : a.Pairwise (KeyLe sizes)) :
    RunOk sizes k eager (2 * a.length + 1) a :=
  ⟨by omega, fun _ => h, fun h => absurd h (by omega)⟩

/-- **An unsorted run** of at most `k` words, the sort lazy, encoded `2 len`. -/
theorem runOk_unsorted {a : List Nat} (hk : a.length ≤ k) : RunOk sizes k false (2 * a.length) a :=
  ⟨by omega, fun h => absurd h (by omega), fun _ => ⟨hk, rfl⟩⟩

/-- **A logical merge** of two unsorted runs that fit the scratch: one unsorted run. -/
theorem runOk_logical {l r : Nat} {x y : List Nat} (hx : RunOk sizes k eager l x)
    (hy : RunOk sizes k eager r y) (hl : l % 2 = 0) (hk : x.length + y.length ≤ k) :
    RunOk sizes k eager (2 * (l / 2 + r / 2)) (x ++ y) := by
  obtain ⟨hxl, -, hxu⟩ := hx
  obtain ⟨hyl, -, -⟩ := hy
  obtain ⟨-, he⟩ := hxu hl
  subst he
  rw [← hxl, ← hyl, ← List.length_append]
  exact runOk_unsorted (by simpa using hk)

/-- A run's words, sorted: themselves when the run is sorted. -/
theorem keySort_of_runOk {r : Nat} {a : List Nat} (h : RunOk sizes k eager r a) (hs : r % 2 = 1) :
    keySort sizes a = a :=
  (eq_keySort sizes (List.Perm.refl a) (h.2.1 hs)).symm

/-- **A physical merge**: the merge of two runs' words, each sorted, is the sort of their words. -/
theorem merge_runs (x y : List Nat) :
    List.merge (keySort sizes x) (keySort sizes y) (keyLeB sizes) = keySort sizes (x ++ y) := by
  rw [merge_eq_keySort sizes (keySort_sorted sizes x) (keySort_sorted sizes y)]
  exact keySort_perm_eq ((keySort_perm sizes x).append (keySort_perm sizes y))

/-- **A non-descending run** is sorted. -/
theorem sorted_of_adj {a : List Nat} (h : Adj (fun p q => ¬KeyLt sizes q p) a a.length) :
    a.Pairwise (KeyLe sizes) :=
  pairwise_of_adj (R := KeyLe sizes) (fun _ _ _ h1 h2 => keyLe_trans sizes h1 h2)
    fun j p q hj h1 h2 => keyLe_of_not_lt (h j p q hj h1 h2)

/-- **A strictly descending run, reversed**, is sorted. -/
theorem sorted_rev_of_adj {a : List Nat} (h : Adj (fun p q => KeyLt sizes q p) a a.length) :
    a.reverse.Pairwise (KeyLe sizes) :=
  pairwise_reverse_of_adj (Le := KeyLe sizes) keyLe_of_lt (fun _ _ _ h1 h2 => keyLe_trans sizes h1 h2) h

/-- **Strictly increasing values from `lo`, at most `B`**: at most `B + 1 - lo` of them. -/
theorem length_le_of_lt : ∀ {ds : List Nat} {lo B : Nat}, ds.Pairwise (· < ·) → (∀ d ∈ ds, lo ≤ d ∧ d ≤ B) →
    ds.length ≤ B + 1 - lo
  | [], _, _, _, _ => Nat.zero_le _
  | d :: ds, lo, B, h, hb => by
    have hd := hb d (List.mem_cons_self ..)
    have ih := length_le_of_lt (lo := d + 1) (B := B) (List.pairwise_cons.mp h).2 fun e he =>
      ⟨(List.pairwise_cons.mp h).1 e he, (hb e (List.mem_cons_of_mem _ he)).2⟩
    simp only [List.length_cons]
    omega

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort

end
