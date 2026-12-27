/-
  LeanVM.Guest.LeanPcs.Ties

  The honest prover's ties and owners of a leanPCS level are the walk's.
-/

module

public import LeanVM.Protocol.LeanPcs.AgreeOwnedHonest
public import Spec.Guest.Prover

/-!
# The honest prover's walk of a leanPCS level

The statement's prover walks a level's queries in the order of their positions
(`Prover.leanPcsOpenedQueries`) and hints each path's tie and owner (`Prover.leanPcsTieAt`,
`Prover.leanPcsOwnerAt`). They are the walk's of `LeanVM.Protocol.LeanPcs.AgreeOwnedHonest`, which passes
the guest's checks (`Walk.walkOk`).

* `Tie.ofSpec`, `ofSpec_leanPcsTieAt`, `leanPcsOwnerAt_eq`: the statement's tie and owner are `tieAt` and
  `ownerAt`, with one number and one count of hashed levels (`Tie.ofSpec_code`,
  `Tie.ofSpec_hashed`);
* **`walk_leanPcsOpenedQueries`**: a phase's openings that agree and open to the root, in the prover's
  order, are in the order of the walk (`Walk`);
* `leanPcsCapNode_eq`, `Walk.leanPcsCapNode_root`, `leanPcsCapFlag_iff`: the statement's cap is the labelling
  the openings give (`labelOf`), flagged where a path passes (`capFlag`), on which `Walk.capOk`
  holds.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Protocol.Compile

variable (H : Bytes → Digest320)

/-- The statement's tie as the walk's. -/
def Tie.ofSpec : Prover.LeanPcsTie → Tie
  | .first => .first
  | .cap => .cap
  | .same => .same
  | .level d => .level d

theorem Tie.ofSpec_code (t : Prover.LeanPcsTie) : (Tie.ofSpec t).code = t.code := by
  cases t <;> rfl

theorem Tie.ofSpec_hashed (walked : ℕ) (t : Prover.LeanPcsTie) :
    (Tie.ofSpec t).hashed walked = t.hashed walked := by
  cases t <;> rfl

theorem ofSpec_leanPcsTieOf (walked p q : ℕ) :
    Tie.ofSpec (Prover.leanPcsTieOf walked p q) = tieOf walked p q := by
  unfold Prover.leanPcsTieOf tieOf
  by_cases h1 : p = q
  · rw [ite_eq_left h1, ite_eq_left h1]
    rfl
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : Nat.log2 (p ^^^ q) < walked
    · rw [ite_eq_left h2, ite_eq_left h2]
      rfl
    · rw [ite_eq_right h2, ite_eq_right h2]
      rfl

/-- **The statement's tie of a walked path is the walk's.** -/
theorem ofSpec_leanPcsTieAt (walked : ℕ) (qs : List ℕ) :
    ∀ j, Tie.ofSpec (Prover.leanPcsTieAt walked qs j) = tieAt walked qs j
  | 0 => rfl
  | _ + 1 => ofSpec_leanPcsTieOf walked _ _

/-- **The statement's owner of a level is the walk's.** -/
theorem leanPcsOwnerAt_eq (walked : ℕ) (qs : List ℕ) (t : ℕ) :
    ∀ j, Prover.leanPcsOwnerAt walked qs t j = ownerAt walked qs t j
  | 0 => rfl
  | j + 1 => by
    rw [Prover.leanPcsOwnerAt, ownerAt, ← ofSpec_leanPcsTieAt, Tie.ofSpec_hashed,
      leanPcsOwnerAt_eq walked qs t j]

/-- The prover's opened queries are the phase's openings, sorted by position. -/
theorem leanPcsOpenedQueries_perm (ops : List Opening) :
    ((Prover.leanPcsOpenedQueries ops).map (·.1)).Perm ops := by
  have h := (List.mergeSort_perm ops.zipIdx fun a b ↦ decide (a.1.leafIndex ≤ b.1.leafIndex)).map
    (·.1)
  rwa [List.zipIdx_map_fst] at h

theorem leanPcsOpenedQueries_sorted (ops : List Opening) :
    ((Prover.leanPcsOpenedQueries ops).map (·.1)).Pairwise fun a b ↦ a.leafIndex ≤ b.leafIndex := by
  have h := List.pairwise_mergeSort
    (le := fun a b : Opening × ℕ ↦ decide (a.1.leafIndex ≤ b.1.leafIndex))
    (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at *; omega)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) ops.zipIdx
  exact List.pairwise_map.mpr (h.imp fun hab ↦ by simpa using hab)

/-- **A phase's openings in the prover's order are in the order of the walk**, where they agree and
each passes the check of one opening at a position in the tree. -/
theorem walk_leanPcsOpenedQueries {root : Digest320} {height width : ℕ} {ops : List Opening}
    (hag : PhaseAgrees H ops)
    (hok : ∀ o ∈ ops, openOneWithHash (m := Id) H root height width o.leafIndex o = true)
    (hlt : ∀ o ∈ ops, o.leafIndex < 2 ^ height) :
    Walk H root height ((Prover.leanPcsOpenedQueries ops).map (·.1)) :=
  have hmem : ∀ o ∈ (Prover.leanPcsOpenedQueries ops).map (·.1), o ∈ ops := fun _ ho ↦
    (leanPcsOpenedQueries_perm ops).mem_iff.mp ho
  Walk.of_open H (leanPcsOpenedQueries_sorted ops) (hag.of_mem H hmem) (fun o ho ↦ hok o (hmem o ho))
    fun o ho ↦ hlt o (hmem o ho)

/-! ## The cap -/

/-- The statement's node of an opening at level `k` is the opening's. -/
theorem leanPcsOwnAt_eq (o : Opening) :
    ∀ k, Prover.leanPcsOwnAt o k = ownAt (shake256_320With (M := Id) keccakF1600) o k
  | 0 => rfl
  | k + 1 => by
    rw [Prover.leanPcsOwnAt, ownAt, leanPcsOwnAt_eq o k]
    by_cases h : o.leafIndex / 2 ^ k % 2 = 0
    · rw [ite_eq_left h, ite_eq_left h]
      rfl
    · rw [ite_eq_right h, ite_eq_right h]
      rfl

/-- **The statement's cap node below the root is the labelling's.** -/
theorem leanPcsCapNode_eq (root : Digest320) {height : ℕ} (ops : List Opening) {k : ℕ}
    (hk : k < height) (i : ℕ) :
    Prover.leanPcsCapNode height ops k i =
      labelOf (shake256_320With (M := Id) keccakF1600) root height ops k i := by
  rw [Prover.leanPcsCapNode, labelOf, ite_eq_left hk]
  rcases hf : ops.find? (fun o ↦ decide (o.leafIndex / 2 ^ (k + 1) = i / 2)) with _ | o
  · rw [hf]
  · rw [hf]
    have hx : o.leafIndex / 2 ^ (k + 1) = i / 2 := by simpa using List.find?_some hf
    rw [pow_succ, ← Nat.div_div_eq_div_mul] at hx
    show (if k < height then
        (if o.leafIndex / 2 ^ k = i then Prover.leanPcsOwnAt o k else o.path.getD k default)
      else Prover.leanPcsOwnAt o height) = if i % 2 = 0 then leftAt _ o k else rightAt _ o k
    rw [ite_eq_left hk, leanPcsOwnAt_eq]
    unfold leftAt rightAt
    generalize o.leafIndex / 2 ^ k = x at hx ⊢
    by_cases hxi : x = i <;> by_cases hi : i % 2 = 0
    · rw [ite_eq_left hxi, ite_eq_left hi, ite_eq_left (by omega)]
    · rw [ite_eq_left hxi, ite_eq_right hi, ite_eq_right (by omega)]
    · rw [ite_eq_right hxi, ite_eq_left hi, ite_eq_right (by omega)]
    · rw [ite_eq_right hxi, ite_eq_right hi, ite_eq_left (by omega)]

/-- **The statement's cap node at the top is the root**, on a walk with a path. -/
theorem Walk.leanPcsCapNode_root {root : Digest320} {height : ℕ} {ops : List Opening}
    (h : Walk (shake256_320With (M := Id) keccakF1600) root height ops) (hne : ops ≠ []) :
    Prover.leanPcsCapNode height ops height 0 = root := by
  obtain ⟨o, tl, rfl⟩ := List.exists_cons_of_ne_nil hne
  have ho : o ∈ o :: tl := List.mem_cons_self
  have hlt : o.leafIndex < 2 ^ (height + 1) :=
    Nat.lt_of_lt_of_le (h.lt o ho) (Nat.pow_le_pow_right (by omega) (Nat.le_succ height))
  rw [Prover.leanPcsCapNode, List.find?_cons_of_pos (by simpa using Nat.div_eq_of_lt hlt)]
  show (if height < height then _ else Prover.leanPcsOwnAt o height) = root
  rw [ite_eq_right (Nat.lt_irrefl height), leanPcsOwnAt_eq, h.top o ho]

/-- **The statement's cap flag is the walk's**: a path passes through the node. -/
theorem leanPcsCapFlag_iff (ops : List Opening) (k i : ℕ) :
    Prover.leanPcsCapFlag ops k i = true ↔ capFlag ops k i := by
  rw [Prover.leanPcsCapFlag, List.any_eq_true]
  exact ⟨fun ⟨o, ho, e⟩ ↦ ⟨o, ho, by simpa using e⟩, fun ⟨o, ho, e⟩ ↦ ⟨o, ho, by simpa using e⟩⟩

end LeanPcs

end
