module

public import NativeVm.Equiv.Transcript
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.Group.Nat.Even

/-!
# The model's openings are the statement's

`openWith` reads an opening from the back of the proof: the rows of the distinct positions,
ascending, then level by level the siblings no node of the level gives. The model's
`queryOpenings` reads the same bytes in the same order:

* **The positions.** `sortD` (insertion, distinct) and the statement's `mergeSort` of `eraseDups`
  give the same ascending list (`sortD_eq_distinct`).
* **The rows.** The statement takes a row at a time from the back; the model takes them as one
  token and reads row `k` the `k`-th from its end (`leaves_fold`, `rowAt_eq_rowBytes`).
* **A level.** On ascending nodes, the model's sibling test (`other.key == node.key ^^^ 1`) is the
  statement's (`i % 2 = 0 ∧ j = i + 1`), a missing sibling is the same raw 32-byte digest off
  the back in both, and the parents are ascending again (`climbLevel_rel`, `pairUp_keys`). Then
  the levels (`climbLevels_rel`), and the top's check. No opening changes the sponge.

`Sim.queryLeaves`: the model's opening, then each query's leaf (`RowsW.leaf`, as `whir.rs`'s
`each_row` reads it), simulates `VerifierProgram.queryOpenings`.
-/

@[expose] public section

namespace NativeVm.Equiv

open NativeVm.Model LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

attribute [local irreducible] keccakF1600

/-! ## Keccak-256 of words and of digests -/

theorem hashWords_eq (ws : Array UInt64) :
    keccak256With (m := Id) keccakF1600 ((ws.toList.map K.ofLane).flatMap K.toBytes) =
      pure (hashWords ws) := by
  simp only [hashWords, keccak256, Native.Keccak.wordsBytes, List.flatMap_map]
  rfl

theorem hashPair_eq (l r : Digest256) :
    keccak256With (m := Id) keccakF1600 (digestBytes l ++ digestBytes r) = pure (hashPair l r) := by
  simp only [hashPair, hashWords, keccak256, Native.Keccak.wordsBytes, digestBytes,
    Array.toList_append, List.flatMap_append, Vector.toList]
  rfl

/-! ## A level -/

/-- A node as the statement holds it: its position as a number, its digest. -/
def _root_.NativeVm.Model.NodeW.toPair (n : NodeW) : ℕ × Digest256 := (n.key.toNat, n.digest)

/-- A pair of nodes' parent as the statement hashes it. -/
def parentPair (p : ℕ × Digest256 × Digest256) : ℕ × Digest256 := (p.1, hashPair p.2.1 p.2.2)

/-- The keys of a level, ascending. -/
abbrev Ascending (l : List (ℕ × Digest256)) : Prop := (l.map Prod.fst).Pairwise (· < ·)

theorem key_shiftRight (k : UInt64) : (k >>> 1).toNat = k.toNat / 2 := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem parent_toPair (node : NodeW) (sibling : Digest256) :
    (node.parent sibling).toPair = parentPair (beside node.key.toNat node.digest sibling) := by
  have hm : node.key % 2 = 0 ↔ node.key.toNat % 2 = 0 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_mod]
    rfl
  unfold NodeW.parent NodeW.toPair parentPair beside
  by_cases h : node.key.toNat % 2 = 0
  · simp [h, hm.mpr h, Nat.shiftRight_eq_div_pow]
  · simp [h, mt hm.mp h, Nat.shiftRight_eq_div_pow]

/-- On ascending keys, the model's sibling test is the statement's. -/
theorem sibling_iff {a b : UInt64} (hab : a.toNat < b.toNat) :
    (b == a ^^^ 1) = true ↔ a.toNat % 2 = 0 ∧ b.toNat = a.toNat + 1 := by
  rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_xor, UInt64.toNat_one]
  rcases Nat.even_or_odd a.toNat with he | ho
  · rw [Nat.xor_one_of_even he]
    have := Nat.even_iff.mp he
    omega
  · rw [Nat.xor_one_of_odd ho]
    have := Nat.odd_iff.mp ho
    omega

theorem back_run (n : ℕ) (t : TState) :
    (back n).run t = if n ≤ t.proof.length then
      some (t.proof.drop (t.proof.length - n),
        { t with proof := t.proof.take (t.proof.length - n) })
    else none := by
  unfold back
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split <;> rfl

theorem backDigest_run (t : TState) :
    backDigest.run t = (takeDigestBack t.proof).map fun p ↦ (p.1, { t with proof := p.2 }) := by
  rw [takeDigestBack_eq, backDigest, StateT.run_bind, back_run]
  split <;> rfl

/-- Every parent's position is half a child's. -/
theorem pairUp_keys : ∀ (l : List (ℕ × Digest256)) (b : Bytes) {pairs : List (ℕ × Digest256 ×
    Digest256)} {b' : Bytes}, pairUp l b = some (pairs, b') →
    ∀ p ∈ pairs, ∃ x ∈ l, p.1 = x.1 / 2 := by
  intro l b
  induction l, b using pairUp.induct with
  | case1 b =>
    intro pairs b' h p hp
    simp only [pairUp, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1] at hp
    simp at hp
  | case2 i node b =>
    intro pairs b' h p hp
    simp only [pairUp, Option.map_eq_some_iff] at h
    obtain ⟨⟨sib, b''⟩, -, he⟩ := h
    simp only [Prod.mk.injEq] at he
    rw [← he.1] at hp
    simp only [List.mem_singleton] at hp
    subst hp
    refine ⟨(i, node), by simp, ?_⟩
    unfold beside
    split <;> rfl
  | case3 i node j next rest b hc ih =>
    intro pairs b' h p hp
    rw [pairUp, ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
    obtain ⟨⟨pairs', b''⟩, h', he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    rw [← he.1] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨(i, node), by simp, rfl⟩
    · obtain ⟨x, hx, hpx⟩ := ih h' p hp
      exact ⟨x, by simp [hx], hpx⟩
  | case4 i node j next rest b hc ih =>
    intro pairs b' h p hp
    rw [pairUp, ite_eq_right_of_eq_false _ _ (eq_false hc)] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨sib, b1⟩, -, ⟨pairs', b2⟩, h2, he⟩ := h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at he
    rw [← he.1] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · refine ⟨(i, node), by simp, ?_⟩
      unfold beside
      split <;> rfl
    · obtain ⟨x, hx, hpx⟩ := ih b1 h2 p hp
      exact ⟨x, List.mem_cons_of_mem _ hx, hpx⟩

theorem ascending_cons {p : ℕ × Digest256} {l : List (ℕ × Digest256)} :
    Ascending (p :: l) ↔ (∀ x ∈ l, p.1 < x.1) ∧ Ascending l := by
  simp [Ascending, List.pairwise_cons]

theorem ascending_map_parentPair (l : List (ℕ × Digest256 × Digest256)) :
    Ascending (l.map parentPair) ↔ (l.map Prod.fst).Pairwise (· < ·) := by
  simp [Ascending, List.map_map, Function.comp_def, parentPair]

/-- **The parents are ascending.** -/
theorem pairUp_ascending : ∀ (l : List (ℕ × Digest256)) (b : Bytes) {pairs : List (ℕ × Digest256 ×
    Digest256)} {b' : Bytes}, Ascending l → pairUp l b = some (pairs, b') →
    Ascending (pairs.map parentPair) := by
  intro l b
  induction l, b using pairUp.induct with
  | case1 b =>
    intro pairs b' _ h
    simp only [pairUp, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    simp [Ascending]
  | case2 i node b =>
    intro pairs b' _ h
    simp only [pairUp, Option.map_eq_some_iff] at h
    obtain ⟨⟨sib, b''⟩, -, he⟩ := h
    simp only [Prod.mk.injEq] at he
    rw [← he.1]
    simp [Ascending]
  | case3 i node j next rest b hc ih =>
    intro pairs b' hl h
    rw [pairUp, ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
    obtain ⟨⟨pairs', b''⟩, h', he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    rw [← he.1, List.map_cons, ascending_cons]
    obtain ⟨hj, hl⟩ := ascending_cons.mp hl
    obtain ⟨hr, hl⟩ := ascending_cons.mp hl
    have hji := hj (j, next) (by simp)
    refine ⟨fun x hx ↦ ?_, ih hl h'⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, hy, hpy⟩ := pairUp_keys rest b h' p hp
    have := hr y hy
    simp only [parentPair, hpy]
    omega
  | case4 i node j next rest b hc ih =>
    intro pairs b' hl h
    rw [pairUp, ite_eq_right_of_eq_false _ _ (eq_false hc)] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨sib, b1⟩, -, ⟨pairs', b2⟩, h2, he⟩ := h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at he
    rw [← he.1, List.map_cons, ascending_cons]
    obtain ⟨hj, hl⟩ := ascending_cons.mp hl
    have hji := hj (j, next) (by simp)
    obtain ⟨hr, -⟩ := ascending_cons.mp hl
    refine ⟨fun x hx ↦ ?_, ih b1 hl h2⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, hy, hpy⟩ := pairUp_keys _ b1 h2 p hp
    have hyj : j ≤ y.1 := by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_refl _
      · exact (hr y hy).le
    have hb : (beside i node sib).1 = i / 2 := by unfold beside; split <;> rfl
    simp only [parentPair, hpy, hb]
    omega

/-- The relation of a level's results: the model's parents are the statement's pairs hashed, and
the bytes left are the same. -/
def LevelRel (t : TState) (x : List NodeW × TState) (y : List (ℕ × Digest256 × Digest256) × Bytes) :
    Prop :=
  x.1.map NodeW.toPair = y.1.map parentPair ∧ x.2 = { t with proof := y.2 }

theorem levelRel_cons {t : TState} {node : NodeW} {up : List NodeW} {p : ℕ × Digest256 × Digest256}
    {pairs : List (ℕ × Digest256 × Digest256)} {t' : TState} {b : Bytes}
    (hp : node.toPair = parentPair p) (h : LevelRel t (up, t') (pairs, b)) :
    LevelRel t (node :: up, t') (p :: pairs, b) :=
  ⟨by simp [hp, h.1], h.2⟩

theorem pairUp_one (i : ℕ) (node : Digest256) (b : Bytes) :
    pairUp [(i, node)] b = (takeDigestBack b).map fun p ↦ ([beside i node p.1], p.2) := by
  rw [pairUp]

theorem pairUp_paired {i j : ℕ} {node next : Digest256} {rest : List (ℕ × Digest256)} (b : Bytes)
    (hc : i % 2 = 0 ∧ j = i + 1) :
    pairUp ((i, node) :: (j, next) :: rest) b =
      (pairUp rest b).map fun p ↦ ((i / 2, node, next) :: p.1, p.2) := by
  rw [pairUp, ite_eq_left_of_eq_true _ _ (eq_true hc)]

theorem pairUp_unpaired {i j : ℕ} {node next : Digest256} {rest : List (ℕ × Digest256)}
    (b : Bytes) (hc : ¬(i % 2 = 0 ∧ j = i + 1)) :
    pairUp ((i, node) :: (j, next) :: rest) b =
      (takeDigestBack b).bind fun p ↦ (pairUp ((j, next) :: rest) p.2).map fun q ↦
        (beside i node p.1 :: q.1, q.2) := by
  rw [pairUp, ite_eq_right_of_eq_false _ _ (eq_false hc)]
  rcases takeDigestBack b with _ | ⟨sib, b'⟩
  · rfl
  · simp only [Option.bind_eq_bind, Option.bind_some]
    rcases pairUp ((j, next) :: rest) b' <;> rfl

theorem run_cons_parent (m : VM (List NodeW)) (node : NodeW) (t : TState) :
    (do let up ← m; pure (node :: up) : VM (List NodeW)).run t =
      (m.run t).map fun x ↦ (node :: x.1, x.2) := by
  rw [StateT.run_bind]
  rcases m.run t <;> rfl

/-- **A level of the model's climb is the statement's `pairUp`**, on ascending nodes. -/
theorem climbLevel_rel : ∀ (l : List NodeW) (t : TState), Ascending (l.map NodeW.toPair) →
    Option.Rel (LevelRel t) ((climbLevel l).run t) (pairUp (l.map NodeW.toPair) t.proof) := by
  intro l
  induction l using climbLevel.induct with
  | case1 =>
    intro t _
    rw [climbLevel, List.map_nil, pairUp]
    exact (Option.Rel.some (⟨rfl, rfl⟩ : LevelRel t ([], t) ([], t.proof)) :
      Option.Rel (LevelRel t) (some ([], t)) (some ([], t.proof)))
  | case2 node =>
    intro t _
    rw [climbLevel, StateT.run_bind, backDigest_run, List.map_cons, List.map_nil, NodeW.toPair,
      pairUp_one]
    rcases takeDigestBack t.proof with _ | ⟨sib, b⟩
    · exact .none
    · exact .some ⟨by simp [← parent_toPair], rfl⟩
  | case3 node other rest hc ih =>
    intro t hl
    obtain ⟨hj, hl'⟩ := ascending_cons.mp hl
    obtain ⟨-, hl'⟩ := ascending_cons.mp hl'
    have hlt : node.key.toNat < other.key.toNat := hj other.toPair (by simp)
    have hc' := (sibling_iff hlt).mp hc
    rw [climbLevel, ite_eq_left_of_eq_true _ _ (eq_true hc), run_cons_parent, List.map_cons,
      List.map_cons, NodeW.toPair, NodeW.toPair, pairUp_paired _ hc']
    have := ih t hl'
    revert this
    generalize (climbLevel rest).run t = x
    generalize pairUp (rest.map NodeW.toPair) t.proof = y
    rintro (⟨h⟩ | _)
    · refine .some (levelRel_cons ?_ h)
      rw [parent_toPair]
      unfold beside
      simp [parentPair, hc'.1]
    · exact .none
  | case4 node other rest hc ih =>
    intro t hl
    obtain ⟨hj, hl'⟩ := ascending_cons.mp hl
    have hlt : node.key.toNat < other.key.toNat := hj other.toPair (by simp)
    have hc' : ¬(node.key.toNat % 2 = 0 ∧ other.key.toNat = node.key.toNat + 1) :=
      fun h ↦ hc ((sibling_iff hlt).mpr h)
    rw [climbLevel, ite_eq_right_of_eq_false _ _ (eq_false hc), StateT.run_bind, backDigest_run,
      List.map_cons, List.map_cons, NodeW.toPair, NodeW.toPair, pairUp_unpaired _ hc']
    rcases takeDigestBack t.proof with _ | ⟨sib, b⟩
    · exact .none
    · show Option.Rel _ ((do let up ← climbLevel (other :: rest); pure (node.parent sib :: up) :
          VM (List NodeW)).run { t with proof := b }) _
      rw [run_cons_parent, Option.bind_some]
      have := ih { t with proof := b } (by simpa using hl')
      simp only [List.map_cons, NodeW.toPair] at this
      revert this
      generalize (climbLevel (other :: rest)).run { t with proof := b } = x
      generalize pairUp ((other.key.toNat, other.digest) :: rest.map NodeW.toPair) b = y
      rintro (⟨h⟩ | _)
      · exact .some (levelRel_cons (t := t) (parent_toPair node sib) ⟨h.1, h.2⟩)
      · exact .none

theorem id_run_mapM {α β : Type} (f : α → Id β) :
    ∀ l : List α, Id.run (l.mapM f) = l.map fun a ↦ Id.run (f a)
  | [] => rfl
  | a :: l => by rw [List.mapM_cons, List.map_cons, ← id_run_mapM f l]; rfl

/-- The parents a level hashes, in `Id`. -/
theorem mapM_parents (pairs : List (ℕ × Digest256 × Digest256)) :
    Id.run (pairs.mapM fun (p : ℕ × Digest256 × Digest256) ↦ do
      pure (p.1, ← keccak256With (m := Id) keccakF1600 (digestBytes p.2.1 ++ digestBytes p.2.2))) =
      pairs.map parentPair := by
  rw [id_run_mapM]
  apply List.map_congr_left
  intro p _
  show (p.1, Id.run (keccak256With (m := Id) keccakF1600 (digestBytes p.2.1 ++ digestBytes p.2.2)))
    = _
  rw [hashPair_eq]
  rfl

theorem climbLevels_succ (h : ℕ) (nodes : List (ℕ × Digest256)) (b : Bytes) :
    Id.run (Compile.climbLevels (m := Id) keccakF1600 (h + 1) nodes b) =
      match pairUp nodes b with
      | none => none
      | some (pairs, b) =>
        (Id.run (Compile.climbLevels (m := Id) keccakF1600 h (pairs.map parentPair) b)).map
          fun r ↦ (pairs :: r.1, r.2.1, r.2.2) := by
  rw [Compile.climbLevels]
  rcases pairUp nodes b with _ | ⟨pairs, b⟩
  · rfl
  · show (match Id.run (Compile.climbLevels (m := Id) keccakF1600 h
        (Id.run (pairs.mapM fun (p : ℕ × Digest256 × Digest256) ↦ do
          pure (p.1, ← keccak256With (m := Id) keccakF1600
            (digestBytes p.2.1 ++ digestBytes p.2.2)))) b) with
      | none => none | some (levels, top, bytes) => some (pairs :: levels, top, bytes)) =
      Option.map (fun r ↦ (pairs :: r.1, r.2.1, r.2.2))
        (Id.run (Compile.climbLevels (m := Id) keccakF1600 h (pairs.map parentPair) b))
    rw [mapM_parents]
    generalize Id.run (Compile.climbLevels (m := Id) keccakF1600 h (pairs.map parentPair) b) = r
    rcases r with _ | ⟨levels, top, b'⟩ <;> rfl

/-- **The model's climb is the statement's**, on ascending nodes: the nodes reached at the top and
the bytes left. -/
theorem climbLevels_rel : ∀ (h : ℕ) (l : List NodeW) (t : TState), Ascending (l.map NodeW.toPair) →
    Option.Rel (fun (x : List NodeW × TState)
        (y : List (List (ℕ × Digest256 × Digest256)) × List (ℕ × Digest256) × Bytes) ↦
        x.1.map NodeW.toPair = y.2.1 ∧ x.2 = { t with proof := y.2.2 })
      ((Model.climbLevels h l).run t)
      (Id.run (Compile.climbLevels (m := Id) keccakF1600 h (l.map NodeW.toPair) t.proof))
  | 0, l, t, _ => .some ⟨rfl, rfl⟩
  | h + 1, l, t, hl => by
    rw [Model.climbLevels, StateT.run_bind, climbLevels_succ]
    have hlev := climbLevel_rel l t hl
    rcases hy : pairUp (l.map NodeW.toPair) t.proof with _ | ⟨pairs, b⟩
    · rw [hy] at hlev
      revert hlev
      generalize (climbLevel l).run t = x
      rintro ⟨⟩
      exact .none
    · have hasc := pairUp_ascending _ _ hl hy
      rw [hy] at hlev
      revert hlev
      generalize (climbLevel l).run t = x
      rintro ⟨⟨hups, ht1⟩⟩
      rename_i x
      obtain ⟨ups, t1⟩ := x
      simp only at hups ht1
      subst ht1
      show Option.Rel _ ((Model.climbLevels h ups).run { t with proof := b })
        (Option.map _
          (Id.run (Compile.climbLevels (m := Id) keccakF1600 h (pairs.map parentPair) b)))
      have ih := climbLevels_rel h ups { t with proof := b } (by rw [hups]; exact hasc)
      rw [hups] at ih
      revert ih
      generalize (Model.climbLevels h ups).run { t with proof := b } = x'
      generalize Id.run (Compile.climbLevels (m := Id) keccakF1600 h (pairs.map parentPair) b) = y'
      rintro (⟨hr'⟩ | _)
      · exact .some ⟨hr'.1, hr'.2⟩
      · exact .none

/-! ## The positions -/

theorem nodup_eraseDups : ∀ l : List ℕ, l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.mpr ⟨?_, nodup_eraseDups _⟩
    rw [List.mem_eraseDups, List.mem_filter]
    simp
termination_by l => l.length
decreasing_by
  have := List.length_filter_le (fun b ↦ !b == a) as
  simp only [List.length_cons]
  omega

/-- The statement's distinct positions: `eraseDups`, then sorted. -/
abbrev distinctOf (positions : List ℕ) : List ℕ :=
  positions.eraseDups.mergeSort fun a b ↦ decide (a ≤ b)

theorem pairwise_distinctOf (positions : List ℕ) : (distinctOf positions).Pairwise (· < ·) := by
  have hle := List.pairwise_mergeSort (le := fun a b : ℕ ↦ decide (a ≤ b))
    (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at *; omega)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) positions.eraseDups
  have hnd : (distinctOf positions).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_eraseDups positions)
  refine (hle.and hnd).imp fun h ↦ ?_
  simp only [decide_eq_true_eq] at h
  omega

/-- **The distinct positions by insertion are the statement's.** -/
theorem sortD_eq_distinct (qs : List UInt64) :
    (Transcript.sortD qs).map UInt64.toNat = distinctOf (qs.map UInt64.toNat) := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ?_ (pairwise_distinctOf _) fun a ↦ ?_
  · exact (List.pairwise_map.mpr ((Transcript.pairwise_sortD qs).imp fun h ↦
      UInt64.lt_iff_toNat_lt.mp h))
  · simp [List.mem_mergeSort, List.mem_eraseDups, Transcript.mem_sortD_iff]

/-- The entry at a position of a list without repeats is found there. -/
theorem find?_zipIdx {β : Type} {l : List ℕ} (hl : l.Nodup) {k : ℕ} (hk : k < l.length)
    (F : ℕ → β) :
    ((l.zipIdx.map fun p ↦ (p.1, F p.2)).find? (fun p ↦ decide (p.1 = l[k]))).map (·.2) =
      some (F k) := by
  have hfind : (l.zipIdx.map fun p ↦ (p.1, F p.2)).find? (fun p ↦ decide (p.1 = l[k])) =
      some (l[k], F k) := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp, k, by simpa using hk, by simp, fun j hj ↦ ?_⟩
    have hjl : j < l.length := by omega
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, Bool.not_eq_true',
      decide_eq_false_iff_not]
    intro he
    exact absurd ((hl.getElem_inj_iff (hi := hjl) (hj := hk)).mp he) (by omega)
  rw [hfind]
  rfl

/-- The position of an entry of an array without repeats is its index. -/
theorem findIdx?_getElem {xs : Array UInt64} (hl : xs.toList.Nodup) {k : ℕ} (hk : k < xs.size) :
    xs.findIdx? (· == xs[k]) = some k := by
  rw [Array.findIdx?_eq_some_iff_getElem]
  refine ⟨hk, by simp, fun j hj ↦ ?_⟩
  have hjl : j < xs.size := by omega
  simp only [beq_iff_eq]
  intro he
  have := (hl.getElem_inj_iff (hi := by simpa using hjl) (hj := by simpa using hk)).mp
    (by simpa using he)
  omega

/-! ## The rows -/

/-- The row of the `k`-th position read from the back of `b`, rows of `row` words: `rowBytes` of
the rows `b`. -/
abbrev rowAt (row : ℕ) (b : Bytes) (k : ℕ) : Bytes := (RowsW.mk b #[] row 0).rowBytes k

/-- Its words, as the statement reads them. -/
abbrev rowWordsAt (row : ℕ) (b : Bytes) (k : ℕ) : List K :=
  (List.range row).map fun j ↦ K.ofLane (wordAt (rowAt row b k) (8 * j))

/-- One row of `openWith`'s leaves: read from the back, the leaf `width - row` zeros then it. -/
abbrev leafStep (width row : ℕ) (acc : List (ℕ × List K) × Bytes) (q : ℕ) :
    Option (List (ℕ × List K) × Bytes) :=
  (takeRowBack row acc.2).map fun p ↦ (acc.1 ++ [(q, List.replicate (width - row) 0 ++ p.1)], p.2)

theorem rowAt_zero (row : ℕ) (b : Bytes) : rowAt row b 0 = b.drop (b.length - 8 * row) := by
  simp [rowAt, RowsW.rowBytes]

theorem rowAt_take (row : ℕ) (b : Bytes) (h : 8 * row ≤ b.length) (k : ℕ) :
    rowAt row (b.take (b.length - 8 * row)) k = rowAt row b (k + 1) := by
  simp only [rowAt, RowsW.rowBytes, List.length_take, List.take_take]
  rw [Nat.succ_mul k (8 * row)]
  generalize 8 * row = R at h ⊢
  congr 1
  · omega
  · congr 1
    omega

/-- **The leaves**: the rows read one at a time from the back are row `k` the `k`-th from the end
of the last `8 row` bytes per position. -/
theorem leaves_fold (width row : ℕ) : ∀ (l : List ℕ) (acc : List (ℕ × List K)) (b : Bytes),
    l.foldlM (leafStep width row) (acc, b) =
      if 8 * row * l.length ≤ b.length then
        some (acc ++ l.zipIdx.map (fun p ↦ (p.1, List.replicate (width - row) 0 ++
          rowWordsAt row b p.2)), b.take (b.length - 8 * row * l.length))
      else none
  | [], acc, b => by simp
  | q :: l, acc, b => by
    rw [List.foldlM_cons, leafStep, takeRowBack_eq]
    by_cases h1 : 8 * row ≤ b.length
    · simp only [h1, ↓reduceIte, Option.map_some, Option.bind_eq_bind, Option.bind_some]
      rw [leaves_fold width row l]
      have hlen : (b.take (b.length - 8 * row)).length = b.length - 8 * row := by simp
      simp only [hlen, List.length_cons, Nat.mul_add, Nat.mul_one]
      by_cases h2 : 8 * row * l.length ≤ b.length - 8 * row
      · simp only [h2, show 8 * row * l.length + 8 * row ≤ b.length by omega, ↓reduceIte]
        simp only [List.take_take, List.zipIdx_cons', List.map_cons, List.map_map,
          List.append_assoc, List.cons_append, List.nil_append, Option.some.injEq,
          Prod.mk.injEq]
        refine ⟨?_, by congr 1; omega⟩
        congr 2
        · rw [← rowAt_zero]
        · apply List.map_congr_left
          intro p _
          simp [rowAt_take row b h1]
      · simp only [h2, show ¬ 8 * row * l.length + 8 * row ≤ b.length by omega, ↓reduceIte]
    · simp only [h1, ↓reduceIte, Option.map_none, List.length_cons, Nat.mul_add, Nat.mul_one,
        show ¬ 8 * row * l.length + 8 * row ≤ b.length by omega]
      rfl

/-- The model's rows read in place in the last `8 row n` bytes are the rows read from the back of
the whole proof. -/
theorem rowBytes_block (row : ℕ) (P : Bytes) {n k : ℕ} (hn : 8 * row * n ≤ P.length) (hk : k < n)
    (pos : Array UInt64) (z : ℕ) :
    (RowsW.mk (P.drop (P.length - 8 * row * n)) pos row z).rowBytes k = rowAt row P k := by
  have hkn : k * (8 * row) + 8 * row ≤ 8 * row * n := by
    have := Nat.mul_le_mul_left (8 * row) (show k + 1 ≤ n by omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (8 * row) k] at this
    exact this
  simp only [rowAt, RowsW.rowBytes, List.length_drop, List.take_drop, List.drop_drop]
  generalize 8 * row * n = M at hn hkn ⊢
  generalize k * (8 * row) = A at hkn ⊢
  generalize 8 * row = R at hkn ⊢
  congr 1
  · omega
  · congr 1
    omega

/-- A leaf of the model's rows is the statement's: `zeros` zero words, then the row's words. -/
theorem leafAt_toList (r : RowsW) (k : ℕ) :
    (r.leafAt k).toList.map K.ofLane = List.replicate r.zeros 0 ++
      (List.range r.row).map fun j ↦ K.ofLane (wordAt (r.rowBytes k) (8 * j)) := by
  simp only [RowsW.leafAt, Array.toList_map, Array.toList_range, List.range_add, List.map_append,
    List.map_map]
  congr 1
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [RowsW.leafWord, h1]
  · apply List.map_congr_left
    intro j _
    simp [RowsW.leafWord]

/-! ## The opening -/

/-- The statement's opening, its steps named. -/
theorem openWith_eq (root : Digest256) (height width row : ℕ) (positions : List ℕ) (bytes : Bytes) :
    Id.run (openWith (m := Id) keccakF1600 root height width row positions bytes) =
      match (distinctOf positions).foldlM (leafStep width row) ([], bytes) with
      | none => none
      | some (leaves, b) =>
        match Id.run (Compile.climbLevels (m := Id) keccakF1600 height
            (leaves.map fun p ↦ (p.1, Id.run (keccak256With (m := Id) keccakF1600
              (p.2.flatMap K.toBytes)))) b) with
        | none => none
        | some (levels, top, b') =>
          if top.all (fun x ↦ decide (x.2 = root)) then
            some (positions.map (fun q ↦
              ⟨q, ((leaves.find? (·.1 = q)).map (·.2)).getD [],
                levels.zipIdx.map fun (pairs, level) ↦ siblingIn pairs (q / 2 ^ level)⟩), b')
          else none := by
  unfold openWith
  dsimp only
  generalize (distinctOf positions).foldlM (leafStep width row) ([], bytes) = F
  rcases F with _ | ⟨leaves, b⟩
  · rfl
  · show (match Id.run (Compile.climbLevels (m := Id) keccakF1600 height (Id.run (leaves.mapM _)) b)
        with | none => _ | some (levels, top, bytes) => _) = _
    rw [id_run_mapM]
    rfl

/-- The model's opening, its steps named. -/
theorem queryOpenings_run (i : ℕ) (qs : Array UInt64) (t : TState) :
    (queryOpenings i qs).run t =
      match t.roots[i]? with
      | none => none
      | some root =>
        if root.row ≤ root.width then
          if 8 * root.row * (Transcript.sortD qs.toList).length ≤ t.proof.length then
            let n := 8 * root.row * (Transcript.sortD qs.toList).length
            let rows : RowsW := ⟨t.proof.drop (t.proof.length - n),
              (Transcript.sortD qs.toList).toArray, root.row, root.width - root.row⟩
            ((climbLevels root.height ((Transcript.sortD qs.toList).zipIdx.map fun p ↦
                (⟨p.1, hashWords (rows.leafAt p.2)⟩ : NodeW))).run
              { t with proof := t.proof.take (t.proof.length - n) }).bind fun x ↦
              if x.1.all (·.digest == root.digest) then some (rows, x.2) else none
          else none
        else none := by
  unfold queryOpenings
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rcases t.roots[i]? with _ | root
  · rfl
  · simp only
    by_cases hrow : root.row ≤ root.width
    · simp only [hrow, decide_true, ↓reduceIte, Model.require, StateT.run_bind,
        List.size_toArray]
      show (Option.bind ((back _).run t) _) = _
      rw [back_run]
      by_cases hn : 8 * root.row * (Transcript.sortD qs.toList).length ≤ t.proof.length
      · simp only [hn, ↓reduceIte, Option.bind_some]
        show Option.bind _ _ = Option.bind _ _
        congr 1
        funext x
        split <;> rfl
      · simp only [hn, ↓reduceIte]
        rfl
    · simp only [hrow, decide_false, ↓reduceIte]
      rfl

section Steps

variable {β : Type}

theorem runSpec_query_none (i : ℕ) (ps : List ℕ) (k : List (List K) → VerifierProgram β)
    {s : VerifierProgramState} (hr : s.roots[i]? = none) : runSpec (.query i ps k) s = none := by
  obtain ⟨sp, proof, rs, rd⟩ := s
  simp only at hr
  simp only [runSpec, Compile.run, hr]
  rfl

theorem runSpec_query_some (i : ℕ) (ps : List ℕ) (k : List (List K) → VerifierProgram β)
    {s : VerifierProgramState} {root : Digest256} {height width row : ℕ}
    (hr : s.roots[i]? = some (root, height, width, row)) :
    runSpec (.query i ps k) s =
      match Id.run (openWith (m := Id) keccakF1600 root height width row ps s.proof) with
      | some (openings, rest) =>
        runSpec (k (openings.map (·.leaf)))
          { s with proof := rest, read :=
            { s.read with openings := s.read.openings ++ [openings] } }
      | none => none := by
  obtain ⟨sp, proof, rs, rd⟩ := s
  simp only at hr
  simp only [runSpec, Compile.run, hr]
  show (match Id.run (openWith (m := Id) keccakF1600 root height width row ps proof) with
    | some (openings, rest) => _ | none => _) = _
  rcases Id.run (openWith (m := Id) keccakF1600 root height width row ps proof) with
    _ | ⟨openings, rest⟩ <;> rfl

end Steps

/-- Each queried position's leaf, when every one is found. -/
theorem mapM_some {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ l : List α, (∀ a ∈ l, f a = some (g a)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a (by simp), mapM_some f g l fun b hb ↦ h b (by simp [hb])]
    rfl

theorem array_mapM_some {α β : Type} (f : α → Option β) (g : α → β) (xs : Array α)
    (h : ∀ a ∈ xs.toList, f a = some (g a)) : xs.mapM f = some (xs.map g) := by
  rw [Array.mapM_eq_mapM_toList, mapM_some f g _ h]
  show some (List.map g xs.toList).toArray = some (xs.map g)
  rw [← Array.toList_inj.mp (by simp : (List.map g xs.toList).toArray.toList = (xs.map g).toList)]

namespace Sim

/-- **The model's opening, then each query's leaf, is the statement's query.** -/
theorem queryLeavesSized (i : ℕ) (qs : Array UInt64) :
    Sim (do let rows ← Model.queryOpenings i qs; Model.liftOpt (qs.mapM rows.leaf))
      (VerifierProgram.queryOpenings i (qs.toList.map UInt64.toNat))
      fun a b ↦ a.toList.map (·.toList.map K.ofLane) = b ∧ a.size = qs.size := by
  intro t s h
  rw [StateT.run_bind, queryOpenings_run, VerifierProgram.queryOpenings]
  rcases hr : t.roots[i]? with _ | root
  · rw [runSpec_query_none _ _ _ (by rw [h.roots_getElem?, hr]; rfl)]
    exact .none
  have hrow : root.row ≤ root.width := h.rowLe root (Array.mem_toList_iff.mpr
    (Array.mem_of_getElem? hr))
  have hs : s.roots[i]? = some (root.digest, root.height, root.width, root.row) := by
    rw [h.roots_getElem?, hr]; rfl
  simp only [hrow, ↓reduceIte]
  rw [runSpec_query_some _ _ _ hs, openWith_eq, ← h.proof, ← sortD_eq_distinct, leaves_fold,
    List.length_map]
  by_cases hn : 8 * root.row * (Transcript.sortD qs.toList).length ≤ t.proof.length
  swap
  · simp only [hn, ↓reduceIte]
    exact .none
  simp only [hn, ↓reduceIte, List.nil_append]
  generalize hL : Transcript.sortD qs.toList = L at hn ⊢
  have hLasc : L.Pairwise (· < ·) := hL ▸ Transcript.pairwise_sortD qs.toList
  have hLnat : (L.map UInt64.toNat).Pairwise (· < ·) :=
    List.pairwise_map.mpr (hLasc.imp fun h ↦ UInt64.lt_iff_toNat_lt.mp h)
  generalize hP : t.proof = P at hn ⊢
  set rows : RowsW := ⟨P.drop (P.length - 8 * root.row * L.length), L.toArray, root.row,
    root.width - root.row⟩ with hrows
  have hleafk : ∀ k < L.length, List.replicate (root.width - root.row) 0 ++
      rowWordsAt root.row P k = (rows.leafAt k).toList.map K.ofLane := by
    intro k hk
    rw [leafAt_toList, hrows]
    simp only
    rw [rowBytes_block root.row P hn hk]
  set leavesM : List NodeW := L.zipIdx.map fun p ↦ ⟨p.1, hashWords (rows.leafAt p.2)⟩
    with hleavesM
  have hnodes : ((L.map UInt64.toNat).zipIdx.map fun p ↦
      (p.1, List.replicate (root.width - root.row) 0 ++ rowWordsAt root.row P p.2)).map (fun p ↦ (p.1, Id.run (keccak256With (m := Id)
        keccakF1600 (p.2.flatMap K.toBytes)))) = leavesM.map NodeW.toPair := by
    apply List.ext_getElem (by simp [hleavesM])
    intro k h1 h2
    simp only [List.length_map, List.length_zipIdx] at h1
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, hleavesM, NodeW.toPair,
      hleafk k h1, hashWords_eq]
    rfl
  have hasc : Ascending (leavesM.map NodeW.toPair) := by
    have : (leavesM.map NodeW.toPair).map Prod.fst = L.map UInt64.toNat := by
      apply List.ext_getElem (by simp [hleavesM])
      intro k h1 h2
      simp [hleavesM, NodeW.toPair]
    rw [Ascending, this]
    exact hLnat
  rw [hnodes]
  have hcl := climbLevels_rel root.height leavesM
    { t with proof := P.take (P.length - 8 * root.row * L.length) } hasc
  simp only at hcl
  revert hcl
  generalize (Model.climbLevels root.height leavesM).run
    { t with proof := P.take (P.length - 8 * root.row * L.length) } = x
  generalize Id.run (Compile.climbLevels (m := Id) keccakF1600 root.height
    (leavesM.map NodeW.toPair) (P.take (P.length - 8 * root.row * L.length))) = y
  rintro (⟨⟨hx1, hx2⟩⟩ | _)
  swap
  · exact .none
  rename_i x y
  obtain ⟨top, t2⟩ := x
  obtain ⟨levels, top', b'⟩ := y
  simp only at hx1 hx2
  subst hx1 hx2
  have hall : ((top.map NodeW.toPair).all fun x ↦ decide (x.2 = root.digest)) =
      top.all (·.digest == root.digest) := by
    simp only [List.all_map, Function.comp_def, NodeW.toPair]
    congr 1
    funext x
    by_cases hx : x.digest = root.digest <;> simp [hx]
  simp only [Option.bind_some]
  rw [hall]
  by_cases hc : (top.all fun x ↦ x.digest == root.digest) = true
  swap
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact .none
  simp only [hc, ↓reduceIte]
  rw [runSpec_ret]
  have hnd : L.toArray.toList.Nodup := by
    rw [List.toList_toArray]
    exact hLasc.imp fun h e ↦ by subst e; exact UInt64.lt_irrefl _ h
  have hndn : (L.map UInt64.toNat).Nodup := hLnat.imp fun h ↦ Nat.ne_of_lt h
  have hidx : ∀ q ∈ qs.toList, ∃ k, ∃ hk : k < L.length, L[k] = q := fun q hq ↦
    List.mem_iff_getElem.mp (hL ▸ Transcript.mem_sortD_iff.mpr hq)
  have hW := array_mapM_some rows.leaf
    (fun q ↦ rows.leafAt ((rows.positions.findIdx? (· == q)).getD 0)) qs fun q hq ↦ by
      obtain ⟨k, hk, rfl⟩ := hidx q hq
      have := findIdx?_getElem hnd (k := k) (by simpa using hk)
      simp only [List.getElem_toArray] at this
      simp [RowsW.leaf, hrows, this]
  show Option.Rel _ ((Model.liftOpt (qs.mapM rows.leaf)).run _) _
  rw [hW]
  refine .some ⟨⟨?_, by simp⟩, ⟨h.sponge, rfl, h.roots, h.rowLe⟩⟩
  simp only [Array.toList_map, List.map_map]
  apply List.map_congr_left
  intro q hq
  obtain ⟨k, hk, rfl⟩ := hidx q hq
  have h1 := findIdx?_getElem hnd (k := k) (by simpa using hk)
  simp only [List.getElem_toArray] at h1
  have h2 := find?_zipIdx hndn (k := k) (by simpa using hk)
    (fun k ↦ List.replicate (root.width - root.row) 0 ++ rowWordsAt root.row P k)
  simp only [List.getElem_map] at h2
  simp only [Function.comp_apply, hrows, h1, Option.getD_some, h2]
  exact (hleafk k hk).symm

/-- The model's queried leaves, in the statement's query order. -/
theorem queryLeaves (i : ℕ) (qs : Array UInt64) :
    Sim (do let rows ← Model.queryOpenings i qs; Model.liftOpt (qs.mapM rows.leaf))
      (VerifierProgram.queryOpenings i (qs.toList.map UInt64.toNat))
      fun a b ↦ a.toList.map (·.toList.map K.ofLane) = b :=
  (queryLeavesSized i qs).mono fun _ _ h ↦ h.1

end Sim

end NativeVm.Equiv
