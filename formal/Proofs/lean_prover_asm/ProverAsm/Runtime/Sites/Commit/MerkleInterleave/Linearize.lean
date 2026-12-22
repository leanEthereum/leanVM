module

public import ProverAsm.Runtime.Sites.Commit.MerkleInterleave.Run

/-!
# The deep pass's absorbs are linearizable

The Merkle builder's absorbs run inside the deep pass's claims (`Commit/Merkle.lean`): task `i` of a
dispatch absorbs block `first + i`, in the atomic steps of `absorbStep` (`claimSteps`, `130` steps a
task, a finished task's extra steps doing nothing). The claims are not race-free: a unit's last
arrival climbs nodes the other arrivals wrote. They are linearizable (`Linearizable`, with `Pre`
the start of a dispatch and `Same` the same builder): every interleaving of the workers' steps ends
with the builder of the claims run whole in index order (`linearizable`), which is `absorbAll` over
the dispatch's blocks in index order (`interleaved_absorbAll`), so a dispatch over every block of a
new builder finishes to `buildTreeM`'s tree (`interleaved_finish`). A dispatch's end starts the next,
its blocks begun and the others untouched (`interleaved_run`), so two dispatches over disjoint halves
of the blocks finish to the same tree (`interleaved_finish₂`, `encode_lane_major`).

**The memory-model assumption** (`TCB-runtime.md`): the steps run one at a time on one store. The
lock-prefixed read-modify-writes on the units' counters (`Progress::arrive`'s `fetch_add`,
`crates/prover/pcs/src/merkle.rs:287-289`) are totally ordered (x86-TSO), and every conflicting
non-atomic access is ordered by their release-acquire chain: a task writes only its own block's
nodes and its own groups' parents (`Nodes::level_mut`, `merkle.rs:211`; `climb`, `merkle.rs:222`),
before its `AcqRel` arrival; the only reads of another task's nodes are the climb of a unit by its
last arrival (`complete`, `merkle.rs:125-141`), whose `fetch_add` reads the counter that every
earlier arrival at the unit released, so the other arrivals' writes happen before it.
-/

namespace ProverAsm.Runtime

open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder LeanVM.Parameters LeanVM.Semantics
  LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

@[expose] public section

/-! ## Interleavings -/

/-- An interleaving of lists mapped by `f` is the map of an interleaving of the lists. -/
theorem Interleaving.of_map {α β : Type} (f : α → β) {ls : List (List α)} {ι : List β}
    (h : Interleaving (ls.map (List.map f)) ι) : ∃ ι', Interleaving ls ι' ∧ ι = ι'.map f := by
  generalize hm : ls.map (List.map f) = M at h
  induction h generalizing ls with
  | nil hall =>
    subst hm
    exact ⟨[], .nil fun l hl ↦ List.map_eq_nil_iff.mp (hall _ (List.mem_map.mpr ⟨l, hl, rfl⟩)), rfl⟩
  | @step M ι i x rest hi _ ih =>
    subst hm
    rw [List.getElem?_map] at hi
    cases hl : ls[i]? with
    | none => rw [hl] at hi; cases hi
    | some l =>
      rw [hl] at hi
      cases l with
      | nil => cases hi
      | cons y r =>
        simp only [Option.map_some, List.map_cons, Option.some.injEq, List.cons.injEq] at hi
        obtain ⟨hy, hr⟩ := hi
        obtain ⟨ι', h', e⟩ := ih (ls := ls.set i r) (by rw [List.map_set, hr])
        exact ⟨y :: ι', .step i hl h', by rw [e, ← hy]; rfl⟩

theorem flatten_set_perm {α : Type} : ∀ (ls : List (List α)) (i : Nat) (l' : List α),
    i < ls.length → (ls.set i l').flatten.Perm (l' ++ (ls.set i []).flatten)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | a :: ls, 0, l', _ => by simp
  | a :: ls, i + 1, l', h => by
    simp only [List.set_cons_succ, List.flatten_cons]
    refine ((flatten_set_perm ls i l' (by simpa using h)).append_left a).trans ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

/-- **An interleaving is a permutation of the lists' elements.** -/
theorem Interleaving.perm {α : Type} {ls : List (List α)} {ι : List α} (h : Interleaving ls ι) :
    ι.Perm ls.flatten := by
  induction h with
  | nil hall =>
    have e := List.flatten_eq_nil_iff.mpr hall
    rw [e]
  | @step ls ι i x rest hi _ ih =>
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi
    have e : ls.set i (x :: rest) = ls := by rw [← hget, List.set_getElem_self]
    have h1 := flatten_set_perm ls i rest hlt
    have h2 := flatten_set_perm ls i (x :: rest) hlt
    rw [e] at h2
    exact ((ih.trans h1).cons x).trans h2.symm

theorem filter_append_perm_or {α : Type} (p q : α → Bool) (hpq : ∀ a, ¬ (p a = true ∧ q a = true)) :
    ∀ l : List α, (l.filter p ++ l.filter q).Perm (l.filter fun a ↦ p a || q a)
  | [] => .nil
  | a :: l => by
    have ih := filter_append_perm_or p q hpq l
    by_cases hp : p a = true
    · have hq : q a = false := by
        cases h : q a
        · rfl
        · exact absurd ⟨hp, h⟩ (hpq a)
      rw [List.filter_cons_of_pos hp, List.filter_cons_of_neg (by simp [hq]),
        List.filter_cons_of_pos (by simp [hp])]
      exact ih.cons a
    · by_cases hq : q a = true
      · rw [List.filter_cons_of_neg hp, List.filter_cons_of_pos hq,
          List.filter_cons_of_pos (by simp [hq])]
        exact List.perm_middle.trans (ih.cons a)
      · rw [List.filter_cons_of_neg hp, List.filter_cons_of_neg hq,
          List.filter_cons_of_neg (by simp [hp, hq])]
        exact ih

/-- The workers' claims together are the claims of workers below `T`. -/
theorem workers_perm (cs : List Claim) : ∀ T : Nat,
    ((List.range T).flatMap fun w ↦ cs.filter (·.worker == w)).Perm
      (cs.filter fun c ↦ decide (c.worker < T))
  | 0 => by simp
  | T + 1 => by
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine ((workers_perm cs T).append_right _).trans ?_
    refine (filter_append_perm_or _ _ (fun c ⟨h1, h2⟩ ↦ by simp at h1 h2; omega) cs).trans ?_
    rw [List.filter_congr fun c _ ↦ by
      show (decide (c.worker < T) || c.worker == T) = decide (c.worker < T + 1)
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
      omega]

/-! ## The claims' steps -/

/-- The tasks whose steps a claim takes: task `i` absorbs block `first + i`, in `130` steps. -/
def claimLabels (first : Nat) (c : Claim) : List Nat :=
  (claimTasks c).flatMap fun i ↦ List.replicate 130 (first + i)

theorem nodup_map_add (first : Nat) {l : List Nat} (hl : l.Nodup) : (l.map (first + ·)).Nodup :=
  List.Pairwise.map _ (fun _ _ h e ↦ h (by simpa using e)) hl

theorem count_le_one_of_nodup (a : Nat) : ∀ {l : List Nat}, l.Nodup → l.count a ≤ 1
  | [], _ => Nat.zero_le _
  | b :: l, h => by
    obtain ⟨hb, hl⟩ := List.nodup_cons.mp h
    rw [List.count_cons]
    by_cases hba : b = a
    · subst hba
      rw [List.count_eq_zero_of_not_mem hb]; simp
    · have := count_le_one_of_nodup a hl
      simp [hba]; omega

namespace Ctx

variable (cx : Ctx)

/-- A claim's steps. -/
def claimSteps (first : Nat) (c : Claim) : List (Conf → Conf) :=
  (claimLabels first c).map cx.advStep

variable {cx}

theorem runSteps_map : ∀ (ℓ : List Nat) (x : Conf), runSteps (ℓ.map cx.advStep) x = cx.runLabels ℓ x
  | [], _ => rfl
  | t :: ℓ, x => runSteps_map ℓ (cx.advStep t x)

theorem count_labels (first t : Nat) : ∀ l : List Nat,
    (l.flatMap fun i ↦ List.replicate 130 (first + i)).count t = 130 * (l.map (first + ·)).count t
  | [] => rfl
  | i :: l => by
    rw [List.flatMap_cons, List.count_append, List.count_replicate, count_labels first t l,
      List.map_cons, List.count_cons]
    by_cases h : first + i = t <;> simp [h] <;> omega

theorem labels_count (first : Nat) {l : List Nat} (hl : l.Nodup) (t : Nat) :
    (l.flatMap fun i ↦ List.replicate 130 (first + i)).count t = 0 ∨
      129 ≤ (l.flatMap fun i ↦ List.replicate 130 (first + i)).count t := by
  rw [count_labels]
  have := count_le_one_of_nodup t (nodup_map_add first hl)
  omega

/-- The claims' steps, run in an order of a tiling, are their tasks' steps in index order. -/
theorem tiling_labels {first T c n : Nat} {cs : List Claim} (ht : Tiles T c n cs) :
    cs.flatMap (claimLabels first) =
      (List.range' c (n - c)).flatMap fun i ↦ List.replicate 130 (first + i) := by
  rw [← ht.flatMap_tasks, List.flatMap_assoc]
  rfl

/-- An interleaving of the claims' steps is the steps of a permutation of their tasks' labels. -/
theorem interleaving_labels {first T c n : Nat} {cs : List Claim} (ht : Tiles T c n cs)
    {ι : List (Conf → Conf)} (hι : Interleaving (workerSteps (cx.claimSteps first) T cs) ι) :
    ∃ ι' : List Nat, ι = ι'.map cx.advStep ∧ ι'.Perm (cs.flatMap (claimLabels first)) := by
  have hw : workerSteps (cx.claimSteps first) T cs =
      ((List.range T).map fun w ↦ (cs.filter (·.worker == w)).flatMap (claimLabels first)).map
        (List.map cx.advStep) := by
    simp only [workerSteps, List.map_map, Function.comp_def, List.map_flatMap]
    rfl
  rw [hw] at hι
  obtain ⟨ι', hι', rfl⟩ := Interleaving.of_map _ hι
  have hp : ι'.Perm (cs.flatMap (claimLabels first)) := by
    refine hι'.perm.trans ?_
    show ((List.range T).flatMap fun w ↦ (cs.filter (·.worker == w)).flatMap (claimLabels first)).Perm _
    rw [← List.flatMap_assoc]
    refine ((workers_perm cs T).flatMap_right _).trans ?_
    rw [List.filter_eq_self.mpr fun k hk ↦ by simpa using ht.worker_lt k hk]
  exact ⟨ι', rfl, hp⟩

/-- **Every interleaving ends with the builder of the claims in index order**, from a dispatch's
start. -/
theorem interleaving_eq {first T c n : Nat} {cs : List Claim} (ht : Tiles T c n cs) {ι : List (Conf → Conf)}
    (hι : Interleaving (workerSteps (cx.claimSteps first) T cs) ι) {x : Conf} (hx : cx.Pre x) :
    (runSteps ι x).1 = (cx.runLabels (cs.flatMap (claimLabels first)) x).1 := by
  obtain ⟨ι', rfl, hp⟩ := interleaving_labels ht hι
  rw [runSteps_map]
  refine runLabels_perm hx hp fun t ↦ ?_
  rw [hp.count_eq, tiling_labels ht]
  exact labels_count first (List.nodup_range' 1 (by decide)) t

/-- **The deep pass's absorbs are linearizable**: from a dispatch's start, every interleaving of the
workers' steps, for every tiling, ends with the builder of the claims run whole in index order. -/
theorem linearizable (first T : Nat) :
    Linearizable cx.Pre (fun a b ↦ a.1 = b.1) (cx.claimSteps first)
      (fun c ↦ runSteps (cx.claimSteps first c)) T := by
  refine ⟨fun _ _ ↦ rfl, fun c n cs ht ι hι d hd ↦ ⟨cs, List.Perm.refl cs, ?_⟩⟩
  show (runSteps ι d).1 = _
  rw [interleaving_eq ht hι hd, ← runSteps_flatMap (fun _ _ ↦ rfl) cs d]
  show _ = (runSteps (cs.flatMap fun c ↦ (claimLabels first c).map cx.advStep) d).1
  rw [← List.map_flatMap, runSteps_map]

/-! ## The builder they leave -/

theorem runLabels_runTrace : ∀ (ℓ : List Nat) (st : Builder) (pcs : Nat → AbsorbPc),
    cx.runLabels ℓ (st, pcs) = runTrace cx.π ℓ pcs st
  | [], _, _ => rfl
  | _ :: ℓ, _, _ => runLabels_runTrace ℓ _ _

/-- **Every interleaving leaves `absorbAll` over the dispatch's blocks in index order**, from a
dispatch's start whose blocks `first + i`, `c ≤ i < n`, are not absorbed yet. -/
theorem interleaved_absorbAll {first T c n : Nat} {cs : List Claim} (ht : Tiles T c n cs)
    {ι : List (Conf → Conf)} (hι : Interleaving (workerSteps (cx.claimSteps first) T cs) ι)
    {x : Conf} {B0 : Nat → Bool} {φ0 : Nat → Nat → GS} (hR : cx.Run x B0 (fun _ ↦ 0) B0 φ0)
    (hblk : ∀ i, c ≤ i → i < n → first + i < cx.G0 ∧ B0 (first + i) = false) :
    (runSteps ι x).1 =
      absorbAll cx.π cx.sh.b cx.rows ((List.range' c (n - c)).map (first + ·)) x.1 := by
  rw [interleaving_eq ht hι ⟨B0, φ0, hR⟩, tiling_labels ht]
  have e : ((List.range' c (n - c)).flatMap fun i ↦ List.replicate 130 (first + i)) =
      ((List.range' c (n - c)).map (first + ·)).flatMap fun k ↦ List.replicate 130 k := by
    rw [List.flatMap_map]
  obtain ⟨st, pcs⟩ := x
  rw [e, runLabels_runTrace]
  refine runTrace_sequential cx.π cx.sh.b cx.rows _ pcs st
    (nodup_map_add first (List.nodup_range' 1 (by decide))) fun k hk ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
  have hi' := List.mem_range'_1.mp hi
  obtain ⟨h1, h2⟩ := hblk i hi'.1 (by omega)
  exact hR.fresh _ h1 (by rw [hR.bdef]; simp [h2])

/-! ## Dispatches one after the other -/

/-- **A dispatch's end starts the next**: from a dispatch's start with the blocks `B0` begun, every
interleaving of a dispatch over the tasks `[0, n)` (blocks `first + i`) ends at a dispatch's start
with those blocks begun too. Steps of a task touch no other task's place, so a block that no task of
the dispatch absorbs is still unabsorbed. -/
theorem interleaved_run {first T n : Nat} {cs : List Claim} (ht : Tiles T 0 n cs)
    {ι : List (Conf → Conf)} (hι : Interleaving (workerSteps (cx.claimSteps first) T cs) ι)
    {x : Conf} {B0 : Nat → Bool} {φ0 : Nat → Nat → GS} (hR : cx.Run x B0 (fun _ ↦ 0) B0 φ0) :
    ∃ φ1, cx.Run (runSteps ι x)
      (fun t ↦ B0 t || (decide (t < cx.G0) && decide (t ∈ (List.range n).map (first + ·))))
      (fun _ ↦ 0)
      (fun t ↦ B0 t || (decide (t < cx.G0) && decide (t ∈ (List.range n).map (first + ·)))) φ1 := by
  obtain ⟨ι', rfl, hp⟩ := interleaving_labels ht hι
  obtain ⟨B1, φ1, h1⟩ := Run.steps ι' hR
  have hcnt : ∀ t, ι'.count t = 130 * ((List.range n).map (first + ·)).count t := by
    intro t
    rw [hp.count_eq, tiling_labels ht, count_labels, Nat.sub_zero, ← List.range_eq_range']
  have hle : ∀ t, ((List.range n).map (first + ·)).count t ≤ 1 :=
    fun t ↦ count_le_one_of_nodup t (nodup_map_add first List.nodup_range)
  have hB1 : B1 = fun t ↦ B0 t || (decide (t < cx.G0) &&
      decide (t ∈ (List.range n).map (first + ·))) := by
    funext t
    rw [h1.bdef t, hcnt t]
    have hm : t ∈ (List.range n).map (first + ·) ↔ 0 < ((List.range n).map (first + ·)).count t :=
      List.count_pos_iff.symm
    congr 2
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, hm]
    omega
  subst hB1
  rw [runSteps_map]
  exact ⟨φ1, h1.restart (h1.quiescent fun t ↦ by
    rw [Nat.zero_add, hcnt t]; have := hle t; omega)⟩

theorem absorbAll_append (l l' : List Nat) (st : Builder) :
    absorbAll cx.π cx.sh.b cx.rows (l ++ l') st =
      absorbAll cx.π cx.sh.b cx.rows l' (absorbAll cx.π cx.sh.b cx.rows l st) := by
  unfold absorbAll; rw [List.foldl_append]

/-- `[0, n)`'s tasks as `interleaved_absorbAll` names them. -/
theorem range'_zero_map (first n : Nat) :
    (List.range' 0 (n - 0)).map (first + ·) = (List.range n).map (first + ·) := by
  rw [Nat.sub_zero, ← List.range_eq_range']

/-- **Two dispatches one after the other, over disjoint halves of the blocks, finish to
`buildTreeM`'s tree** (`encode_lane_major`'s two halves of the cosets in one half-size buffer, one
deep pass each), whatever the tilings and interleavings: the first dispatch's tasks absorb the blocks
`first₁ + i`, `i < n₁`, the second's `first₂ + i`, `i < n₂`, and together they are every block once. -/
theorem interleaved_finish₂ (rowWords dataWords leafWords : Nat)
    (hcut : (Builder.new (2 ^ cx.sh.h) rowWords dataWords leafWords cx.sh.lanes).cut = cx.sh.c)
    (hlh : cx.lh = LeafHasher.new (8 * rowWords) (8 * dataWords) (8 * leafWords))
    (hcutb : cutFrom ≤ 2 ^ cx.sh.h → cutLevels ≤ cx.sh.b)
    {first₁ first₂ n₁ n₂ T₁ T₂ : Nat}
    (hcover : ((List.range n₁).map (first₁ + ·) ++ (List.range n₂).map (first₂ + ·)).Perm
      (List.range cx.G0))
    {cs₁ cs₂ : List Claim} (ht₁ : Tiles T₁ 0 n₁ cs₁) (ht₂ : Tiles T₂ 0 n₂ cs₂)
    {ι₁ ι₂ : List (Conf → Conf)}
    (hι₁ : Interleaving (workerSteps (cx.claimSteps first₁) T₁ cs₁) ι₁)
    (hι₂ : Interleaving (workerSteps (cx.claimSteps first₂) T₂ cs₂) ι₂) :
    ∃ t, (runSteps ι₂ (runSteps ι₁ (Builder.new (2 ^ cx.sh.h) rowWords dataWords leafWords
        cx.sh.lanes, cx.initPcs))).1.finish = some t ∧
      t.root = (Id.run (buildTreeM (m := Id) cx.π cx.sh.h cx.word)).root ∧
      ∀ j i, (Builder.new (2 ^ cx.sh.h) rowWords dataWords leafWords cx.sh.lanes).cut ≤ j →
        j ≤ cx.sh.h → i < 2 ^ (cx.sh.h - j) →
        t.node j i = ((Id.run (buildTreeM (m := Id) cx.π cx.sh.h cx.word)).levels.getD j #[]).getD i
          default := by
  have hR := run_new (cx := cx) rowWords dataWords leafWords hcut hlh
  have hnd := hcover.nodup_iff.mpr List.nodup_range
  have hin : ∀ k, k ∈ (List.range n₁).map (first₁ + ·) ++ (List.range n₂).map (first₂ + ·) →
      k < cx.G0 := fun k hk ↦ List.mem_range.mp (hcover.subset hk)
  have hmem₁ : ∀ i, i < n₁ → first₁ + i ∈ (List.range n₁).map (first₁ + ·) :=
    fun i hi ↦ List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have hmem₂ : ∀ i, i < n₂ → first₂ + i ∈ (List.range n₂).map (first₂ + ·) :=
    fun i hi ↦ List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  -- The first dispatch, from the new builder.
  have hd₁ := interleaved_absorbAll ht₁ hι₁ hR fun i _ hi ↦
    ⟨hin _ (List.mem_append_left _ (hmem₁ i (by omega))), rfl⟩
  obtain ⟨φ₁, hR₁⟩ := interleaved_run (first := first₁) ht₁ hι₁ hR
  -- The second's blocks are not the first's.
  have hd₂ := interleaved_absorbAll ht₂ hι₂ hR₁ fun i _ hi ↦ by
    have hk := hmem₂ i (by omega)
    refine ⟨hin _ (List.mem_append_right _ hk), ?_⟩
    have hnot : first₂ + i ∉ (List.range n₁).map (first₁ + ·) :=
      fun h ↦ (List.nodup_append.mp hnd).2.2 _ h _ hk rfl
    simp [hnot]
  rw [hd₂, hd₁, range'_zero_map, range'_zero_map, ← absorbAll_append]
  refine absorbAll_finish (π := cx.π) rowWords dataWords leafWords cx.rows _ cx.word cx.sh.lanes_pos
    cx.sh.lanes_le cx.sh.h_le cx.sh.b_le_h hcutb hcover cx.rows_len fun k hk i hi ↦ ?_
  rw [← hlh]
  exact cx.leaf k (List.mem_range.mp (hcover.subset hk)) i hi

/-- **A dispatch over every block of a new builder finishes to `buildTreeM`'s tree**, whatever the
interleaving: the builder that `MerkleBuilder::new` makes, each block's rows hashing to the
specification's leaves of `word`. -/
theorem interleaved_finish (rowWords dataWords leafWords : Nat)
    (hcut : (Builder.new (2 ^ cx.sh.h) rowWords dataWords leafWords cx.sh.lanes).cut = cx.sh.c)
    (hlh : cx.lh = LeafHasher.new (8 * rowWords) (8 * dataWords) (8 * leafWords))
    (hcutb : cutFrom ≤ 2 ^ cx.sh.h → cutLevels ≤ cx.sh.b)
    {T : Nat} {cs : List Claim} (ht : Tiles T 0 cx.G0 cs) {ι : List (Conf → Conf)}
    (hι : Interleaving (workerSteps (cx.claimSteps 0) T cs) ι) :
    ∃ t, (runSteps ι (Builder.new (2 ^ cx.sh.h) rowWords dataWords leafWords cx.sh.lanes,
        cx.initPcs)).1.finish = some t ∧
      t.root = (Id.run (buildTreeM (m := Id) cx.π cx.sh.h cx.word)).root ∧
      ∀ j i, (Builder.new (2 ^ cx.sh.h) rowWords dataWords leafWords cx.sh.lanes).cut ≤ j →
        j ≤ cx.sh.h → i < 2 ^ (cx.sh.h - j) →
        t.node j i = ((Id.run (buildTreeM (m := Id) cx.π cx.sh.h cx.word)).levels.getD j #[]).getD i
          default := by
  have hR := run_new (cx := cx) rowWords dataWords leafWords hcut hlh
  rw [interleaved_absorbAll (first := 0) ht hι hR fun i _ hi ↦ ⟨by simpa using hi, rfl⟩]
  have hperm : ((List.range' 0 (cx.G0 - 0)).map (0 + ·)).Perm (List.range (2 ^ (cx.sh.h - cx.sh.b))) := by
    have e : ((List.range' 0 (cx.G0 - 0)).map (0 + ·)) = List.range (2 ^ (cx.sh.h - cx.sh.b)) := by
      rw [Nat.sub_zero, ← List.range_eq_range']
      simp [G0]
    rw [e]
  refine absorbAll_finish (π := cx.π) rowWords dataWords leafWords cx.rows _ cx.word cx.sh.lanes_pos
    cx.sh.lanes_le cx.sh.h_le cx.sh.b_le_h hcutb hperm cx.rows_len fun k hk i hi ↦ ?_
  rw [← hlh]
  exact cx.leaf k (List.mem_range.mp (hperm.subset hk)) i hi

end Ctx

end

end ProverAsm.Runtime
