/-
  LeanVM.Guest.B1.Pcs.CapPushes

  The honest prover's cap pushes, where they lie in memory, are a cap `pcs_cap` accepts.
-/

module

public import LeanVM.Guest.B1.Pcs.CapHonest

/-!
# The honest cap pushes in memory

The statement's prover pushes a level's cap as two entries (`Prover.pcsCapPushes`): the nodes'
cells, level by level from the root (`pcs_caps`), and the flags of the levels below the root
(`pcs_cap_active`). `pcs_cap_hints` writes the first from the cell `3` of `cap` and the second from
the cell `2` of `flags`, so the node `i` of the level `c` lies at the cells of the node `2^c + i`.

* `capCellsOf`, `capFlagsOf`, `pcsCapPushes_eq`: the two entries, with their lengths
  (`length_capCellsOf`, `length_capFlagsOf`), the sizes `pcs_cap_hints` hints;
* `capLeafCells`, `capLeafFlags`: the entries' last blocks, the cap's leaves and their flags, which
  the queries' paths read (`capCellsOf_leaves`, `capFlagsOf_leaves`);
* `queryPushes`, `pcsLevelHints_eq`: a level's pushes are its cap's, then its queries';
* `readsAt_flatMap_range`: blocks one after another in memory, each at its offset;
* **`capMem_of_pushes`**: the entries in memory, with the root's flag, are `CapMem` of the
  labelling a walk's openings give;
* **`pcs_cap_of_pushes`**: so `pcs_cap`'s relation holds on them.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs

@[expose] public section

/-! ## The entries -/

/-- **The `pcs_caps` entry** of a cap of `cd` levels in a tree of `height` levels, from the opened
queries' openings: the three cells of each node, the root then each level below it, a level's nodes
by index. -/
def capCellsOf (height cd : ℕ) (ops : List Opening) : List E :=
  (List.range (cd + 1)).flatMap fun c ↦
    (List.range (2 ^ c)).flatMap fun i ↦
      Prover.pcsNodeCells (Prover.pcsCapNode height ops (height - c) i)

/-- **The `pcs_cap_active` entry**: the flags of the levels below the root, in the same order, `1`
where a path passes. -/
def capFlagsOf (height cd : ℕ) (ops : List Opening) : List E :=
  (List.range' 1 cd).flatMap fun c ↦
    (List.range (2 ^ c)).map fun i ↦ if Prover.pcsCapFlag ops (height - c) i then 1 else 0

/-- **The cap's leaves' cells**: the last block of the `pcs_caps` entry, the nodes of the level
`cd` below the root. -/
def capLeafCells (height cd : ℕ) (ops : List Opening) : List E :=
  (List.range (2 ^ cd)).flatMap fun x ↦
    Prover.pcsNodeCells (Prover.pcsCapNode height ops (height - cd) x)

/-- **The cap's leaves' flags**: the last block of the `pcs_cap_active` entry. -/
def capLeafFlags (height cd : ℕ) (ops : List Opening) : List E :=
  (List.range (2 ^ cd)).map fun x ↦ if Prover.pcsCapFlag ops (height - cd) x then 1 else 0

/-- **The pushes of a level's queries**, after its cap's: each opened query's, in the order of the
positions, in a tree of `depth` levels. -/
def queryPushes (first : Bool) (depth : ℕ) (openings : List Opening) : List (String × List E) :=
  (Prover.pcsOpenedQueries openings).zipIdx.flatMap fun (p, place) ↦
    Prover.pcsQueryPushes first (depth - Prover.pcsCapDepth depth)
      ((Prover.pcsOpenedQueries openings).map (·.1.leafIndex)) place p

/-- **A level's pushes are its cap's, then its queries'**, the tree's depth its openings' paths'
length. -/
theorem pcsLevelHints_eq (first : Bool) {depth : ℕ} {openings : List Opening}
    (hd : (openings.head?.map (·.path.length)).getD 0 = depth) :
    Prover.pcsLevelHints first openings =
      Prover.pcsCapPushes depth ((Prover.pcsOpenedQueries openings).map (·.1)) ++
        queryPushes first depth openings := by
  subst hd
  rfl

/-- The statement's cap pushes are these two entries, at the cap's depth. -/
theorem pcsCapPushes_eq (height : ℕ) (ops : List Opening) :
    Prover.pcsCapPushes height ops =
      [("pcs_caps", capCellsOf height (Prover.pcsCapDepth height) ops),
        ("pcs_cap_active", capFlagsOf height (Prover.pcsCapDepth height) ops)] := rfl

/-! ## Blocks in memory -/

/-- The length of blocks one after another, by the offsets `off` of their starts. -/
theorem length_flatMap_range_off {F : ℕ → List E} {off : ℕ → ℕ} (h0 : off 0 = 0) :
    ∀ n, (∀ c < n, off (c + 1) = off c + (F c).length) →
      ((List.range n).flatMap F).length = off n
  | 0, _ => h0.symm
  | n + 1, hs => by
    rw [List.range_succ, List.flatMap_append, List.length_append,
      length_flatMap_range_off h0 n (fun c hc ↦ hs c (Nat.lt_succ_of_lt hc)),
      hs n (Nat.lt_succ_self n)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- **Blocks one after another in memory**: the block `c` lies at the offset `off c`, the sum of
the lengths before it. -/
theorem readsAt_flatMap_range {rd : Reader} {p : E} {F : ℕ → List E} {off : ℕ → ℕ}
    (h0 : off 0 = 0) :
    ∀ {n : ℕ}, (∀ c < n, off (c + 1) = off c + (F c).length) →
      ReadsAt rd p ((List.range n).flatMap F) → ∀ c < n, ReadsAt rd (p * gen ^ off c) (F c)
  | 0, _, _, c, hc => absurd hc (Nat.not_lt_zero c)
  | n + 1, hs, h, c, hc => by
    have hs' : ∀ c < n, off (c + 1) = off c + (F c).length :=
      fun c hc ↦ hs c (Nat.lt_succ_of_lt hc)
    rw [List.range_succ, List.flatMap_append, readsAt_append,
      length_flatMap_range_off h0 n hs'] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | rfl
    · exact readsAt_flatMap_range h0 hs' h.1 c hlt
    · simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using h.2

/-! ## The entries' blocks -/

/-- The nodes of the level `c` take three cells each. -/
private theorem length_capLevel (height : ℕ) (ops : List Opening) (c : ℕ) :
    ((List.range (2 ^ c)).flatMap fun i ↦
      Prover.pcsNodeCells (Prover.pcsCapNode height ops (height - c) i)).length = 3 * 2 ^ c :=
  length_flatMap_range_off (off := fun i ↦ 3 * i) rfl _ (fun _ _ ↦ rfl)

private theorem capOff_succ (height : ℕ) (ops : List Opening) (c : ℕ) :
    3 * (2 ^ (c + 1) - 1) = 3 * (2 ^ c - 1) +
      ((List.range (2 ^ c)).flatMap fun i ↦
        Prover.pcsNodeCells (Prover.pcsCapNode height ops (height - c) i)).length := by
  have h1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  rw [length_capLevel, pow_succ]
  omega

/-- **The `pcs_caps` entry has the three cells of each node** of the levels `0` to `cd`. -/
theorem length_capCellsOf (height cd : ℕ) (ops : List Opening) :
    (capCellsOf height cd ops).length = 3 * (2 ^ (cd + 1) - 1) :=
  length_flatMap_range_off (off := fun c ↦ 3 * (2 ^ c - 1)) rfl _
    (fun c _ ↦ capOff_succ height ops c)

private theorem two_pow_one_add (a : ℕ) : 2 ^ (1 + a) = 2 * 2 ^ a := by
  rw [Nat.add_comm, pow_succ, Nat.mul_comm]

private theorem flagOff_succ (height : ℕ) (ops : List Opening) (a : ℕ) :
    2 ^ (1 + (a + 1)) - 2 = 2 ^ (1 + a) - 2 +
      ((List.range (2 ^ (1 + a))).map fun i ↦
        if Prover.pcsCapFlag ops (height - (1 + a)) i then (1 : E) else 0).length := by
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  rw [List.length_map, List.length_range, two_pow_one_add, two_pow_one_add, pow_succ]
  omega

/-- The flags entry, its levels numbered from zero. -/
private theorem capFlagsOf_eq (height cd : ℕ) (ops : List Opening) :
    capFlagsOf height cd ops = (List.range cd).flatMap fun a ↦
      (List.range (2 ^ (1 + a))).map fun i ↦
        if Prover.pcsCapFlag ops (height - (1 + a)) i then (1 : E) else 0 := by
  rw [capFlagsOf, List.range'_eq_map_range, List.flatMap_map]

/-- **The `pcs_cap_active` entry has one flag for each node** of the levels `1` to `cd`. -/
theorem length_capFlagsOf (height cd : ℕ) (ops : List Opening) :
    (capFlagsOf height cd ops).length = 2 ^ (cd + 1) - 2 := by
  rw [capFlagsOf_eq, Nat.add_comm cd 1]
  exact length_flatMap_range_off (off := fun a ↦ 2 ^ (1 + a) - 2) rfl _
    (fun a _ ↦ flagOff_succ height ops a)

theorem length_capLeafCells (height cd : ℕ) (ops : List Opening) :
    (capLeafCells height cd ops).length = 3 * 2 ^ cd :=
  length_capLevel height ops cd

theorem length_capLeafFlags (height cd : ℕ) (ops : List Opening) :
    (capLeafFlags height cd ops).length = 2 ^ cd := by
  rw [capLeafFlags, List.length_map, List.length_range]

/-- **The cap's leaves in the `pcs_caps` entry at `p`**: after the levels above them. -/
theorem capCellsOf_leaves {rd : Reader} {p : E} {height cd : ℕ} {ops : List Opening}
    (h : ReadsAt rd p (capCellsOf height cd ops)) :
    ReadsAt rd (p * gen ^ (3 * (2 ^ cd - 1))) (capLeafCells height cd ops) :=
  readsAt_flatMap_range (off := fun c ↦ 3 * (2 ^ c - 1)) rfl
    (fun c _ ↦ capOff_succ height ops c) h cd (Nat.lt_succ_self cd)

/-- **The cap's leaves' flags in the `pcs_cap_active` entry at `p`**: after the levels above
them. -/
theorem capFlagsOf_leaves {rd : Reader} {p : E} {height cd : ℕ} {ops : List Opening} (hcd : 1 ≤ cd)
    (h : ReadsAt rd p (capFlagsOf height cd ops)) :
    ReadsAt rd (p * gen ^ (2 ^ cd - 2)) (capLeafFlags height cd ops) := by
  obtain ⟨a, rfl⟩ : ∃ a, cd = 1 + a := ⟨cd - 1, by omega⟩
  rw [capFlagsOf_eq] at h
  exact readsAt_flatMap_range (off := fun a ↦ 2 ^ (1 + a) - 2) rfl
    (fun a _ ↦ flagOff_succ height ops a) h a (by omega)

/-- The node `i` of the level `c`, in the `pcs_caps` entry at `p`: after the levels above it and
the nodes before it. -/
theorem capCellsOf_node {rd : Reader} {p : E} {height cd : ℕ} {ops : List Opening}
    (h : ReadsAt rd p (capCellsOf height cd ops)) {c : ℕ} (hc : c ≤ cd) {i : ℕ} (hi : i < 2 ^ c) :
    ReadsAt rd (p * gen ^ (3 * (2 ^ c - 1 + i)))
      (Prover.pcsNodeCells (Prover.pcsCapNode height ops (height - c) i)) := by
  have h1 := readsAt_flatMap_range (off := fun c ↦ 3 * (2 ^ c - 1)) rfl
    (fun c _ ↦ capOff_succ height ops c) h c (by omega)
  have h2 := readsAt_flatMap_range (off := fun i ↦ 3 * i) rfl (fun _ _ ↦ rfl) h1 i hi
  rwa [mul_assoc, ← pow_add, ← Nat.mul_add] at h2

/-- The flag of the node `i` of the level `c` below the root, in the `pcs_cap_active` entry at
`p`. -/
theorem capFlagsOf_flag {rd : Reader} {p : E} {height cd : ℕ} {ops : List Opening}
    (h : ReadsAt rd p (capFlagsOf height cd ops)) {c : ℕ} (hc1 : 1 ≤ c) (hc : c ≤ cd) {i : ℕ}
    (hi : i < 2 ^ c) :
    LoadHolds rd p (2 ^ c - 2 + i) (if Prover.pcsCapFlag ops (height - c) i then 1 else 0) := by
  obtain ⟨a, rfl⟩ : ∃ a, c = 1 + a := ⟨c - 1, by omega⟩
  rw [capFlagsOf_eq] at h
  have h1 := readsAt_flatMap_range (off := fun a ↦ 2 ^ (1 + a) - 2) rfl
    (fun a _ ↦ flagOff_succ height ops a) h a (by omega)
  have h2 := h1 i (by rw [List.length_map, List.length_range]; exact hi)
  simp only [List.getElem_map, List.getElem_range] at h2
  exact (loadHolds_mul_gen_pow rd p _ i _).mp h2

/-! ## The cap in memory -/

/-- **The honest cap pushes in memory are `CapMem`** of the labelling a walk's openings give: the
`pcs_caps` entry from the cell `3` of `cap`, the `pcs_cap_active` entry from the cell `2` of
`flags`, and the root's flag `1`, for a cap of `cd` levels in the walk's tree. -/
theorem capMem_of_pushes {rd : Reader} {cap flags : E} {cd height : ℕ} {root : Digest320}
    {ops : List Opening} (hcd : cd ≤ height) (hw : Walk treeHash root height ops) (hne : ops ≠ [])
    (hroot : LoadHolds rd flags 1 1)
    (hcaps : ReadsAt rd (cap * gen ^ 3) (capCellsOf height cd ops))
    (hflags : ReadsAt rd (flags * gen ^ 2) (capFlagsOf height cd ops)) :
    CapMem rd cap flags cd height (labelOf treeHash root height ops) (capFlag ops) := by
  refine ⟨hroot, fun c hc i hi ↦ ?_, fun c hc1 hc i hi ↦ ?_⟩
  · have h := capCellsOf_node hcaps hc hi
    have h1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    rw [mul_assoc, ← pow_add,
      show 3 + 3 * (2 ^ c - 1 + i) = 3 * (2 ^ c + i) by omega] at h
    have hn : Prover.pcsCapNode height ops (height - c) i =
        labelOf treeHash root height ops (height - c) i := by
      rcases Nat.eq_zero_or_pos c with rfl | hc0
      · obtain rfl : i = 0 := by simpa using hi
        rw [Nat.sub_zero, hw.pcsCapNode_root hne, labelOf, ite_eq_right (Nat.lt_irrefl _)]
      · exact pcsCapNode_eq root ops (by omega) i
    rw [hn] at h
    exact h
  · have hl := (loadHolds_mul_gen_pow rd flags 2 _ _).mp (capFlagsOf_flag hflags hc1 hc hi)
    have h2 : 2 ^ 1 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) hc1
    rw [show 2 + (2 ^ c - 2 + i) = 2 ^ c + i by omega] at hl
    by_cases hb : Prover.pcsCapFlag ops (height - c) i = true
    · rw [ite_eq_left hb] at hl
      exact ⟨1, hl, Or.inr rfl, fun _ ↦ (pcsCapFlag_iff ops _ i).mp hb, fun _ ↦ one_ne_zero⟩
    · rw [ite_eq_right hb] at hl
      exact ⟨0, hl, Or.inl rfl, fun h ↦ absurd rfl h,
        fun h ↦ absurd ((pcsCapFlag_iff ops _ i).mpr h) hb⟩

/-- **`pcs_cap` holds on the honest cap pushes in memory**, the openings a walk's. -/
theorem pcs_cap_of_pushes {rd : Reader} {cap flags : E} {cd height : ℕ} {root : Digest320}
    {ops : List Opening} (hcd : cd ≤ height) (hw : Walk treeHash root height ops) (hne : ops ≠ [])
    (hroot : LoadHolds rd flags 1 1)
    (hcaps : ReadsAt rd (cap * gen ^ 3) (capCellsOf height cd ops))
    (hflags : ReadsAt rd (flags * gen ^ 2) (capFlagsOf height cd ops)) :
    coreProgram.Rel rd fn_idx% «pcs_cap» [cap, flags, gen ^ 2 ^ cd] [] :=
  pcs_cap_of_walk hcd hw hne (capMem_of_pushes hcd hw hne hroot hcaps hflags)

end
end LeanVM.Guest.B1.Pcs
