/-
  LeanVM.Guest.B1.Pcs.Cap

  `pcs_cap_hints` and `pcs_cap`: a level's cap, hinted and checked up to its root.
-/

module

public import LeanVM.Guest.B1.Pcs.CapNode
public import LeanVM.Guest.B1.Pcs.Witness
public import LeanVM.Guest.B1.Tables.Basic
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Vc
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.Ring

/-!
# The cap of a leanPCS level

`pcs_cap_hints(depth)` allocates a cap's two buffers, hints its nodes and flags, checks them by
`pcs_cap(cap, flags, nodes_g)` and returns the cap with the pointers to its leaves and their flags:
node `x`'s three cells at the cells `3 x` on of `cap`, the root `x = 1`, its flag at the cell `x`
of `flags`. The loop `pcs_cap_loop0` runs over the nodes `1 ≤ x < nodes`, the cap's
leaves `nodes ≤ x < 2 nodes` left to the queries (`pcs_reach`).

* `pcs_cap_loop_iff`, `pcs_cap_iff`: the loop's body and the function, from their core IR;
* `CapStep`: what the loop checks of the node `x`. A flagged node is the hash of its children
  (`pcs_cap_node`), and an unflagged one has its children's flags zero;
* **`pcs_cap_sound`**, `pcs_cap_complete`, **`pcs_cap_holds`**: the function's relation is that
  every node below `nodes` passes `CapStep`;
* `capFlagAt`: a node's flag read off memory. **`capHeap_of_steps`**, **`pcs_cap_capHeap`**: the
  cap's nodes read off memory (`capNode`, the witness's reading) and these flags satisfy `CapHeap`,
  so `CapHeap.capOk` gives `LeanPcs.CapOk` of them;
* `MeaningPcsCapHints`, **`pcs_cap_hints_holds`**: the hints constrain nothing, the root's flag
  is `1`, `pcs_cap` holds on the two buffers and the count of the cap's leaves, and the returned
  pointers are the leaves' and their flags'. **`capHints_capHeap`**: so the cap it returns
  satisfies `CapHeap`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Tables (tb_loop_sound)
open LeanPcs

@[expose] public section

/-! ## The hints' functions -/

/-- The deployed `pcs_cap_hints__L{depth}`, by index, with the cap's depth. -/
def capHintsNames : List (FnId × ℕ) :=
  [(fn_idx% «pcs_cap_hints__L2», 2), (fn_idx% «pcs_cap_hints__L3», 3),
    (fn_idx% «pcs_cap_hints__L4», 4), (fn_idx% «pcs_cap_hints__L5», 5),
    (fn_idx% «pcs_cap_hints__L6», 6), (fn_idx% «pcs_cap_hints__L7», 7)]

/-! ## The loop and the function, from their core IR -/

/-- **An iteration of `pcs_cap_loop0`** at the counter `x`, the loop's end `N`: the flag read at
`flags · x`, zero with the two flags at `flags · x²` zero or nonzero with `pcs_cap_node` on the
node at `cap · x³` and its children at `cap · x⁶`; then the next iteration unless `x · g = N`. -/
theorem pcs_cap_loop_iff (rd : Reader) (d : ℕ) (x N flags cap : E) (rets : List E) :
    coreProgram.relN rd (d + 1) fn_idx% «pcs_cap_loop0» [x, N, flags, cap] rets ↔
      rets = [] ∧
        (∃ f, LoadHolds rd (flags * x) 0 f ∧ IsInK f ∧
          (f = 0 → LoadHolds rd (flags * (x * x)) 0 0 ∧ LoadHolds rd (flags * (x * x)) 1 0) ∧
          (f ≠ 0 → coreProgram.relN rd d fn_idx% «pcs_cap_node»
            [cap * (x * x * x), cap * (x * x * (x * x) * (x * x))] [])) ∧
        IsInK (x * gen + N) ∧
        (x * gen + N ≠ 0 →
          coreProgram.relN rd d fn_idx% «pcs_cap_loop0» [x * gen, N, flags, cap] []) := by
  rw [relN_succ_iff_fnSem find% «pcs_cap_loop0»]
  vc
  simp only [word_zero, word_gen]
  constructor
  · rintro ⟨f, hf, hK, hz, hnz⟩
    by_cases hf0 : f = 0
    · obtain ⟨a, b, c, e, hr⟩ := hz hf0
      exact ⟨hr.symm, ⟨f, hf, hK, fun _ ↦ ⟨a, b⟩, fun h ↦ absurd hf0 h⟩, c, e⟩
    · obtain ⟨a, c, e, hr⟩ := hnz hf0
      exact ⟨hr.symm, ⟨f, hf, hK, fun h ↦ absurd h hf0, fun _ ↦ a⟩, c, e⟩
  · rintro ⟨rfl, ⟨f, hf, hK, hz, hnz⟩, c, e⟩
    exact ⟨f, hf, hK, fun h ↦ ⟨(hz h).1, (hz h).2, c, e, rfl⟩, fun h ↦ ⟨hnz h, c, e, rfl⟩⟩

/-- **`pcs_cap`, from its core IR**: the loop runs from `g` unless `nodes_g = g`. -/
theorem pcs_cap_iff (rd : Reader) (cap flags nodesG : E) (rets : List E) :
    coreProgram.Rel rd fn_idx% «pcs_cap» [cap, flags, nodesG] rets ↔
      rets = [] ∧ IsInK (gen + nodesG) ∧
        (gen + nodesG ≠ 0 →
          coreProgram.Rel rd fn_idx% «pcs_cap_loop0» [gen, nodesG, flags, cap] []) := by
  rw [rel_iff_fnSem find% «pcs_cap»]
  vc
  simp only [word_gen]
  constructor
  · rintro ⟨hK, hc, hr⟩
    exact ⟨hr.symm, hK, hc⟩
  · rintro ⟨rfl, hK, hc⟩
    exact ⟨hK, hc, rfl⟩

/-! ## What the loop checks of a node -/

/-- **`pcs_cap`'s check of the node `x`**: its flag is in `K`; if it is zero, so are its children's
flags; if not, its children are nodes at their cells and the node at its cells is their hash. -/
def CapStep (rd : Reader) (cap flags : E) (x : ℕ) : Prop :=
  ∃ f : E, LoadHolds rd flags x f ∧ IsInK f ∧
    (f = 0 → LoadHolds rd flags (2 * x) 0 ∧ LoadHolds rd flags (2 * x + 1) 0) ∧
    (f ≠ 0 → ∃ l r : Digest320, NodeAt rd (cap * gen ^ (3 * (2 * x))) l ∧
      NodeAt rd (cap * gen ^ (3 * (2 * x + 1))) r ∧
      NodeAt rd (cap * gen ^ (3 * x)) (treeHash (digestBytes l ++ digestBytes r)))

private theorem gen_pow_cube (x : ℕ) : gen ^ x * gen ^ x * gen ^ x = gen ^ (3 * x) := by ring

private theorem gen_pow_sixth (x : ℕ) :
    gen ^ x * gen ^ x * (gen ^ x * gen ^ x) * (gen ^ x * gen ^ x) = gen ^ (3 * (2 * x)) := by ring

private theorem gen_pow_sq (x : ℕ) : gen ^ x * gen ^ x = gen ^ (2 * x) := by ring

/-- The loop's body at the counter `g^x` is the check of the node `x`, `pcs_cap_node`'s call read
through a relation `R` that is its meaning. -/
theorem capStep_iff {rd : Reader} {R : List E → List E → Prop}
    (hR : ∀ args rets, R args rets ↔ MeaningPcsCapNode rd args rets) (cap flags : E) (x : ℕ) :
    (∃ f, LoadHolds rd (flags * gen ^ x) 0 f ∧ IsInK f ∧
        (f = 0 → LoadHolds rd (flags * (gen ^ x * gen ^ x)) 0 0 ∧
          LoadHolds rd (flags * (gen ^ x * gen ^ x)) 1 0) ∧
        (f ≠ 0 → R [cap * (gen ^ x * gen ^ x * gen ^ x),
          cap * (gen ^ x * gen ^ x * (gen ^ x * gen ^ x) * (gen ^ x * gen ^ x))] [])) ↔
      CapStep rd cap flags x := by
  have hkid : cap * gen ^ (3 * (2 * x)) * gen ^ 3 = cap * gen ^ (3 * (2 * x + 1)) := by ring
  rw [gen_pow_sixth, gen_pow_cube, gen_pow_sq]
  refine exists_congr fun f ↦ and_congr (loadHolds_mul_gen_pow rd flags x 0 f)
    (and_congr Iff.rfl (and_congr (imp_congr Iff.rfl (and_congr
      (loadHolds_mul_gen_pow rd flags (2 * x) 0 0) (loadHolds_mul_gen_pow rd flags (2 * x) 1 0)))
      (imp_congr Iff.rfl ((hR _ _).trans ?_))))
  rw [MeaningPcsCapNode, hkid]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

/-! ## Soundness -/

/-- **`pcs_cap` checks every node below `nodes`**: for `nodes_g = g^nodes`, each node
`1 ≤ x < nodes` passes `CapStep`. -/
theorem pcs_cap_sound {rd : Reader} {cap flags nodesG : E} {rets : List E} {nodes : ℕ}
    (hn : nodes < ordG) (hN : nodesG = gen ^ nodes)
    (h : coreProgram.Rel rd fn_idx% «pcs_cap» [cap, flags, nodesG] rets) :
    rets = [] ∧ ∀ x, 1 ≤ x → x < nodes → CapStep rd cap flags x := by
  obtain ⟨hr, -, hcall⟩ := (pcs_cap_iff rd cap flags nodesG rets).mp h
  refine ⟨hr, fun x hx1 hx2 ↦ ?_⟩
  have hne : gen + nodesG ≠ 0 := fun h0 ↦ by
    have := gen_pow_inj (a := 1) (b := nodes) (by decide) hn
      (by rw [pow_one]; exact hN ▸ e_add_eq_zero_iff.mp h0)
    omega
  have hloop := hcall hne
  rw [← pow_one gen] at hloop
  obtain ⟨m, hm, hNm, hall⟩ := tb_loop_sound (f := fn_idx% «pcs_cap_loop0»)
    (ps := [nodesG, flags, cap]) (N := nodesG)
    (B := fun x ↦ ∃ f, LoadHolds rd (flags * x) 0 f ∧ IsInK f ∧
      (f = 0 → LoadHolds rd (flags * (x * x)) 0 0 ∧ LoadHolds rd (flags * (x * x)) 1 0) ∧
      (f ≠ 0 → coreProgram.Rel rd fn_idx% «pcs_cap_node»
        [cap * (x * x * x), cap * (x * x * (x * x) * (x * x))] []))
    (fun d x hd ↦ by
      obtain ⟨-, ⟨f, hf, hK, hz, hnz⟩, -, hnext⟩ :=
          (pcs_cap_loop_iff rd d x nodesG flags cap []).mp hd
      exact ⟨⟨f, hf, hK, hz, fun h ↦ ⟨d, hnz h⟩⟩, hnext⟩) 1 hloop
  have hxm : x < m := by
    by_contra hge
    have := gen_pow_inj (a := m) (b := nodes) (by unfold ordG at hn; omega) hn (hNm ▸ hN)
    omega
  exact (capStep_iff (pcs_cap_node_holds rd) cap flags x).mp (hall x hx1 hxm)

/-! ## Completeness of the relation -/

/-- The loop from the node `j` on, where every node from `j` below `nodes` passes `CapStep`: a
relation of the depth the remaining iterations need. -/
theorem pcs_cap_loop_complete {rd : Reader} {cap flags : E} {nodes : ℕ}
    (hs : ∀ x, 1 ≤ x → x < nodes → CapStep rd cap flags x) :
    ∀ (t j : ℕ), 1 ≤ j → j + t + 1 = nodes →
      coreProgram.relN rd (t + 2) fn_idx% «pcs_cap_loop0» [gen ^ j, gen ^ nodes, flags, cap] []
  | t, j, hj, hN => by
    refine (pcs_cap_loop_iff rd (t + 1) _ _ flags cap []).mpr ⟨rfl,
      (capStep_iff (pcs_cap_node_relN rd t) cap flags j).mpr (hs j hj (by omega)),
      isInK_add (isInK_mul (gen_pow_isInK j) (by simpa using gen_pow_isInK 1)) (gen_pow_isInK _),
      fun hne ↦ ?_⟩
    cases t with
    | zero =>
      exact absurd ((gen_pow_add_eq_zero_iff j).mpr (by rw [show nodes = j + 1 by omega])) hne
    | succ t =>
      rw [gen_pow_mul_gen]
      exact pcs_cap_loop_complete hs t (j + 1) (by omega) (by omega)

/-- **`pcs_cap` holds where every node below `nodes` passes `CapStep`**, for
`nodes_g = g^nodes`. -/
theorem pcs_cap_complete {rd : Reader} {cap flags : E} {nodes : ℕ} (hn : 1 ≤ nodes)
    (hs : ∀ x, 1 ≤ x → x < nodes → CapStep rd cap flags x) :
    coreProgram.Rel rd fn_idx% «pcs_cap» [cap, flags, gen ^ nodes] [] := by
  refine (pcs_cap_iff rd cap flags _ []).mpr ⟨rfl,
    isInK_add (by simpa using gen_pow_isInK 1) (gen_pow_isInK _), fun hne ↦ ?_⟩
  rcases Nat.eq_or_lt_of_le hn with rfl | hlt
  · exact absurd (by rw [pow_one, e_add_self]) hne
  · have := pcs_cap_loop_complete hs (nodes - 2) 1 le_rfl (by omega)
    rw [pow_one] at this
    exact ⟨_, this⟩

/-- **`pcs_cap`'s relation is its checks**, for `nodes_g = g^nodes`, `nodes` below the order of
`g`: it returns nothing and every node below `nodes` passes `CapStep`. -/
theorem pcs_cap_holds {rd : Reader} {cap flags : E} {rets : List E} {nodes : ℕ} (hn1 : 1 ≤ nodes)
    (hn : nodes < ordG) :
    coreProgram.Rel rd fn_idx% «pcs_cap» [cap, flags, gen ^ nodes] rets ↔
      rets = [] ∧ ∀ x, 1 ≤ x → x < nodes → CapStep rd cap flags x :=
  ⟨pcs_cap_sound hn rfl, fun ⟨hr, hs⟩ ↦ hr ▸ pcs_cap_complete hn1 hs⟩

/-! ## The cap's nodes and flags, read off memory -/

/-- A read through `p · g^j` at offset `k` is the read at offset `j + k`. -/
theorem memRead_mul_gen_pow (rd : Reader) (p : E) (j k : ℕ) :
    memRead rd (p * gen ^ j) k = memRead rd p (j + k) := by
  unfold memRead
  rw [gen_pow_eq_ofK, limb0_mul_ofK, mul_assoc]
  simp only [Parameters.addressOfIndex, pow_add]

/-- **The cap's node `x` is flagged**: its flag's cell at `flags` holds a nonzero word. -/
def capFlagAt (rd : Reader) (flags : E) (x : ℕ) : Prop := ∃ f, LoadHolds rd flags x f ∧ f ≠ 0

/-- A node that lies at the cap's cells of `x` is the cap's node `x`. -/
theorem capNode_of_nodeAt {rd : Reader} {cap : E} {x : ℕ} {d : Digest320}
    (h : NodeAt rd (cap * gen ^ (3 * x)) d) : capNode rd cap x = d := by
  rw [← NodeAt.nodeOfCells h, memRead_mul_gen_pow, memRead_mul_gen_pow, memRead_mul_gen_pow]
  rfl

/-- **The cap's checks give `CapHeap`** of the nodes and flags read off memory, for a cap of at
least one level. -/
theorem capHeap_of_steps {rd : Reader} {cap flags : E} {cd : ℕ} (hcd : 1 ≤ cd)
    (h1 : LoadHolds rd flags 1 1) (hs : ∀ x, 1 ≤ x → x < 2 ^ cd → CapStep rd cap flags x) :
    CapHeap rd cap flags cd (capNode rd cap) (capFlagAt rd flags) := by
  have hash : ∀ x, 1 ≤ x → x < 2 ^ cd → capFlagAt rd flags x → ∃ l r : Digest320,
      NodeAt rd (cap * gen ^ (3 * (2 * x))) l ∧ NodeAt rd (cap * gen ^ (3 * (2 * x + 1))) r ∧
      NodeAt rd (cap * gen ^ (3 * x)) (treeHash (digestBytes l ++ digestBytes r)) :=
    fun x hx1 hx2 ⟨f, hf, hne⟩ ↦ by
      obtain ⟨f', hf', -, -, hnz⟩ := hs x hx1 hx2
      exact hnz (loadHolds_unique hf hf' ▸ hne)
  have idle : ∀ x, 1 ≤ x → x < 2 ^ cd → ¬ capFlagAt rd flags x →
      ¬ capFlagAt rd flags (2 * x) ∧ ¬ capFlagAt rd flags (2 * x + 1) := fun x hx1 hx2 hn ↦ by
    obtain ⟨f, hf, -, hz, -⟩ := hs x hx1 hx2
    have hf0 : f = 0 := by_contra fun h ↦ hn ⟨f, hf, h⟩
    obtain ⟨z0, z1⟩ := hz hf0
    exact ⟨fun ⟨f', hf', hne⟩ ↦ hne (loadHolds_unique hf' z0),
      fun ⟨f', hf', hne⟩ ↦ hne (loadHolds_unique hf' z1)⟩
  refine ⟨⟨1, h1, one_ne_zero⟩, fun x hx1 hx2 hfl ↦ ?_, idle, fun x hx1 hx2 hfl ↦ ?_,
    fun x _ _ f hf ↦ ⟨fun ⟨f', hf', hne⟩ ↦ loadHolds_unique hf' hf ▸ hne, fun hne ↦ ⟨f, hf, hne⟩⟩⟩
  · obtain ⟨l, r, hl, hr, hn⟩ := hash x hx1 hx2 hfl
    rw [capNode_of_nodeAt hn, capNode_of_nodeAt hl, capNode_of_nodeAt hr]
  · rcases Nat.lt_or_ge x 2 with hx | hx
    · obtain rfl : x = 1 := by omega
      obtain ⟨l, r, -, -, hn⟩ := hash 1 le_rfl (Nat.one_lt_two_pow (by omega)) hfl
      rwa [capNode_of_nodeAt hn]
    · -- a flagged node below the root has a flagged parent, which hashes it
      have hp1 : 1 ≤ x / 2 := by omega
      have hp2 : x / 2 < 2 ^ cd := by rw [pow_succ] at hx2; omega
      have hpf : capFlagAt rd flags (x / 2) := by
        by_contra hn
        obtain ⟨n0, n1⟩ := idle _ hp1 hp2 hn
        rcases Nat.mod_two_eq_zero_or_one x with h | h
        · exact n0 (by rwa [show 2 * (x / 2) = x by omega])
        · exact n1 (by rwa [show 2 * (x / 2) + 1 = x by omega])
      obtain ⟨l, r, hl, hr, -⟩ := hash _ hp1 hp2 hpf
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · rw [show 2 * (x / 2) = x by omega] at hl
        rwa [capNode_of_nodeAt hl]
      · rw [show 2 * (x / 2) + 1 = x by omega] at hr
        rwa [capNode_of_nodeAt hr]

/-- **`pcs_cap` on a cap of `cd` levels whose root's flag is `1` gives `CapHeap`** of the nodes
and flags read off memory. -/
theorem pcs_cap_capHeap {rd : Reader} {cap flags : E} {rets : List E} {cd : ℕ} (hcd : 1 ≤ cd)
    (hlt : 2 ^ cd < ordG) (h1 : LoadHolds rd flags 1 1)
    (h : coreProgram.Rel rd fn_idx% «pcs_cap» [cap, flags, gen ^ 2 ^ cd] rets) :
    rets = [] ∧ CapHeap rd cap flags cd (capNode rd cap) (capFlagAt rd flags) := by
  obtain ⟨hr, hs⟩ := pcs_cap_sound hlt rfl h
  exact ⟨hr, capHeap_of_steps hcd h1 hs⟩

/-! ## The hints, checked -/

/-- **`pcs_cap_hints()`** at a cap of `depth` levels: it returns the cap's buffer, the pointer to
its leaves, `3 · 2^depth` cells on, and the pointer to their flags, `2^depth` cells into the flags'
buffer; the first cell of each buffer is `0`, the root's flag is `1`, and `pcs_cap` holds on the
two buffers and `g^(2^depth)`, the count of the cap's leaves. Its hints constrain nothing. -/
def MeaningPcsCapHints (depth : ℕ) (rd : Reader) : List E → List E → Prop
  | [], rets => ∃ cap flags : E,
      rets = [cap, cap * gen ^ (3 * 2 ^ depth), flags * gen ^ 2 ^ depth] ∧ LoadHolds rd cap 0 0 ∧
      LoadHolds rd flags 0 0 ∧ LoadHolds rd flags 1 1 ∧
      coreProgram.Rel rd fn_idx% «pcs_cap» [cap, flags, gen ^ 2 ^ depth] []
  | _, _ => False

private theorem capHints_iff {depth : ℕ} {rd : Reader} {args rets : List E} {w w3 : E}
    (hw : w = gen ^ 2 ^ depth) (hw3 : w3 = gen ^ (3 * 2 ^ depth)) :
    ([] = args ∧ ∃ cap : E, LoadHolds rd cap 0 (word 0 0) ∧ ∃ flags : E,
        LoadHolds rd flags 0 (word 0 0) ∧ LoadHolds rd flags 1 (word 1 0) ∧
        coreProgram.Rel rd fn_idx% «pcs_cap» [cap, flags, w] [] ∧
        [cap, cap * w3, flags * w] = rets) ↔
      MeaningPcsCapHints depth rd args rets := by
  subst hw hw3
  rw [word_zero, word_one]
  constructor
  · rintro ⟨rfl, cap, h0, flags, h1, h2, hc, rfl⟩
    exact ⟨cap, flags, rfl, h0, h1, h2, hc⟩
  · intro h
    match args, h with
    | [], ⟨cap, flags, hr, h0, h1, h2, hc⟩ => exact ⟨rfl, cap, h0, flags, h1, h2, hc, hr.symm⟩

/-- **`pcs_cap_hints`' relation is its meaning**, at the deployed cap depths. -/
theorem pcs_cap_hints_holds : ∀ p ∈ capHintsNames, ∀ (rd : Reader) (args rets : List E),
    coreProgram.Rel rd p.1 args rets ↔ MeaningPcsCapHints p.2 rd args rets := by
  intro p hp rd args rets
  simp only [capHintsNames, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · show coreProgram.Rel rd fn_idx% «pcs_cap_hints__L2» args rets ↔ _
    rw [rel_iff_fnSem find% «pcs_cap_hints__L2»]
    vc
    exact capHints_iff (by decide +kernel) (by decide +kernel)
  · show coreProgram.Rel rd fn_idx% «pcs_cap_hints__L3» args rets ↔ _
    rw [rel_iff_fnSem find% «pcs_cap_hints__L3»]
    vc
    exact capHints_iff (by decide +kernel) (by decide +kernel)
  · show coreProgram.Rel rd fn_idx% «pcs_cap_hints__L4» args rets ↔ _
    rw [rel_iff_fnSem find% «pcs_cap_hints__L4»]
    vc
    exact capHints_iff (by decide +kernel) (by decide +kernel)
  · show coreProgram.Rel rd fn_idx% «pcs_cap_hints__L5» args rets ↔ _
    rw [rel_iff_fnSem find% «pcs_cap_hints__L5»]
    vc
    exact capHints_iff (by decide +kernel) (by decide +kernel)
  · show coreProgram.Rel rd fn_idx% «pcs_cap_hints__L6» args rets ↔ _
    rw [rel_iff_fnSem find% «pcs_cap_hints__L6»]
    vc
    exact capHints_iff (by decide +kernel) (by decide +kernel)
  · show coreProgram.Rel rd fn_idx% «pcs_cap_hints__L7» args rets ↔ _
    rw [rel_iff_fnSem find% «pcs_cap_hints__L7»]
    vc
    exact capHints_iff (by decide +kernel) (by decide +kernel)

/-- **The cap a call of `pcs_cap_hints` returns is checked**: `CapHeap` of the nodes and flags read
off memory, for a cap of at least one level. -/
theorem capHints_capHeap {rd : Reader} {depth : ℕ} {rets : List E} (hd1 : 1 ≤ depth)
    (hlt : 2 ^ depth < ordG) (h : MeaningPcsCapHints depth rd [] rets) :
    ∃ cap flags : E, rets = [cap, cap * gen ^ (3 * 2 ^ depth), flags * gen ^ 2 ^ depth] ∧
      CapHeap rd cap flags depth (capNode rd cap) (capFlagAt rd flags) := by
  obtain ⟨cap, flags, hr, -, -, h1, hc⟩ := h
  exact ⟨cap, flags, hr, (pcs_cap_capHeap hd1 hlt h1 hc).2⟩

end
end LeanVM.Guest.B1.Pcs
