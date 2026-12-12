/-
  LeanVM.Guest.B1.Opening.QueriesPath

  An opened position's Merkle path below the cap: the nodes its windows' arms hash.
-/

module

public import LeanVM.Guest.B1.Opening.Nodes
public import LeanVM.Guest.B1.Opening.QueriesFlat
public import LeanVM.Guest.B1.Common.HashPair
import LeanVM.Guest.B1.Merkle.Climb
import LeanVM.Guest.Ref.Keccak
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A path's nodes (`walk_path`, `walk_window`)

`oqPair_hash`: one `keccak(a, b, out)` of two two-cell digests (the zero/padding run as its cells
`4` to `7` and its capacity, `0x80` as its cell `8`) is `HashesPair` (`Ref.hash2_pair`).

`oqStep_sound`: one level of an arm hashes the node with the hinted sibling on the side its order
bit names, into the node above. `oqPath_nodes`: with each window's word `g^v`, `v`'s bits the
position's from level `6i`, and the leaf's digest in the first node's cells, the node's cells at
every level `l ≤ pd` hold the leaf's digest climbed `l` levels by the siblings the hinted cells
hold (`oqSibsOf`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader} {σ : Val}

/-! ## One pair -/

/-- **A pair hash** (`keccak(a, b, node)` of two two-cell digests): one fresh block of 64 bytes, the
zero/padding run `1, 0, 0, 0, 0` as the tail, cells `4` to `7` (its cells `0` to `3`), as the zero
capacity (its cells `1` to `4`) and as the zero value slots (its cells `1` and `2`), `0x80 << 56`
as cell `8`. Its relation is the pair's hash. -/
theorem oqPair_holds_iff {c0 c1 c2 c3 w o0 o1 : V} {pr : ℕ}
    (hpad : σ (.n pr) = word 1 0) (hz : ∀ i < 4, σ (.n (pr + 1 + i)) = 0)
    (hw : σ w = word (2 ^ 63) 0) (h0 : (σ c0).limb 2 = 0) (h1 : (σ c1).limb 2 = 0)
    (h2 : (σ c2).limb 2 = 0) (h3 : (σ c3).limb 2 = 0) :
    (Atom.keccak [c0, c1, c2, c3, .n pr, .n (pr + 1), .n (pr + 2), .n (pr + 3), w,
      .n (pr + 1), .n (pr + 2), .n (pr + 3), .n (pr + 4), .n (pr + 1), .n (pr + 2), .n (pr + 1),
      .n (pr + 2)] [o0, o1] { outTwo := true }).Holds rd σ ↔
    HashesPair (σ c0) (σ c1) (σ c2) (σ c3) (σ o0) (σ o1) := by
  have z1 := hz 0 (by omega); have z2 := hz 1 (by omega); have z3 := hz 2 (by omega)
  have z4 := hz 3 (by omega)
  rw [Nat.add_zero] at z1
  rw [show pr + 1 + 1 = pr + 2 by omega] at z2
  rw [show pr + 1 + 2 = pr + 3 by omega] at z3
  rw [show pr + 1 + 3 = pr + 4 by omega] at z4
  have e : ([c0, c1, c2, c3, .n pr, .n (pr + 1), .n (pr + 2), .n (pr + 3), w, .n (pr + 1),
      .n (pr + 2), .n (pr + 3), .n (pr + 4), .n (pr + 1), .n (pr + 2), .n (pr + 1),
      .n (pr + 2)] : List V).map σ = Ref.hash2Ins (σ c0) (σ c1) (σ c2) (σ c3) := by
    simp [Ref.hash2Ins, Ref.hash2Msgs, hpad, z1, z2, z3, z4, hw]
  rw [← Ref.hash2_iff h0 h1 h2 h3]
  show (_ ∧ _ ∧ KeccakHolds _ (List.map σ _) _) ↔ _
  rw [e]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨by simp [Ref.hash2Ins, Ref.hash2Msgs], h1, h2⟩,
    fun ⟨_, h1, h2⟩ ↦ ⟨rfl, h1, h2⟩⟩

/-- A parent's cells hash its children's. -/
theorem hashesPair_hashPair (dl dr : Digest256) :
    HashesPair (digestHalves dl).1 (digestHalves dl).2 (digestHalves dr).1 (digestHalves dr).2
      (digestHalves (hashPair dl dr)).1 (digestHalves (hashPair dl dr)).2 := by
  show _ = _
  rw [hashPair, ← cellsBytes_digestScalars, ← cellsBytes_digestScalars, ← cellsBytes_append]
  rfl

/-- A pair hash's four digest cells have a zero top limb: its `KECCAK` reads them. -/
theorem oqPair_tops {c0 c1 c2 c3 w o0 o1 : V} {pr : ℕ}
    (hK : (Atom.keccak [c0, c1, c2, c3, .n pr, .n (pr + 1), .n (pr + 2), .n (pr + 3), w,
      .n (pr + 1), .n (pr + 2), .n (pr + 3), .n (pr + 4), .n (pr + 1), .n (pr + 2), .n (pr + 1),
      .n (pr + 2)] [o0, o1] { outTwo := true }).Holds rd σ) :
    (σ c0).limb 2 = 0 ∧ (σ c1).limb 2 = 0 ∧ (σ c2).limb 2 = 0 ∧ (σ c3).limb 2 = 0 := by
  obtain ⟨-, -, hk⟩ := hK
  have ht := ((keccakHolds_noVal rfl).mp hk).1
  exact ⟨ht 0, ht 1, ht 2, ht 3⟩

theorem oqPair_hash {c0 c1 c2 c3 w o0 o1 : V} {pr : ℕ}
    (hpad : σ (.n pr) = word 1 0) (hz : ∀ i < 4, σ (.n (pr + 1 + i)) = 0)
    (hw : σ w = word (2 ^ 63) 0)
    (hK : (Atom.keccak [c0, c1, c2, c3, .n pr, .n (pr + 1), .n (pr + 2), .n (pr + 3), w,
      .n (pr + 1), .n (pr + 2), .n (pr + 3), .n (pr + 4), .n (pr + 1), .n (pr + 2), .n (pr + 1),
      .n (pr + 2)] [o0, o1] { outTwo := true }).Holds rd σ) :
    HashesPair (σ c0) (σ c1) (σ c2) (σ c3) (σ o0) (σ o1) :=
  have ⟨t0, t1, t2, t3⟩ := oqPair_tops hK
  (oqPair_holds_iff hpad hz hw t0 t1 t2 t3).mp hK

/-! ## One level -/

/-- The two cells from `c` hold the digest `d`. -/
def NodeAt (σ : Val) (c : ℕ) (d : Digest256) : Prop :=
  (σ (.n c), σ (.n (c + 1))) = digestHalves d

theorem NodeAt.unique {c : ℕ} {d d' : Digest256} (h : NodeAt σ c d) (h' : NodeAt σ c d') : d = d' :=
  capDigestScalars_injective (h.symm.trans h')

/-- Two cells with zero top limbs hold the digest they encode. -/
theorem nodeAt_cells (σ : Val) (c : ℕ) (h0 : (σ (.n c)).limb 2 = 0) (h1 : (σ (.n (c + 1))).limb 2 = 0) :
    NodeAt σ c (digestOfCells (σ (.n c)) (σ (.n (c + 1)))) :=
  (digestScalars_digestOfScalars (σ (.n c), σ (.n (c + 1))) h0 h1).symm

theorem oqSibsOf_length (pd A : ℕ) (σ : Val) : (oqSibsOf pd A σ).length = pd := by
  simp [oqSibsOf]

/-- The hinted cells of level `l`, their top limbs zero, hold the witness's sibling. -/
theorem nodeAt_oqSibsOf {pd A l : ℕ} (hl : l < pd) (σ : Val) (h0 : (σ (.n (oqSib A l))).limb 2 = 0)
    (h1 : (σ (.n (oqSib A l + 1))).limb 2 = 0) :
    NodeAt σ (oqSib A l) ((oqSibsOf pd A σ).getD l default) := by
  have e : (oqSibsOf pd A σ).getD l default =
      digestOfCells (σ (.n (oqSib A l))) (σ (.n (oqSib A l + 1))) := by
    simp [oqSibsOf, List.getD_eq_getElem?_getD, hl]
  rw [e]
  exact nodeAt_cells σ _ h0 h1

/-- **One level of an arm**: the node at level `l` hashed with the hinted sibling on the side the
order bit names, into the node's cells at level `l + 1`; the sibling's cells have zero top limbs
(the `KECCAK` reads them). -/
theorem oqStep_sound {A d0 pr l c : ℕ} {bit : Bool}
    (hA : ∀ a, Stmt.atom a ∈ oqStepT A d0 pr l c bit → a.Holds rd σ)
    (hpad : σ (.n pr) = word 1 0) (hz : ∀ i < 4, σ (.n (pr + 1 + i)) = 0) {node sib : Digest256}
    (hnode : NodeAt σ (oqNode A d0 l) node)
    (hsib : (σ (.n (oqSib A l))).limb 2 = 0 → (σ (.n (oqSib A l + 1))).limb 2 = 0 →
      NodeAt σ (oqSib A l) sib) :
    NodeAt σ (oqNode A d0 (l + 1)) (if bit then hashPair sib node else hashPair node sib) ∧
      (σ (.n (oqSib A l))).limb 2 = 0 ∧ (σ (.n (oqSib A l + 1))).limb 2 = 0 := by
  have a0 := hA (.const (.n c) (word (2 ^ 63) 0)) (by simp [oqStepT])
  have a1 := hA _ (by simp [oqStepT] : Stmt.atom (.keccak
    ((if bit then [V.n (oqSib A l), .n (oqSib A l + 1), .n (oqNode A d0 l),
        .n (oqNode A d0 l + 1)]
      else [V.n (oqNode A d0 l), .n (oqNode A d0 l + 1), .n (oqSib A l),
        .n (oqSib A l + 1)]) ++
      [V.n pr, .n (pr + 1), .n (pr + 2), .n (pr + 3), .n c, .n (pr + 1), .n (pr + 2), .n (pr + 3),
        .n (pr + 4)] ++ oqZeroSlots pr)
    [.n (oqNode A d0 (l + 1)), .n (oqNode A d0 (l + 1) + 1)] { outTwo := true }) ∈ _)
  simp only [Atom.Holds] at a0
  unfold NodeAt at hnode hsib ⊢
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte, oqZeroSlots, List.cons_append, List.nil_append] at a1
    obtain ⟨t0, t1, t2, t3⟩ := oqPair_tops a1
    have hsib' := hsib t2 t3
    obtain ⟨dl, dr, hl, hr, hp⟩ := hashesPair_digests t0 t1 t2 t3 (oqPair_hash hpad hz a0 a1)
    obtain rfl : dl = node := capDigestScalars_injective (hl.symm.trans hnode)
    obtain rfl : dr = sib := capDigestScalars_injective (hr.symm.trans hsib')
    exact ⟨hp, t2, t3⟩
  · simp only [↓reduceIte, oqZeroSlots, List.cons_append, List.nil_append] at a1
    obtain ⟨t0, t1, t2, t3⟩ := oqPair_tops a1
    have hsib' := hsib t0 t1
    obtain ⟨dl, dr, hl, hr, hp⟩ := hashesPair_digests t0 t1 t2 t3 (oqPair_hash hpad hz a0 a1)
    obtain rfl : dl = sib := capDigestScalars_injective (hl.symm.trans hsib')
    obtain rfl : dr = node := capDigestScalars_injective (hr.symm.trans hnode)
    exact ⟨hp, t0, t1⟩

/-! ## The path -/

theorem oqArmT_mem_step {s : Oq} {A At : ℕ} {pad : Bool} {d0 pr i a r : ℕ} (hr : r < 6) {x : Atom}
    (hx : Stmt.atom x ∈ oqStepT A d0 pr (6 * i + r) (oqArmC s At pad i a r) (a.testBit r)) :
    Stmt.atom x ∈ oqArmT s A At pad d0 pr i a := by
  unfold oqArmT
  exact List.mem_append_left _
    (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩, hx⟩)

/-- Window `i`'s dispatch is a statement of the walk. -/
theorem oqWalkT_mem_win {s : Oq} {query link prev tie tabs cap flags : V} {ld : Bool}
    {lo d0 pr A : ℕ} {pad : Bool} {i : ℕ} (hi : i < oqNpw s) :
    Stmt.match_ (.n (oqW s A + i))
        ((List.range 64).map (oqArmT s A (oqAt A ld) pad d0 pr i)) ∈
      oqWalkT s query link prev tie tabs cap flags ld lo d0 pr A pad := by
  unfold oqWalkT
  simp only [List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inr ⟨i, hi, rfl⟩)

/-- **The path below the cap** (`walk_path`): with each window's word `g^v`, `v < 64`, `v`'s bits
the position's from level `6i`, and the leaf's digest in the first node's cells, the node's cells
at each level `l ≤ pd` hold the leaf's digest climbed `l` levels by the siblings the hinted cells
hold, and the hinted cells below `pd` have zero top limbs. -/
theorem oqPath_nodes {s : Oq} (hpd : s.pd = 6 * oqNpw s) {query link prev tie tabs cap flags : V}
    {ld : Bool} {lo d0 pr A : ℕ} {pad : Bool}
    (hA : BlockOk rd σ (oqWalkT s query link prev tie tabs cap flags ld lo d0 pr A pad))
    (hpad : σ (.n pr) = word 1 0) (hz : ∀ i < 4, σ (.n (pr + 1 + i)) = 0) {q : ℕ}
    (hwin : ∀ i < oqNpw s, ∃ v < 64, σ (.n (oqW s A + i)) = gen ^ v ∧
      ∀ r < 6, v.testBit r = q.testBit (6 * i + r))
    {leaf : Digest256} (hleaf : NodeAt σ d0 leaf) : ∀ l ≤ s.pd,
      NodeAt σ (oqNode A d0 l) (climbNode leaf q (oqSibsOf s.pd A σ) l) ∧
        (l < s.pd → (σ (.n (oqSib A l))).limb 2 = 0 ∧ (σ (.n (oqSib A l + 1))).limb 2 = 0) := by
  -- one level: the node above, and the sibling's top limbs
  have step : ∀ l < s.pd, NodeAt σ (oqNode A d0 l) (climbNode leaf q (oqSibsOf s.pd A σ) l) →
      NodeAt σ (oqNode A d0 (l + 1)) (climbNode leaf q (oqSibsOf s.pd A σ) (l + 1)) ∧
        (σ (.n (oqSib A l))).limb 2 = 0 ∧ (σ (.n (oqSib A l + 1))).limb 2 = 0 := by
    intro l hlt ih
    have hi : l / 6 < oqNpw s := by omega
    obtain ⟨v, hv, hw, hb⟩ := hwin (l / 6) hi
    obtain ⟨j, hj, hx, harm⟩ := hA _ (oqWalkT_mem_win hi)
    simp only [List.length_map, List.length_range] at hj
    obtain rfl : j = v := match_arm_of_gen_pow (by omega) (by omega) hx hw
    simp only [List.getElem_map, List.getElem_range] at harm
    have hn := oqStep_sound (A := A) (d0 := d0) (pr := pr)
      (l := 6 * (l / 6) + l % 6) (c := oqArmC s (oqAt A ld) pad (l / 6) j (l % 6)) (bit := j.testBit (l % 6))
      (fun x hx ↦ harm x (oqArmT_mem_step (Nat.mod_lt _ (by norm_num)) hx)) hpad hz
      (node := climbNode leaf q (oqSibsOf s.pd A σ) l)
      (sib := (oqSibsOf s.pd A σ).getD l default)
      (by rw [Nat.div_add_mod]; exact ih)
      (fun h0 h1 ↦ by rw [Nat.div_add_mod] at h0 h1 ⊢; exact nodeAt_oqSibsOf hlt σ h0 h1)
    rw [Nat.div_add_mod] at hn
    obtain ⟨hn, t0, t1⟩ := hn
    refine ⟨?_, t0, t1⟩
    rw [climbNode_succ (by rw [oqSibsOf_length]; exact hlt)]
    have hbit := hb (l % 6) (Nat.mod_lt _ (by norm_num))
    rw [Nat.div_add_mod] at hbit
    rw [hbit, Nat.testBit_eq_decide_div_mod_eq] at hn
    by_cases h : q / 2 ^ l % 2 = 1
    · simpa [h] using hn
    · simpa [show q / 2 ^ l % 2 = 0 by omega, h] using hn
  have nodes : ∀ l ≤ s.pd, NodeAt σ (oqNode A d0 l) (climbNode leaf q (oqSibsOf s.pd A σ) l) := by
    intro l
    induction l with
    | zero =>
      intro _
      rw [climbNode_zero]
      simpa [oqNode] using hleaf
    | succ l ih => exact fun hl ↦ (step l hl (ih (by omega))).1
  exact fun l hl ↦ ⟨nodes l hl, fun hlt ↦ (step l hlt (nodes l hl)).2⟩

end
end LeanVM.Guest.B1
