/-
  LeanVM.Guest.B1.Opening.Level0

  `level0_row` and `level0_rows`: a row's leaf digest and fold, from their templates.
-/

module

public import LeanVM.Guest.B1.Opening.Level0T
public import LeanVM.Guest.B1.Opening.QueriesLeaf
public import LeanVM.Guest.B1.Main.FramesP
public import LeanVM.Guest.B1.Opening.Interface
public import LeanVM.Guest.B1.Opening.FoldAlg
import LeanVM.Guest.B1.Opening.QueriesRow
import LeanVM.Guest.Value.Tower
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.NormNum

/-!
# A level-0 row's leaf digest and fold (`level0_row`, `level0_rows`)

A level-0 leaf is `64` words of `K`, the first `z` the zeros of the lanes the commitment leaves
out. `l0Row z b σ` is the row hinted from `b`: `z` zeros, then the hinted words.

* `l0Prep_sound`: the hinted words are in `K`, and the leaf's cells are the row's words two by
  two; `l0Leaf_sound`: the leaf hash's digest is `merkleLeafDigest` of the row.
* `l0Fold_sound`: the fold's value is `foldRow` of the row's lanes (the row reversed) at the
  level's challenges, where `eqw` holds their eq table: the committed lanes' dot product with it,
  the others zero (`dot_sound`, `foldRow_eq_sum`).
* `l0Row_holds`, `l0Rows_holds`: what the functions' bodies give of their rows (`L0RowOk`), each
  row's fold at its query's cell `qFold`.
* `l0Row_call`, `l0Rows_call`: the same of a call of a specialization, its rows read off the
  callee's frame, in a program that finds the functions (`L0FnsP`, `L0All`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-- A list literal of atoms. -/
local macro "l0_atoms" : tactic => `(tactic| (repeat' apply allAtoms_cons) <;> exact allAtoms_nil)

@[expose] public section

variable {rd : Reader} {σ : Val}

/-! ## The row -/

/-- The row hinted from `b`: `z` zeros, then the hinted words' low limbs. -/
def l0Row (z b : ℕ) (σ : Val) : List K :=
  List.replicate z 0 ++ (List.range (l0N z)).map fun j ↦ (σ (.n (b + j))).limb 0

theorem length_l0Row {z : ℕ} (hz : z ≤ 64) (b : ℕ) (σ : Val) : (l0Row z b σ).length = 64 := by
  simp only [l0Row, l0N, List.length_append, List.length_replicate, List.length_map,
    List.length_range]
  omega

theorem getD_l0Row (z b : ℕ) (σ : Val) {j : ℕ} (hj : j < 64) :
    (l0Row z b σ).getD j 0 = if j < z then 0 else (σ (.n (l0W z b j))).limb 0 := by
  unfold l0Row l0W l0N
  rw [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_replicate]
  split
  · rename_i h
    simp [h]
  · simp [show j - z < 64 - z by omega]

theorem take_l0Row (z b : ℕ) (σ : Val) : (l0Row z b σ).take z = List.replicate z 0 := by
  simp [l0Row]

/-! ## Atoms -/

theorem l0PackT_atoms (w0 w1 q : ℕ) : AllAtoms (l0PackT w0 w1 q) := by unfold l0PackT; l0_atoms

theorem l0PrepT_atoms (z b : ℕ) : AllAtoms (l0PrepT z b) := by
  unfold l0PrepT
  refine allAtoms_append (allAtoms_append (allAtoms_append (oqRowT_atoms _ _) ?_) ?_)
    (allAtoms_map_flatten fun _ _ ↦ l0PackT_atoms _ _ _)
  · exact fun s hs ↦ by obtain ⟨c, -, rfl⟩ := List.mem_map.mp hs; exact ⟨_, rfl⟩
  · split
    · unfold l0HalfPackT; l0_atoms
    · exact allAtoms_nil

theorem l0RowA_atoms (z : ℕ) : AllAtoms (l0RowA z) := by
  unfold l0RowA l0DotT
  exact allAtoms_append (allAtoms_append (allAtoms_append (allAtoms_append (l0PrepT_atoms _ _)
    (oqPadT_atoms _)) (oqLeafT_atoms _ _ _ _)) (dotT_atoms _ _ _ _)) (by l0_atoms)

theorem l0RowsA_atoms (z : ℕ) : AllAtoms (l0RowsA z) := by
  unfold l0RowsA l0DotT
  exact allAtoms_append (allAtoms_append (allAtoms_append (allAtoms_append (allAtoms_append
    (allAtoms_append (allAtoms_append (allAtoms_append (l0PrepT_atoms _ _) (oqPadT_atoms _))
    (oqLeafT_atoms _ _ _ _)) (l0PrepT_atoms _ _)) (oqLeafT_atoms _ _ _ _)) (dotT_atoms _ _ _ _))
    (by l0_atoms)) (dotT_atoms _ _ _ _)) (by l0_atoms)

/-! ## The leaf -/

theorem mem_l0PrepT_pack {z b i : ℕ} (hi : i < 32 - (z + 1) / 2) {a : Atom}
    (h : Stmt.atom a ∈ l0PackT (l0W z b (2 * ((z + 1) / 2 + i)))
      (l0W z b (2 * ((z + 1) / 2 + i) + 1)) (l0Q z b + 3 * i)) :
    Stmt.atom a ∈ l0PrepT z b := by
  unfold l0PrepT
  exact List.mem_append_right _
    (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, h⟩)

theorem mem_l0PrepT_half {z b : ℕ} (hodd : z % 2 = 1) {a : Atom}
    (h : Stmt.atom a ∈ l0HalfPackT z b) : Stmt.atom a ∈ l0PrepT z b := by
  unfold l0PrepT
  exact List.mem_append_left _ (List.mem_append_right _ (by rw [ite_eq_left hodd]; exact h))

theorem mem_l0PrepT_zero {z b c : ℕ} (hc : c < z / 2) :
    Stmt.atom (.const (.n (l0P z b + c)) (word 0 0)) ∈ l0PrepT z b := by
  unfold l0PrepT
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)))

/-- A pack (`pack64x2(w0, w1)`): both words in `K`, the packed cell the cell of their limbs. -/
theorem l0Pack_sound {w0 w1 q : ℕ} (hA : ∀ a, Stmt.atom a ∈ l0PackT w0 w1 q → a.Holds rd σ) :
    IsInK (σ (.n w0)) ∧ IsInK (σ (.n w1)) ∧
      σ (.n (q + 2)) = E.ofLimbs ((σ (.n w0)).limb 0) ((σ (.n w1)).limb 0) 0 := by
  have h1 := hA (.assertInK (.n w0) (.n w1)) (by simp [l0PackT])
  have h2 := hA (.const (.n q) (word 0 1)) (by simp [l0PackT])
  have h3 := hA (.mul (.n (q + 1)) (.n q) (.n w1)) (by simp [l0PackT])
  have h4 := hA (.add (.n (q + 2)) (.n w0) (.n (q + 1))) (by simp [l0PackT])
  simp only [Atom.Holds] at h1 h2 h3 h4
  refine ⟨h1.1, h1.2, ?_⟩
  rw [h4, h3, h2, word_y]
  exact pack64x2_eq h1.1 h1.2

/-- **The row and its cells**: the hinted words are in `K`, and the leaf's cell `c` is the cell of
the row's words `2c`, `2c + 1`. -/
theorem l0Prep_sound {z b : ℕ} (hz : z < 32)
    (hA : ∀ a, Stmt.atom a ∈ l0PrepT z b → a.Holds rd σ) :
    (∀ j, z ≤ j → j < 64 → IsInK (σ (.n (l0W z b j)))) ∧
      ∀ c < 32, σ (.n (l0Pk z b c)) =
        E.ofLimbs ((l0Row z b σ).getD (2 * c) 0) ((l0Row z b σ).getD (2 * c + 1) 0) 0 := by
  have hpack : ∀ i < 32 - (z + 1) / 2, _ := fun i hi ↦
    l0Pack_sound (rd := rd) (σ := σ) fun a h ↦ hA a (mem_l0PrepT_pack hi h)
  have hhalf : z % 2 = 1 → IsInK (σ (.n (l0W z b z))) ∧
      σ (.n (l0P z b + z / 2 + 1)) = E.ofLimbs 0 ((σ (.n (l0W z b z))).limb 0) 0 := fun hodd ↦ by
    have h1 := hA (.assertInK (.n (l0W z b z)) (.n (l0W z b z)))
      (mem_l0PrepT_half hodd (by simp [l0HalfPackT]))
    have h2 := hA (.const (.n (l0P z b + z / 2)) (word 0 1))
      (mem_l0PrepT_half hodd (by simp [l0HalfPackT]))
    have h3 := hA (.mul (.n (l0P z b + z / 2 + 1)) (.n (l0P z b + z / 2)) (.n (l0W z b z)))
      (mem_l0PrepT_half hodd (by simp [l0HalfPackT]))
    simp only [Atom.Holds] at h1 h2 h3
    have h0 : IsInK (0 : E) := by simpa using ofK_isInK (0 : K)
    refine ⟨h1.1, ?_⟩
    rw [h3, h2, word_y, ← zero_add (y * _), pack64x2_eq h0 h1.1, limb_zero]
  refine ⟨fun j hzj hj ↦ ?_, fun c hc ↦ ?_⟩
  · by_cases hjz : j = z ∧ z % 2 = 1
    · rw [hjz.1]; exact (hhalf hjz.2).1
    · have h := hpack (j / 2 - (z + 1) / 2) (by omega)
      rcases Nat.mod_two_eq_zero_or_one j with e | e
      · rw [show 2 * ((z + 1) / 2 + (j / 2 - (z + 1) / 2)) = j by omega] at h; exact h.1
      · rw [show 2 * ((z + 1) / 2 + (j / 2 - (z + 1) / 2)) + 1 = j by omega] at h; exact h.2.1
  · rw [getD_l0Row z b σ (show 2 * c < 64 by omega), getD_l0Row z b σ (show 2 * c + 1 < 64 by omega)]
    unfold l0Pk
    by_cases h1 : 2 * c + 2 ≤ z
    · rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_left (by omega)]
      have := hA _ (mem_l0PrepT_zero (b := b) (show c < z / 2 by omega))
      simp only [Atom.Holds] at this
      rw [this, word_zero]
      simp [← ofK_eq_ofLimbs]
    · rw [ite_eq_right h1]
      by_cases h2 : 2 * c + 1 ≤ z
      · rw [ite_eq_left h2, ite_eq_left (by omega), ite_eq_right (by omega), (hhalf (by omega)).2,
          show 2 * c + 1 = z by omega]
      · rw [ite_eq_right h2, ite_eq_right (by omega), ite_eq_right (by omega)]
        have h := (hpack (c - (z + 1) / 2) (by omega)).2.2
        rw [show (z + 1) / 2 + (c - (z + 1) / 2) = c by omega] at h
        rw [← h]

/-- The leaf's shape is level 0's. -/
theorem l0Oq_rowShape : l0Oq.RowShape := Or.inl ⟨rfl, rfl⟩

/-- **The leaf hash**: with the padding run `1, 0, 0, 0, 0` at `pr`, the digest is the row's,
`digestHalves (merkleLeafDigest (l0Row z b σ))`. -/
theorem l0Leaf_sound {z b pr kL : ℕ} (hz : z < 32)
    (hP : ∀ a, Stmt.atom a ∈ l0PrepT z b → a.Holds rd σ)
    (hL : ∀ a, Stmt.atom a ∈ oqLeafT l0Oq (l0Pk z b) pr kL → a.Holds rd σ)
    (hpad : σ (.n pr) = word 1 0) (hzr : ∀ i < 4, σ (.n (pr + 1 + i)) = 0) :
    (σ (.n (l0Dig kL)), σ (.n (l0Dig kL + 1))) =
      digestHalves (merkleLeafDigest (l0Row z b σ)) := by
  have hn : l0Oq.ncells = 32 := rfl
  have h := oqLeaf_sound l0Oq_rowShape hL hpad hzr
    (cs := (List.range 32).map fun c ↦
      E.ofLimbs ((l0Row z b σ).getD (2 * c) 0) ((l0Row z b σ).getD (2 * c + 1) 0) 0)
    (by simp [hn])
    (fun j hj ↦ by
      rw [hn] at hj
      rw [(l0Prep_sound hz hP).2 j hj]
      simp [List.getD_eq_getElem?_getD, hj])
    (cellsBytes_packed _ 32 (by rw [length_l0Row (by omega)]))
  have e1 : oqOut l0Oq kL (l0Oq.B - 1) 1 = l0Dig kL + 1 := by
    simp [l0Dig, oqOut, oqBs, Oq.B, Oq.ncells, Oq.I, l0Oq, rate]
  rw [e1] at h
  exact h

/-! ## The fold -/

/-- A level-0 row's lanes: the row from the top down, a hinted word's cell where it is live. -/
theorem getD_lanesOf_l0Row {z b : ℕ} (hz : z < 32)
    (hK : ∀ j, z ≤ j → j < 64 → IsInK (σ (.n (l0W z b j)))) {i : ℕ} :
    (lanesOf 1 (l0Row z b σ)).getD i 0 =
      if i < l0N z then σ (.n (l0W z b (63 - i))) else 0 := by
  have hlen := length_l0Row (z := z) (by omega) b σ
  unfold lanesOf
  rw [ite_eq_left rfl, List.getD_eq_getElem?_getD, List.getElem?_map]
  unfold l0N
  by_cases hi : i < 64
  · have hg := getD_l0Row z b σ (show 63 - i < 64 by omega)
    rw [List.getD_eq_getElem?_getD] at hg
    rw [List.getElem?_reverse (by rw [hlen]; exact hi), hlen, show 64 - 1 - i = 63 - i by omega]
    rw [List.getElem?_eq_getElem (by rw [hlen]; omega)] at hg ⊢
    simp only [Option.getD_some, Option.map_some] at hg ⊢
    rw [hg]
    split
    · rw [ite_eq_right (by omega), ofK_zero]
    · rw [ite_eq_left (by omega)]
      obtain ⟨a, ha⟩ := (isInK_iff _).mp (hK (63 - i) (by omega) (by omega))
      rw [ha]
      simp
  · rw [ite_eq_right (by omega), List.getElem?_eq_none (by simp [hlen]; omega)]
    rfl

/-- **The fold**: where `eqw` holds the eq table of the level's six challenges `alphas`, its
value is `foldRow` of the row's lanes at `alphas`. -/
theorem l0Fold_sound {z D : ℕ} (hz : z < 32) {eqw : V} {b : ℕ}
    (hD : ∀ a, Stmt.atom a ∈ l0DotT z D eqw b → a.Holds rd σ)
    (hK : ∀ j, z ≤ j → j < 64 → IsInK (σ (.n (l0W z b j))))
    {alphas : List E} (hal : alphas.length = 6) (hE : EqwAt rd (σ eqw) alphas) :
    σ (.n (l0Val z D)) = foldRow (lanesOf 1 (l0Row z b σ)) alphas := by
  have hN : l0N z = 64 - z := rfl
  have hlen : (lanesOf 1 (l0Row z b σ)).length = 2 ^ alphas.length := by
    simp [lanesOf, length_l0Row (show z ≤ 64 by omega), hal]
  rw [l0Val, dot_sound (by omega) hD fun l hl ↦ hE l (by rw [hal]; omega),
    foldRow_eq_sum _ _ hlen, hal, show 2 ^ 6 = 64 from rfl,
    ← Finset.sum_range_add_sum_Ico _ (show l0N z ≤ 64 by omega),
    Finset.sum_eq_zero (s := Finset.Ico (l0N z) 64) fun l hl ↦ by
      rw [getD_lanesOf_l0Row hz hK, ite_eq_right (by have := Finset.mem_Ico.mp hl; omega),
        mul_zero], add_zero]
  exact Finset.sum_congr rfl fun l hl ↦ by
    rw [getD_lanesOf_l0Row hz hK, ite_eq_left (Finset.mem_range.mp hl)]

/-! ## The functions -/

/-- **What a row's call gives**, at `z` zero lanes and the eq table at `eqw`: the row is `64`
words, its first `z` zero; `d0, d1` are its leaf digest's halves and `v` its fold at any six
challenges whose eq table `eqw` holds. -/
def L0RowOk (rd : Reader) (z : ℕ) (eqw : E) (row : List K) (d0 d1 v : E) : Prop :=
  row.length = 64 ∧ row.take z = List.replicate z 0 ∧
    (d0, d1) = digestHalves (merkleLeafDigest row) ∧
    ∀ alphas : List E, alphas.length = 6 → EqwAt rd eqw alphas → v = foldRow (lanesOf 1 row) alphas

/-- A row's pieces give `L0RowOk`: its cells, its leaf hash and its fold. -/
theorem l0RowOk_of {z D : ℕ} (hz : z < 32) {eqw : V} {b pr kL : ℕ}
    (hP : ∀ a, Stmt.atom a ∈ l0PrepT z b → a.Holds rd σ)
    (hL : ∀ a, Stmt.atom a ∈ oqLeafT l0Oq (l0Pk z b) pr kL → a.Holds rd σ)
    (hpad : σ (.n pr) = word 1 0) (hzr : ∀ i < 4, σ (.n (pr + 1 + i)) = 0)
    (hD : ∀ a, Stmt.atom a ∈ l0DotT z D eqw b → a.Holds rd σ) :
    L0RowOk rd z (σ eqw) (l0Row z b σ) (σ (.n (l0Dig kL))) (σ (.n (l0Dig kL + 1)))
      (σ (.n (l0Val z D))) :=
  ⟨length_l0Row (by omega) b σ, take_l0Row z b σ, l0Leaf_sound hz hP hL hpad hzr,
    fun _ hal hE ↦ l0Fold_sound hz hD (l0Prep_sound hz hP).1 hal hE⟩

/-! ### Where a piece's atoms sit in the bodies -/

theorem mem_l0RowA_prep {z : ℕ} {s : Stmt} (h : s ∈ l0PrepT z 2) : s ∈ l0RowA z := by
  simp only [l0RowA, List.mem_append]; tauto

theorem mem_l0RowA_pad {z : ℕ} {s : Stmt} (h : s ∈ oqPadT (l0K1 z 2)) : s ∈ l0RowA z := by
  simp only [l0RowA, List.mem_append]; tauto

theorem mem_l0RowA_leaf {z : ℕ} {s : Stmt}
    (h : s ∈ oqLeafT l0Oq (l0Pk z 2) (l0K1 z 2) (l0K1 z 2 + 5)) : s ∈ l0RowA z := by
  simp only [l0RowA, List.mem_append]; tauto

theorem mem_l0RowA_dot {z : ℕ} {s : Stmt} (h : s ∈ l0DotT z (l0F1 z) (.n 0) 2) :
    s ∈ l0RowA z := by
  simp only [l0RowA, List.mem_append]; tauto

theorem mem_l0RowA_store (z : ℕ) :
    Stmt.atom (.load (.n (l0Val z (l0F1 z))) (.n 1) qFold) ∈ l0RowA z := by
  simp only [l0RowA, List.mem_append, List.mem_singleton]; tauto

theorem mem_l0RowsA_prep0 {z : ℕ} {s : Stmt} (h : s ∈ l0PrepT z 3) : s ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append]; tauto

theorem mem_l0RowsA_pad {z : ℕ} {s : Stmt} (h : s ∈ oqPadT (l0K1 z 3)) : s ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append]; tauto

theorem mem_l0RowsA_leaf0 {z : ℕ} {s : Stmt}
    (h : s ∈ oqLeafT l0Oq (l0Pk z 3) (l0K1 z 3) (l0K1 z 3 + 5)) : s ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append]; tauto

theorem mem_l0RowsA_prep1 {z : ℕ} {s : Stmt} (h : s ∈ l0PrepT z (l0B1 z)) : s ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append]; tauto

theorem mem_l0RowsA_leaf1 {z : ℕ} {s : Stmt}
    (h : s ∈ oqLeafT l0Oq (l0Pk z (l0B1 z)) (l0K1 z 3) (l0K1 z (l0B1 z))) : s ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append]; tauto

theorem mem_l0RowsA_dot0 {z : ℕ} {s : Stmt} (h : s ∈ l0DotT z (l0F2 z) (.n 0) 3) :
    s ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append]; tauto

theorem mem_l0RowsA_dot1 {z : ℕ} {s : Stmt} (h : s ∈ l0DotT z (l0F3 z) (.n 0) (l0B1 z)) :
    s ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append]; tauto

theorem mem_l0RowsA_store0 (z : ℕ) :
    Stmt.atom (.load (.n (l0Val z (l0F2 z))) (.n 1) qFold) ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append, List.mem_singleton]; tauto

theorem mem_l0RowsA_store1 (z : ℕ) :
    Stmt.atom (.load (.n (l0Val z (l0F3 z))) (.n 2) qFold) ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append, List.mem_singleton]; tauto

/-- **`level0_row`'s atoms** at `z` zero lanes: the row's fold is stored at the query's cell
`qFold`, and its leaf digest and fold are `L0RowOk`'s. -/
theorem l0RowA_sound {z : ℕ} (hz : z < 32) (hA : ∀ a, Stmt.atom a ∈ l0RowA z → a.Holds rd σ) :
    LoadHolds rd (σ (.n 1)) qFold (σ (.n (l0Val z (l0F1 z)))) ∧
      L0RowOk rd z (σ (.n 0)) (l0Row z 2 σ) (σ (.n (l0Dig (l0K1 z 2 + 5))))
        (σ (.n (l0Dig (l0K1 z 2 + 5) + 1))) (σ (.n (l0Val z (l0F1 z)))) := by
  have hpadA := oqPad_values (rd := rd) (σ := σ) (pr := l0K1 z 2) fun a ha ↦
    hA a (mem_l0RowA_pad ha)
  exact ⟨hA _ (mem_l0RowA_store z), l0RowOk_of hz (fun a ha ↦ hA a (mem_l0RowA_prep ha))
    (fun a ha ↦ hA a (mem_l0RowA_leaf ha)) hpadA.1 hpadA.2 (fun a ha ↦ hA a (mem_l0RowA_dot ha))⟩

/-- **`level0_rows`' atoms** at `z` zero lanes: each row's fold is stored at its query's cell
`qFold`, and its leaf digest and fold are `L0RowOk`'s. -/
theorem l0RowsA_sound {z : ℕ} (hz : z < 32) (hA : ∀ a, Stmt.atom a ∈ l0RowsA z → a.Holds rd σ) :
    LoadHolds rd (σ (.n 1)) qFold (σ (.n (l0Val z (l0F2 z)))) ∧
      LoadHolds rd (σ (.n 2)) qFold (σ (.n (l0Val z (l0F3 z)))) ∧
      L0RowOk rd z (σ (.n 0)) (l0Row z 3 σ) (σ (.n (l0Dig (l0K1 z 3 + 5))))
        (σ (.n (l0Dig (l0K1 z 3 + 5) + 1))) (σ (.n (l0Val z (l0F2 z)))) ∧
      L0RowOk rd z (σ (.n 0)) (l0Row z (l0B1 z) σ)
        (σ (.n (l0Dig (l0K1 z (l0B1 z))))) (σ (.n (l0Dig (l0K1 z (l0B1 z)) + 1)))
        (σ (.n (l0Val z (l0F3 z)))) := by
  have hpadA := oqPad_values (rd := rd) (σ := σ) (pr := l0K1 z 3) fun a ha ↦
    hA a (mem_l0RowsA_pad ha)
  exact ⟨hA _ (mem_l0RowsA_store0 z), hA _ (mem_l0RowsA_store1 z),
    l0RowOk_of hz (fun a ha ↦ hA a (mem_l0RowsA_prep0 ha))
      (fun a ha ↦ hA a (mem_l0RowsA_leaf0 ha)) hpadA.1 hpadA.2
      (fun a ha ↦ hA a (mem_l0RowsA_dot0 ha)),
    l0RowOk_of hz (fun a ha ↦ hA a (mem_l0RowsA_prep1 ha))
      (fun a ha ↦ hA a (mem_l0RowsA_leaf1 ha)) hpadA.1 hpadA.2
      (fun a ha ↦ hA a (mem_l0RowsA_dot1 ha))⟩

/-- **`level0_row`'s body** at `z` zero lanes: it returns its row's leaf digest, the row's fold
at the query's cell `qFold`. -/
theorem l0Row_holds {C : CallRel} {z : ℕ} (hz : z < 32) {rets : List E}
    (h : Stmt.HoldsList C rd σ (l0RowT z) False (fun rs ↦ rs = rets)) :
    ∃ d0 d1 v, rets = [d0, d1] ∧ LoadHolds rd (σ (.n 1)) qFold v ∧
      L0RowOk rd z (σ (.n 0)) (l0Row z 2 σ) d0 d1 v := by
  unfold l0RowT at h
  rw [holdsList_append, holdsList_atoms (l0RowA_atoms z)] at h
  obtain ⟨hA, hT⟩ := h
  simp only [l0RowE, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at hT
  obtain ⟨c0, c1, rfl⟩ := hT
  obtain ⟨hst, hok⟩ := l0RowA_sound hz hA
  refine ⟨_, _, _, rfl, hst, ?_⟩
  rw [c0, c1]
  exact hok

/-- **`level0_rows`' body** at `z` zero lanes: it returns each row's leaf digest, the row's fold
at its query's cell `qFold`. -/
theorem l0Rows_holds {C : CallRel} {z : ℕ} (hz : z < 32) {rets : List E}
    (h : Stmt.HoldsList C rd σ (l0RowsT z) False (fun rs ↦ rs = rets)) :
    ∃ a0 a1 b0 b1 v0 v1, rets = [a0, a1, b0, b1] ∧
      LoadHolds rd (σ (.n 1)) qFold v0 ∧ LoadHolds rd (σ (.n 2)) qFold v1 ∧
      L0RowOk rd z (σ (.n 0)) (l0Row z 3 σ) a0 a1 v0 ∧
      L0RowOk rd z (σ (.n 0)) (l0Row z (l0B1 z) σ) b0 b1 v1 := by
  unfold l0RowsT at h
  rw [holdsList_append, holdsList_atoms (l0RowsA_atoms z)] at h
  obtain ⟨hA, hT⟩ := h
  simp only [l0RowsE, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at hT
  obtain ⟨c0, c1, c2, c3, rfl⟩ := hT
  obtain ⟨hs0, hs1, hok0, hok1⟩ := l0RowsA_sound hz hA
  refine ⟨_, _, _, _, _, _, rfl, hs0, hs1, ?_, ?_⟩
  · rw [c0, c1]; exact hok0
  · rw [c2, c3]; exact hok1

/-! ## A call -/

/-- **The functions of `P` at `z` zero lanes**: entry `z` of `row` finds `level0_row`'s
specialization and entry `z` of `rows` `level0_rows`', with the templates' parameters and
bodies. Off the lists an entry reads `1`, `main`'s index, so every entry is a function's. -/
def L0FnsP (P : Program) (row rows : List FnId) (z : ℕ) : Prop :=
  ∃ fr frs : Fn, P.find? (row.getD z 1) = some fr ∧ fr.params = l0RowParams ∧
    fr.body = l0RowT z ∧
    P.find? (rows.getD z 1) = some frs ∧ frs.params = l0RowsParams ∧ frs.body = l0RowsT z

/-- **The level-0 rows' functions of `P`**: `row` and `rows` list `level0_row`'s and
`level0_rows`' `l0Zeros` specializations, each found with its template. -/
structure L0All (P : Program) (row rows : List FnId) : Prop where
  row_len : row.length = l0Zeros
  rows_len : rows.length = l0Zeros
  fns : ∀ z < l0Zeros, L0FnsP P row rows z

/-- **A call of `level0_row`'s specialization at `z`**: under a call relation unfolding at `V`, on
`[eqw, query]` returning `[d0, d1]` it stores the row's fold `v` at the query's cell `qFold`, with
`L0RowOk` of the row in the callee's frame. -/
theorem l0Row_call {P : Program} {C : CallRel} {V : FrameMap} (hU : UnfoldsVP P rd C V)
    {row rows : List FnId} {z : ℕ} (hz : z < 32) (hfn : L0FnsP P row rows z) {eqw query d0 d1 : E}
    (h : C (row.getD z 1) [eqw, query] [d0, d1]) :
    ∃ v, LoadHolds rd query qFold v ∧
      L0RowOk rd z eqw (l0Row z 2 (V (row.getD z 1) [eqw, query] [d0, d1])) d0 d1 v := by
  obtain ⟨fr, -, hfr, hpr, hbr, -⟩ := hfn
  obtain ⟨fn, hfn', hp, hb⟩ := hU _ _ _ h
  rw [hfr] at hfn'
  cases hfn'
  rw [hbr] at hb
  rw [hpr] at hp
  obtain ⟨e0, e1, v, he, hv, hok⟩ := l0Row_holds hz hb
  simp only [l0RowParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp he
  obtain ⟨rfl, rfl⟩ := he
  rw [hp.2] at hv
  rw [hp.1] at hok
  exact ⟨v, hv, hok⟩

/-- **A call of `level0_rows`' specialization at `z`**: under a call relation unfolding at `V`, on
`[eqw, qa, qb]` it stores each row's fold at its query's cell `qFold`, with `L0RowOk` of each row
in the callee's frame. -/
theorem l0Rows_call {P : Program} {C : CallRel} {V : FrameMap} (hU : UnfoldsVP P rd C V)
    {row rows : List FnId} {z : ℕ} (hz : z < 32) (hfn : L0FnsP P row rows z)
    {eqw qa qb a0 a1 b0 b1 : E} (h : C (rows.getD z 1) [eqw, qa, qb] [a0, a1, b0, b1]) :
    ∃ v0 v1, LoadHolds rd qa qFold v0 ∧ LoadHolds rd qb qFold v1 ∧
      L0RowOk rd z eqw
        (l0Row z 3 (V (rows.getD z 1) [eqw, qa, qb] [a0, a1, b0, b1])) a0 a1 v0 ∧
      L0RowOk rd z eqw
        (l0Row z (l0B1 z) (V (rows.getD z 1) [eqw, qa, qb] [a0, a1, b0, b1])) b0 b1 v1 := by
  obtain ⟨-, frs, -, -, -, hfr, hpr, hbr⟩ := hfn
  obtain ⟨fn, hfn', hp, hb⟩ := hU _ _ _ h
  rw [hfr] at hfn'
  cases hfn'
  rw [hbr] at hb
  rw [hpr] at hp
  obtain ⟨e0, e1, e2, e3, v0, v1, he, hv0, hv1, hok0, hok1⟩ := l0Rows_holds hz hb
  simp only [l0RowsParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  rw [hp.2.1] at hv0
  rw [hp.2.2] at hv1
  rw [hp.1] at hok0 hok1
  exact ⟨v0, v1, hv0, hv1, hok0, hok1⟩

end
end LeanVM.Guest.B1
