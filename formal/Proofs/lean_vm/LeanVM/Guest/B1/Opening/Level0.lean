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
import LeanVM.Core.Value.Tower
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# A level-0 row's leaf digest and fold (`level0_row`, `level0_rows`)

A level-0 leaf is the `n = 64 - z` words of `K` of the lanes the commitment holds, lane 0 first, two a
cell, an odd count's last cell one word. `l0Row z b σ` is the leaf hinted from `b`: the limbs of its
cells, its first `n`.

* `l0Leaf_tops`: the hinted cells' top limbs are zero, an odd count's last cell is in `K`;
  `l0Leaf_sound`: the leaf hash's digest is `merkleLeafDigest` of the leaf. Block `k` of the hash adds
  to the state before it the padded message cells of `l0Cs` (`l0In_val`, from `l0Pad_vals`).
* `conj_sound`: `conjugate`'s value, its hinted limbs pinned; `l0Dot_sound`: a dot product of the cells;
  `l0Fold_sound`: the fold's value is `foldRow` of the leaf's lanes (`lanesOf 0 6`) at the level's
  challenges, where the loaded words are their weights (`foldRow_eq_cells`).
* `l0Row_holds`, `l0Rows_holds`: what the functions' bodies give of their leaves (`L0RowOk`), each
  row's fold at its query's cell `qFold`.
* `l0Row_call`, `l0Rows_call`: the same of a call of a specialization, its leaves read off the
  callee's frame, in a program that finds the functions (`L0FnsP`, `L0All`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-- A list literal of atoms. -/
local macro "l0_atoms" : tactic => `(tactic| (repeat' apply allAtoms_cons) <;> exact allAtoms_nil)

@[expose] public section

variable {rd : Reader} {σ : Val}

/-! ## The leaf -/

/-- The limbs of the cells hinted from `b`, two a cell. -/
def l0Limbs (z b : ℕ) (σ : Val) : List K :=
  (List.range (l0N z)).flatMap fun c ↦ [(σ (.n (b + c))).limb 0, (σ (.n (b + c))).limb 1]

/-- **The leaf hinted from `b`**: its cells' two low limbs, its first `n = 64 - z` words. -/
def l0Row (z b : ℕ) (σ : Val) : List K := (l0Limbs z b σ).take (l0Lanes z)

/-- The leaf's message cells: the hinted values. -/
def l0Cs (z b : ℕ) (σ : Val) : List E := (List.range (l0N z)).map fun m ↦ σ (.n (b + m))

theorem length_l0Limbs (z b : ℕ) (σ : Val) : (l0Limbs z b σ).length = 2 * l0N z :=
  limbPairs_length (l0N z) fun c ↦ ((σ (.n (b + c))).limb 0, (σ (.n (b + c))).limb 1)

theorem length_l0Row (z b : ℕ) (σ : Val) : (l0Row z b σ).length = l0Lanes z := by
  rw [l0Row, List.length_take, length_l0Limbs]
  unfold l0N
  omega

theorem getD_l0Row (z b : ℕ) (σ : Val) (j : ℕ) :
    (l0Row z b σ).getD j 0 = if j < l0Lanes z then
      (if j % 2 = 0 then (σ (.n (b + j / 2))).limb 0 else (σ (.n (b + j / 2))).limb 1) else 0 := by
  have hl := length_l0Row z b σ
  split
  · rename_i hj
    have hj2 : j < 2 * l0N z := by unfold l0N; omega
    have h := limbPairs_getD (l0N z) (fun c ↦ ((σ (.n (b + c))).limb 0, (σ (.n (b + c))).limb 1)) hj2
    rw [l0Row, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, ← List.getD_eq_getElem?_getD]
    exact h
  · rename_i hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

/-- A cell of the leaf past its words is zero. -/
theorem rowCell_of_le {row : List K} {c : ℕ} (h : row.length ≤ 2 * c) : rowCell row c = 0 := by
  have h0 : row.getD (2 * c) 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  have h1 : row.getD (2 * c + 1) 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  rw [rowCell, h0, h1]
  exact zero_eq_ofLimbs.symm

/-- **A hinted cell is the leaf's cell**, its top limb zero, an odd count's last cell in `K`. -/
theorem rowCell_l0Row {z b : ℕ} {c : ℕ} (hc : c < l0N z) (htop : (σ (.n (b + c))).limb 2 = 0)
    (hodd : l0Lanes z % 2 = 1 → (σ (.n (b + l0N z - 1))).limb 1 = 0) :
    rowCell (l0Row z b σ) c = σ (.n (b + c)) := by
  have hN : l0N z = (l0Lanes z + 1) / 2 := rfl
  rw [rowCell, getD_l0Row, getD_l0Row, ite_eq_left (show 2 * c < l0Lanes z by omega),
    ite_eq_left (show 2 * c % 2 = 0 by omega), show 2 * c / 2 = c by omega]
  by_cases h : 2 * c + 1 < l0Lanes z
  · rw [ite_eq_left h, ite_eq_right (show ¬ (2 * c + 1) % 2 = 0 by omega), show (2 * c + 1) / 2 = c by omega]
    exact (eq_ofLimbs_of_limb2 htop).symm
  · have e : b + c = b + l0N z - 1 := by omega
    have h1 : (σ (.n (b + c))).limb 1 = 0 := by rw [e]; exact hodd (by omega)
    rw [ite_eq_right h]
    conv_rhs => rw [eq_ofLimbs_of_limb2 htop, h1]

/-! ## Atoms -/

theorem l0LoadT_atoms (p : V) (k n : ℕ) : AllAtoms (l0LoadT p k n) := fun s hs ↦ by
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hs; exact ⟨_, rfl⟩

theorem l0PrepT_atoms (z b : ℕ) : AllAtoms (l0PrepT z b) := by
  unfold l0PrepT
  refine allAtoms_append (oqRowT_atoms _ _) ?_
  split
  · refine allAtoms_append (by l0_atoms) ?_
    split
    · l0_atoms
    · exact allAtoms_nil
  · exact allAtoms_nil

theorem l0XorT_atoms (z b pr kL k : ℕ) : AllAtoms (l0XorT z b pr kL k) := by
  unfold l0XorT
  refine allAtoms_append (allAtoms_append ?_ ?_) ?_
  · exact fun s hs ↦ by obtain ⟨c, -, rfl⟩ := List.mem_map.mp hs; exact ⟨_, rfl⟩
  · split
    · exact fun s hs ↦ by
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hs
        split <;> exact ⟨_, rfl⟩
    · exact allAtoms_nil
  · split <;> l0_atoms

theorem l0BlockT_atoms (z b pr kL k : ℕ) : AllAtoms (l0BlockT z b pr kL k) := by
  unfold l0BlockT
  split
  · l0_atoms
  · exact allAtoms_append (l0XorT_atoms _ _ _ _ _) (by l0_atoms)

theorem l0LeafT_atoms (z b pr kL : ℕ) : AllAtoms (l0LeafT z b pr kL) :=
  allAtoms_map_flatten fun _ _ ↦ l0BlockT_atoms _ _ _ _ _

theorem conjT_atoms (v k : ℕ) (c : E) : AllAtoms (conjT v k c) := by unfold conjT; l0_atoms

theorem l0DotT_atoms (z w b D : ℕ) : AllAtoms (l0DotT z w b D) :=
  allAtoms_map_flatten fun g _ ↦ by
    unfold l0GroupT l0SumT
    refine allAtoms_append (allAtoms_map_flatten fun i _ ↦ ?_) (allAtoms_cons ?_)
    · split <;> l0_atoms
    · split <;> l0_atoms

theorem l0FoldT_atoms (z w b D : ℕ) : AllAtoms (l0FoldT z w b D) := by
  unfold l0FoldT
  exact allAtoms_append (allAtoms_append (allAtoms_append (l0DotT_atoms _ _ _ _) (l0DotT_atoms _ _ _ _))
    (conjT_atoms _ _ _)) (by l0_atoms)

theorem l0RowA_atoms (z : ℕ) : AllAtoms (l0RowA z) := by
  unfold l0RowA
  exact allAtoms_append (allAtoms_append (allAtoms_append (allAtoms_append (allAtoms_append
    (l0LoadT_atoms _ _ _) (l0PrepT_atoms _ _)) (oqPadT_atoms _)) (l0LeafT_atoms _ _ _ _))
    (l0FoldT_atoms _ _ _ _)) (by l0_atoms)

theorem l0RowsA_atoms (z : ℕ) : AllAtoms (l0RowsA z) := by
  unfold l0RowsA
  exact allAtoms_append (allAtoms_append (allAtoms_append (allAtoms_append (allAtoms_append
    (allAtoms_append (allAtoms_append (allAtoms_append (allAtoms_append (l0LoadT_atoms _ _ _)
    (l0PrepT_atoms _ _)) (oqPadT_atoms _)) (l0LeafT_atoms _ _ _ _)) (l0PrepT_atoms _ _))
    (l0LeafT_atoms _ _ _ _)) (l0FoldT_atoms _ _ _ _)) (by l0_atoms)) (l0FoldT_atoms _ _ _ _)) (by l0_atoms)

/-! ## The leaf's shape -/

/-- The leaf shapes at every count of lanes left out: at least two blocks, more than nine cells, the blocks
before the last reading hinted cells only (an odd count's last one padded), the cells and the even count's padding cell before the `0x80`
cell, the last block's first eight nonzero cells a prefix of `l0E`'s length, and the `0x80` cell the last
block's last byte's. -/
theorem l0_shape : ∀ z < 32, 2 ≤ l0Bk z ∧ 9 < l0N z ∧
    (∀ k < l0Bk z - 1, 17 * k / 2 + 8 < l0N z) ∧ l0N z ≤ l0Lc z + 1 ∧
    (l0Lanes z % 2 = 0 → l0N z ≤ l0Lc z) ∧
    (∀ c < 8, (l0Has z (17 * (l0Bk z - 1) / 2 + c) = true ↔ c < l0E z (l0Bk z - 1))) ∧
    (rate * l0Bk z - 1) / 16 = l0Lc z := by
  decide +kernel

/-- The `0x80` padding constant of the last byte of `B ≥ 1` blocks. -/
theorem byteCell_80 {B : ℕ} (hB : 1 ≤ B) : byteCell (rate * B - 1) 0x80 =
    if (rate * B - 1) % 16 < 8 then word (2 ^ 63) 0 else word 0 (2 ^ 63) := by
  have h : (rate * B - 1) % 16 = 7 ∨ (rate * B - 1) % 16 = 15 := by unfold rate; omega
  unfold byteCell
  rcases h with h | h <;> simp only [h] <;> norm_num

/-- The padding byte `0x01` after `n` words of `K`. -/
theorem byteCell_01 (n : ℕ) : byteCell (8 * n) 1 = if n % 2 = 0 then word 1 0 else word 0 1 := by
  unfold byteCell
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [show 8 * n % 16 = 0 by omega, ite_eq_left h]; norm_num
  · rw [show 8 * n % 16 = 8 by omega, ite_eq_right (show ¬ 8 < 8 by omega), ite_eq_right (show ¬ n % 2 = 0 by omega)]

/-- **The padded message cells of a leaf**: cell `m` up to the `0x80` cell is the cell plus its padding bytes,
`0x01` at the cell of byte `8n` and `0x80` at the `0x80` cell. -/
theorem getD_l0Pad {z : ℕ} (hz : z < 32) (cs : List E) (hcs : cs.length = l0N z) {m : ℕ} (hm : m ≤ l0Lc z) :
    (padCells cs (8 * l0Lanes z)).getD m 0 = cs.getD m 0 +
      (if m = l0Lanes z / 2 then byteCell (8 * l0Lanes z) 1 else 0) + (if m = l0Lc z then l0W80 z else 0) := by
  obtain ⟨hB2, -, -, hle, -, -, hlc⟩ := l0_shape z hz
  have hBk : 8 * l0Lanes z / rate + 1 = l0Bk z := rfl
  have hread : padRead (8 * l0Lanes z) = l0Lc z + 1 := by
    rw [padRead, show 8 * l0Lanes z / rate = l0Bk z - 1 by omega, l0Lc]
  have hl : (cs ++ List.replicate (padRead (8 * l0Lanes z) - cs.length) 0).length = l0Lc z + 1 := by
    simp only [List.length_append, List.length_replicate, hread, hcs]; omega
  unfold padCells padCellsWith
  rw [getD_xorByte_cell _ _ _ _ (by rw [length_xorByte, hl]; omega),
    getD_xorByte_cell _ _ _ _ (by rw [hl]; omega), hBk, hlc, byteCell_80 (by omega),
    show 8 * l0Lanes z / 16 = l0Lanes z / 2 by omega]
  have hbase : (cs ++ List.replicate (padRead (8 * l0Lanes z) - cs.length) 0).getD m 0 = cs.getD m 0 := by
    rcases Nat.lt_or_ge m cs.length with h | h
    · rw [List.getD_append _ _ _ _ h]
    · rw [List.getD_append_right _ _ _ _ h, List.getD_eq_getElem?_getD, List.getElem?_replicate,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
      split <;> rfl
  rw [hbase]
  rfl

/-- `0x01` and `0x80` in one cell. -/
private theorem word_01_80 :
    word 1 0 + word (2 ^ 63) 0 = word (2 ^ 63 + 1) 0 ∧ word 1 0 + word 0 (2 ^ 63) = word 1 (2 ^ 63) := by
  have e : ∀ a b c d : ℕ, word a b + word c d = word (a ^^^ c) (b ^^^ d) := fun a b c d ↦ by
    simp only [word, K.ofBits_xor, add_limbs, K.ofBits_zero, add_zero]
  rw [e, e]
  exact ⟨by norm_num, by norm_num⟩

/-- **The padded message cells' values**: a cell a block adds a value for is that value's word (the hinted
cell, an odd count's last cell padded, or the padding alone), another before the `0x80` cell is zero, and
the `0x80` cell without a value is the constant `l0W`. -/
theorem l0Pad_vals {z b pr : ℕ} (hz : z < 32) (hP : ∀ a, Stmt.atom a ∈ l0PrepT z b → a.Holds rd σ)
    (hpad : σ (.n pr) = word 1 0) :
    (∀ m ≤ l0Lc z, l0Has z m = true →
      (padCells (l0Cs z b σ) (8 * l0Lanes z)).getD m 0 = σ (.n (l0V z b pr m))) ∧
    (∀ m < l0Lc z, l0Has z m = false → (padCells (l0Cs z b σ) (8 * l0Lanes z)).getD m 0 = 0) ∧
    (l0Has z (l0Lc z) = false → (padCells (l0Cs z b σ) (8 * l0Lanes z)).getD (l0Lc z) 0 = l0W z) := by
  obtain ⟨-, h9, -, hle, hev, -, -⟩ := l0_shape z hz
  have hcs : (l0Cs z b σ).length = l0N z := by simp [l0Cs]
  have hN : l0N z = (l0Lanes z + 1) / 2 := rfl
  have hcg : ∀ m, (l0Cs z b σ).getD m 0 = if m < l0N z then σ (.n (b + m)) else 0 := fun m ↦ by
    by_cases hm : m < l0N z <;> simp [l0Cs, List.getD_eq_getElem?_getD, hm]
  have hHas : ∀ m, l0Has z m = true ↔ m < l0N z ∨ (m = l0N z ∧ l0Lanes z % 2 = 0 ∧ m ≠ l0Lc z) := fun m ↦ by
    simp [l0Has, and_assoc]
  refine ⟨fun m hm hh ↦ ?_, fun m hm hh ↦ ?_, fun hh ↦ ?_⟩
  · rw [getD_l0Pad hz _ hcs hm, hcg, byteCell_01, l0V]
    by_cases hq : m + 1 = l0N z ∧ l0Lanes z % 2 = 1
    · -- an odd count's last cell, padded in the leaf's statements
      have hodd : l0Lanes z % 2 = 1 := hq.2
      have mem : ∀ a, Stmt.atom a ∈ (if l0N z = l0Lc z + 1 then
          [Stmt.atom (.const (.n (b + l0N z + 2)) (l0W80 z)),
            .atom (.add (.n (b + l0N z + 3)) (.n (b + l0N z + 1)) (.n (b + l0N z + 2)))] else []) ∨
          a = .const (.n (b + l0N z)) (word 0 1) ∨
          a = .add (.n (b + l0N z + 1)) (.n (b + l0N z - 1)) (.n (b + l0N z)) → a.Holds rd σ := fun a h ↦
        hP a (by
          unfold l0PrepT
          rw [ite_eq_left hodd]
          rcases h with h | rfl | rfl
          · exact List.mem_append_right _ (List.mem_append_right _ h)
          · exact List.mem_append_right _ (List.mem_append_left _ (by simp))
          · exact List.mem_append_right _ (List.mem_append_left _ (by simp)))
      have c1 := mem _ (Or.inr (Or.inl rfl))
      have a1 := mem _ (Or.inr (Or.inr rfl))
      simp only [Atom.Holds] at c1 a1
      rw [ite_eq_left hq, ite_eq_left (by omega : m < l0N z), ite_eq_left (by omega : m = l0Lanes z / 2), ite_eq_right (by omega),
        show b + m = b + l0N z - 1 by omega, l0Q]
      by_cases hb : l0N z = l0Lc z + 1
      · have c2 := mem (.const (.n (b + l0N z + 2)) (l0W80 z)) (Or.inl (by rw [ite_eq_left hb]; simp))
        have a2 := mem (.add (.n (b + l0N z + 3)) (.n (b + l0N z + 1)) (.n (b + l0N z + 2)))
          (Or.inl (by rw [ite_eq_left hb]; simp))
        simp only [Atom.Holds] at c2 a2
        rw [ite_eq_left (by omega : m = l0Lc z), ite_eq_left hb, a2, c2, a1, c1]
      · rw [ite_eq_right (by omega : m ≠ l0Lc z), ite_eq_right hb, a1, c1, add_zero]
    · rw [ite_eq_right hq]
      by_cases hm' : m < l0N z
      · -- a hinted cell: neither padding byte
        rw [ite_eq_left hm', ite_eq_left hm', ite_eq_right (by omega : m ≠ l0Lanes z / 2), ite_eq_right (by omega : m ≠ l0Lc z),
          add_zero, add_zero]
      · obtain ⟨rfl, hev', hne⟩ := ((hHas m).mp hh).resolve_left hm'
        rw [ite_eq_right hm', ite_eq_right hm', ite_eq_left (by omega : l0N z = l0Lanes z / 2), ite_eq_left hev', ite_eq_right hne, hpad,
          zero_add, add_zero]
  · have hge : l0N z ≤ m := by
      by_contra h
      exact absurd ((hHas m).mpr (Or.inl (by omega))) (by rw [hh]; decide)
    have hne : m ≠ l0Lanes z / 2 := by
      intro he
      rcases Nat.mod_two_eq_zero_or_one (l0Lanes z) with h2 | h2
      · exact absurd ((hHas m).mpr (Or.inr ⟨by omega, h2, by omega⟩)) (by rw [hh]; decide)
      · omega
    rw [getD_l0Pad hz _ hcs hm.le, hcg, ite_eq_right (by omega), ite_eq_right hne, ite_eq_right (by omega), add_zero, add_zero]
  · have hge : l0N z ≤ l0Lc z := by
      by_contra h
      exact absurd ((hHas (l0Lc z)).mpr (Or.inl (by omega))) (by rw [hh]; decide)
    rw [getD_l0Pad hz _ hcs le_rfl, hcg, ite_eq_right (by omega), ite_eq_left rfl, zero_add, l0W, l0W80, byteCell_01]
    by_cases he : l0Lanes z % 2 = 0 ∧ l0N z = l0Lc z
    · rw [ite_eq_left (by omega : l0Lc z = l0Lanes z / 2), ite_eq_left he.1, ite_eq_left he]
      split
      · exact word_01_80.1
      · exact word_01_80.2
    · rw [ite_eq_right he]
      have hne : l0Lc z ≠ l0Lanes z / 2 := by
        intro h
        rcases Nat.mod_two_eq_zero_or_one (l0Lanes z) with h2 | h2
        · exact he ⟨h2, by omega⟩
        · omega
      rw [ite_eq_right hne, zero_add]

/-! ## The leaf hash's blocks -/

theorem mem_l0LeafT {z b pr kL k : ℕ} (hk : k < l0Bk z) {a : Atom}
    (ha : Stmt.atom a ∈ l0BlockT z b pr kL k) : Stmt.atom a ∈ l0LeafT z b pr kL :=
  List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, ha⟩

theorem mem_l0LeafT_xor {z b pr kL k : ℕ} (hk : k + 1 < l0Bk z) {a : Atom}
    (ha : Stmt.atom a ∈ l0XorT z b pr kL (k + 1)) : Stmt.atom a ∈ l0LeafT z b pr kL :=
  mem_l0LeafT hk (by rw [l0BlockT, ite_eq_right (Nat.succ_ne_zero k)]; exact List.mem_append_left _ ha)

/-- The leaf hash's blocks have no value slots and no placed write. -/
theorem l0Flags_val (z k : ℕ) : (l0Flags z k).val = false := by
  unfold l0Flags; split <;> rfl

theorem l0Flags_place (z k : ℕ) : (l0Flags z k).place = none := by
  unfold l0Flags; split <;> rfl

theorem l0Flags_odd (z k : ℕ) : (l0Flags z k).odd = Keccak.inLayout k := by
  unfold l0Flags; split <;> rfl

theorem keccakOutCount_l0Flags (z k : ℕ) : keccakOutCount (l0Flags z k) = l0OutN z k := by
  unfold l0Flags l0OutN; split <;> rfl

/-- The state the leaf's block `k` starts from: zero, then block `k - 1`'s outputs. -/
def l0LeafO (z kL : ℕ) (σ : Val) : ℕ → Fin 13 → E
  | 0, _ => 0
  | k + 1, c => σ (.n (l0Out z kL k c))

/-- The cells the leaf's block `k` reads. -/
def l0LeafI (z b pr kL : ℕ) (σ : Val) : ℕ → Fin 13 → E
  | 0, c => if c.val < 9 then σ (.n (b + c.val)) else σ (.n (pr + (c.val - 8)))
  | k + 1, c => if c.val < 9 then σ (.n (l0In z kL (k + 1) c.val)) else σ (.n (l0Out z kL k c.val))

/-- **Block `k`'s `KECCAK`**: its thirteen state cells' words are `l0LeafI`'s, and it holds on its
read words and its outputs' words. -/
theorem l0Block_keccak {z b pr kL k : ℕ} (hk : k < l0Bk z)
    (hA : ∀ a, Stmt.atom a ∈ l0LeafT z b pr kL → a.Holds rd σ) :
    ∃ ins : List V, (∀ c : Fin 13, cells13 (ins.map σ) c = l0LeafI z b pr kL σ k c) ∧
      KeccakHolds (l0Flags z k) (ins.map σ)
        (((List.range (l0OutN z k)).map fun c ↦ V.n (l0Out z kL k c)).map σ) := by
  rcases k with _ | k
  · obtain ⟨-, -, hv⟩ := hA _ (mem_l0LeafT hk (by simp [l0BlockT] : Stmt.atom (.keccak
      (((List.range 9).map fun c ↦ V.n (b + c)) ++ [.n (pr + 1), .n (pr + 2), .n (pr + 3), .n (pr + 4)] ++
        oqZeroSlots pr)
      ((List.range (l0OutN z 0)).map fun c ↦ V.n (l0Out z kL 0 c)) (l0Flags z 0)) ∈ _))
    refine ⟨_, fun c ↦ ?_, hv⟩
    fin_cases c <;> simp [cells13, oqZeroSlots, List.range_succ, l0LeafI]
  · obtain ⟨-, -, hv⟩ := hA _ (mem_l0LeafT hk (by simp [l0BlockT] : Stmt.atom (.keccak
      (((List.range 9).map fun c ↦ V.n (l0In z kL (k + 1) c)) ++
        ((List.range 4).map fun c ↦ V.n (l0Out z kL k (9 + c))) ++ oqZeroSlots pr)
      ((List.range (l0OutN z (k + 1))).map fun c ↦ V.n (l0Out z kL (k + 1) c))
      (l0Flags z (k + 1))) ∈ _))
    refine ⟨_, fun c ↦ ?_, hv⟩
    rw [cells13_block]
    simp only [l0LeafI]
    split
    · rfl
    · rename_i hc
      rw [show 9 + (c.val - 9) = c.val by omega]

/-- Block `k`'s state cells' top limbs are zero: its `KECCAK` reads them. -/
theorem l0Block_tops {z b pr kL k : ℕ} (hk : k < l0Bk z)
    (hA : ∀ a, Stmt.atom a ∈ l0LeafT z b pr kL → a.Holds rd σ) (c : Fin 13) :
    (l0LeafI z b pr kL σ k c).limb 2 = 0 := by
  obtain ⟨ins, hc, hv⟩ := l0Block_keccak hk hA
  rw [← hc c]
  exact ((keccakHolds_noVal (l0Flags_val z k)).mp hv).1 ⟨c.val, by omega⟩

/-- A block before the last writes the state's thirteen cells, their top limbs zero. -/
theorem l0Out_tops {z b pr kL k : ℕ} (hk : k + 1 < l0Bk z)
    (hA : ∀ a, Stmt.atom a ∈ l0LeafT z b pr kL → a.Holds rd σ) {c : ℕ} (hc : c < 13) :
    (σ (.n (l0Out z kL k c))).limb 2 = 0 := by
  obtain ⟨ins, -, hv⟩ := l0Block_keccak (by omega : k < l0Bk z) hA
  have hw := ((keccakHolds_noVal (l0Flags_val z k)).mp hv).2.2
  have hN : l0OutN z k = 13 := by simp [l0OutN, show ¬ k + 1 = l0Bk z by omega]
  simp only [KeccakWrites, l0Flags_place] at hw
  have h := hw ⟨c, hc⟩ (by
    rw [show (l0Flags z k).written = keccakOutCount (l0Flags z k) from rfl,
      keccakOutCount_l0Flags, hN]; exact hc)
  rw [getD_map_range (by rw [hN]; exact hc)] at h
  rw [h]
  rfl

/-- **Block `k + 1`'s input cell `c < 9`**: the state cell before it plus the padded message cell, given the
padded cells' values (`l0Pad_vals`). -/
theorem l0In_val {z b pr kL : ℕ} (hz : z < 32) {k : ℕ} (hk : k + 1 < l0Bk z)
    (hA : ∀ a, Stmt.atom a ∈ l0LeafT z b pr kL → a.Holds rd σ) {P : List E}
    (hP : ∀ m ≤ l0Lc z, l0Has z m = true → P.getD m 0 = σ (.n (l0V z b pr m)))
    (hP0 : ∀ m < l0Lc z, l0Has z m = false → P.getD m 0 = 0)
    (hPc : l0Has z (l0Lc z) = false → P.getD (l0Lc z) 0 = l0W z) {c : ℕ} (hc : c < 9) :
    σ (.n (l0In z kL (k + 1) c)) = σ (.n (l0Out z kL k c)) + P.getD (17 * (k + 1) / 2 + c) 0 := by
  obtain ⟨-, -, hmid, hle, -, hpre, -⟩ := l0_shape z hz
  have hlc : l0Lc z = 17 * (l0Bk z - 1) / 2 + 8 := rfl
  have hm : 17 * (k + 1) / 2 + c ≤ l0Lc z := by
    have : 17 * (k + 1) / 2 ≤ 17 * (l0Bk z - 1) / 2 := Nat.div_le_div_right (by omega)
    omega
  have hxor : ∀ a, Stmt.atom a ∈ l0XorT z b pr kL (k + 1) → a.Holds rd σ :=
    fun a ha ↦ hA a (mem_l0LeafT_xor hk ha)
  -- the middle blocks add a value for each cell
  have hHmid : k + 2 < l0Bk z → ∀ c < 9, l0Has z (17 * (k + 1) / 2 + c) = true := fun h c hc ↦ by
    have := hmid (k + 1) (by omega)
    simp [l0Has]; omega
  have hE8 : k + 2 < l0Bk z → l0E z (k + 1) = 8 := fun h ↦ by simp [l0E, show k + 1 + 1 < l0Bk z by omega]
  -- the last block's prefix
  have hHlast : k + 2 = l0Bk z → ∀ c < 8, (l0Has z (17 * (k + 1) / 2 + c) = true ↔ c < l0E z (k + 1)) :=
    fun h c hc ↦ by
      have := hpre c hc
      rwa [show l0Bk z - 1 = k + 1 by omega] at this
  have hHas : ∀ c < 8, (l0Has z (17 * (k + 1) / 2 + c) = true ↔ c < l0E z (k + 1)) := fun c hc ↦ by
    by_cases h : k + 2 < l0Bk z
    · rw [hE8 h]; exact ⟨fun _ ↦ hc, fun _ ↦ hHmid h c (by omega)⟩
    · exact hHlast (by omega) c hc
  have hEle : l0E z (k + 1) ≤ 8 := by unfold l0E; split <;> omega
  -- the sums
  have hsum : ∀ c, c < 8 → c < l0E z (k + 1) →
      σ (.n (oqBs kL (k + 1) + c)) = σ (.n (l0Out z kL k c)) + σ (.n (l0V z b pr (17 * (k + 1) / 2 + c))) := by
    intro c hc8 hce
    by_cases h4 : c < 4
    · have h := hxor (.add (.n (oqBs kL (k + 1) + c)) (.n (l0Out z kL k c))
        (.n (l0V z b pr (17 * (k + 1) / 2 + c)))) (by
          unfold l0XorT
          simp only [Nat.add_sub_cancel]
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_map.mpr ⟨c, List.mem_range.mpr (by omega), rfl⟩)))
      simpa only [Atom.Holds] using h
    · have hH := (hHas c hc8).mpr hce
      have h := hxor (.add (.n (oqBs kL (k + 1) + 4 + (c - 4))) (.n (l0Out z kL k (4 + (c - 4))))
        (.n (l0V z b pr (17 * (k + 1) / 2 + 4 + (c - 4))))) (by
          unfold l0XorT
          simp only [Nat.add_sub_cancel]
          refine List.mem_append_left _ (List.mem_append_right _ ?_)
          rw [ite_eq_left (by omega)]
          refine List.mem_map.mpr ⟨c - 4, List.mem_range.mpr (by omega), ?_⟩
          rw [ite_eq_left (by rw [show 17 * (k + 1) / 2 + 4 + (c - 4) = 17 * (k + 1) / 2 + c by omega]; exact hH)])
      simp only [Atom.Holds] at h
      rwa [show 4 + (c - 4) = c by omega, show oqBs kL (k + 1) + 4 + (c - 4) = oqBs kL (k + 1) + c by omega,
        show 17 * (k + 1) / 2 + 4 + (c - 4) = 17 * (k + 1) / 2 + c by omega] at h
  by_cases hc8 : c < 8
  · by_cases hce : c < l0E z (k + 1)
    · rw [l0In, ite_eq_left hc8, ite_eq_left (Or.inl hce), hsum c hc8 hce, hP _ hm ((hHas c hc8).mpr hce)]
    · have hH : l0Has z (17 * (k + 1) / 2 + c) = false := by
        cases h : l0Has z (17 * (k + 1) / 2 + c)
        · rfl
        · exact absurd ((hHas c hc8).mp h) hce
      have hlast : k + 2 = l0Bk z := by
        by_contra h
        exact hce (by rw [hE8 (by omega)]; exact hc8)
      rw [hP0 _ (by omega) hH, add_zero, l0In, ite_eq_left hc8]
      by_cases ht : 4 ≤ c ∧ 4 < l0E z (k + 1)
      · rw [ite_eq_left (Or.inr ht)]
        have h := hxor (.copy (.n (oqBs kL (k + 1) + 4 + (c - 4))) (.n (l0Out z kL k (4 + (c - 4))))) (by
          unfold l0XorT
          simp only [Nat.add_sub_cancel]
          refine List.mem_append_left _ (List.mem_append_right _ ?_)
          rw [ite_eq_left ht.2]
          refine List.mem_map.mpr ⟨c - 4, List.mem_range.mpr (by omega), ?_⟩
          rw [ite_eq_right (by rw [show 17 * (k + 1) / 2 + 4 + (c - 4) = 17 * (k + 1) / 2 + c by omega, hH]; decide)])
        simp only [Atom.Holds] at h
        rwa [show 4 + (c - 4) = c by omega, show oqBs kL (k + 1) + 4 + (c - 4) = oqBs kL (k + 1) + c by omega]
          at h
      · rw [ite_eq_right (by omega)]
        rfl
  · obtain rfl : c = 8 := by omega
    rw [l0In, ite_eq_right (by omega)]
    by_cases hH : l0Has z (17 * (k + 1) / 2 + 8) = true
    · have h := hxor (.add (.n (oqBs kL (k + 1) + l0Sv z (k + 1))) (.n (l0Out z kL k 8))
        (.n (l0V z b pr (17 * (k + 1) / 2 + 8)))) (by
          unfold l0XorT
          simp only [Nat.add_sub_cancel]
          refine List.mem_append_right _ ?_
          rw [ite_eq_left hH]
          simp)
      simp only [Atom.Holds] at h
      rw [ite_eq_left hH, add_zero, h, hP _ hm hH]
    · have hlast : 17 * (k + 1) / 2 + 8 = l0Lc z := by
        by_contra hne
        exact hH (hHmid (by omega) 8 (by omega))
      have hH' : l0Has z (17 * (k + 1) / 2 + 8) = false := by simpa using hH
      have c1 := hxor (.const (.n (oqBs kL (k + 1) + l0Sv z (k + 1))) (l0W z)) (by
        unfold l0XorT
        simp only [Nat.add_sub_cancel]
        refine List.mem_append_right _ ?_
        rw [ite_eq_right hH]
        simp)
      have a1 := hxor (.add (.n (oqBs kL (k + 1) + l0Sv z (k + 1) + 1)) (.n (l0Out z kL k 8))
        (.n (oqBs kL (k + 1) + l0Sv z (k + 1)))) (by
          unfold l0XorT
          simp only [Nat.add_sub_cancel]
          refine List.mem_append_right _ ?_
          rw [ite_eq_right hH]
          simp)
      simp only [Atom.Holds] at c1 a1
      rw [ite_eq_right hH, a1, c1, hlast, hPc (by rw [← hlast]; exact hH')]

/-! ## The leaf hash -/

/-- **The hinted cells' top limbs are zero**, and an odd count's last cell is in `K`: a block's `KECCAK`
reads each cell, added to the state before it. -/
theorem l0Leaf_tops {z b pr kL : ℕ} (hz : z < 32) (hP : ∀ a, Stmt.atom a ∈ l0PrepT z b → a.Holds rd σ)
    (hL : ∀ a, Stmt.atom a ∈ l0LeafT z b pr kL → a.Holds rd σ) (hpad : σ (.n pr) = word 1 0) :
    (∀ m < l0N z, (σ (.n (b + m))).limb 2 = 0) ∧
      (l0Lanes z % 2 = 1 → (σ (.n (b + l0N z - 1))).limb 1 = 0) := by
  obtain ⟨hB2, h9, -, hle, -, -, -⟩ := l0_shape z hz
  have hlc : l0Lc z = 17 * (l0Bk z - 1) / 2 + 8 := rfl
  -- an odd count's last cell is in `K`
  have hk1 : l0Lanes z % 2 = 1 → IsInK (σ (.n (b + l0N z - 1))) := fun hodd ↦ by
    have h := hP (.assertInK (.n (b + l0N z - 1)) (.n (b + l0N z - 1))) (by
      unfold l0PrepT
      rw [ite_eq_left hodd]
      exact List.mem_append_right _ (List.mem_append_left _ (by simp)))
    exact h.1
  refine ⟨fun m hm ↦ ?_, fun hodd ↦ (hk1 hodd).1⟩
  by_cases hq : m + 1 = l0N z ∧ l0Lanes z % 2 = 1
  · rw [show b + m = b + l0N z - 1 by omega]
    exact (hk1 hq.2).2
  by_cases h9' : m < 9
  · have := l0Block_tops (k := 0) (by omega) hL ⟨m, by omega⟩
    simpa [l0LeafI, h9'] using this
  -- block `k + 1` reads cell `m` as its cell `c`, the state's cell plus the cell
  obtain ⟨k, hk⟩ : ∃ k, 2 * m / 17 = k + 1 := ⟨2 * m / 17 - 1, by omega⟩
  have hlo : 17 * (k + 1) / 2 ≤ m := by omega
  have hhi : m < 17 * (k + 1) / 2 + 9 := by omega
  have hkB : k + 1 < l0Bk z := by omega
  obtain ⟨hPv, hP0, hPc⟩ := l0Pad_vals (pr := pr) hz hP hpad
  have hin := l0In_val (c := m - 17 * (k + 1) / 2) hz hkB hL hPv hP0 hPc (by omega)
  rw [show 17 * (k + 1) / 2 + (m - 17 * (k + 1) / 2) = m by omega,
    hPv m (by omega) (by simp [l0Has]; omega)] at hin
  have hv : l0V z b pr m = b + m := by
    rw [l0V, ite_eq_right hq, ite_eq_left hm]
  have ht := l0Block_tops hkB hL ⟨m - 17 * (k + 1) / 2, by omega⟩
  simp only [l0LeafI, show m - 17 * (k + 1) / 2 < 9 by omega, ↓reduceIte] at ht
  rw [hin, limb_add, l0Out_tops (by omega) hL (by omega), zero_add, hv] at ht
  exact ht

/-- The bytes of `K` words: eight a word. -/
private theorem length_flatMap_toBytes (row : List K) : (row.flatMap K.toBytes).length = 8 * row.length := by
  induction row with
  | nil => rfl
  | cons w row ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, show w.toBytes.length = 8 from rfl]
    ring

/-- The bytes of zero words are zero. -/
private theorem flatMap_toBytes_zeros (k : ℕ) :
    (List.replicate k (0 : K)).flatMap K.toBytes = List.replicate (8 * k) 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, kBytes_zero, show 8 * (k + 1) = 8 + 8 * k by ring,
      List.replicate_add]

/-- **The leaf hash** (`keccak_cells` of the leaf's cells at `8n` bytes): with the padding run
`1, 0, 0, 0, 0` at `pr`, the digest is the leaf's, `digestHalves (merkleLeafDigest (l0Row z b σ))`. -/
theorem l0Leaf_sound {z b pr kL : ℕ} (hz : z < 32)
    (hP : ∀ a, Stmt.atom a ∈ l0PrepT z b → a.Holds rd σ)
    (hL : ∀ a, Stmt.atom a ∈ l0LeafT z b pr kL → a.Holds rd σ)
    (hpad : σ (.n pr) = word 1 0) (hzr : ∀ i < 4, σ (.n (pr + 1 + i)) = 0) :
    (σ (.n (l0Dig z kL)), σ (.n (l0Dig z kL + 1))) = digestHalves (merkleLeafDigest (l0Row z b σ)) := by
  obtain ⟨hB2, h9, hmid, hle, -, -, -⟩ := l0_shape z hz
  have hlc : l0Lc z = 17 * (l0Bk z - 1) / 2 + 8 := rfl
  have hN : l0N z = (l0Lanes z + 1) / 2 := rfl
  have hBk : 8 * l0Lanes z / rate + 1 = l0Bk z := rfl
  obtain ⟨hPv, hP0, hPc⟩ := l0Pad_vals (pr := pr) hz hP hpad
  set P := padCells (l0Cs z b σ) (8 * l0Lanes z) with hPdef
  set O := oqLeafS P
  -- the cells a block reads: the state's before it plus the padded cells' block
  have hin : ∀ k < l0Bk z, ∀ c : Fin 13, l0LeafI z b pr kL σ k c =
      l0LeafO z kL σ k c + if c.val < 9 then (P.drop (17 * k / 2)).getD c 0 else 0 := by
    intro k hk c
    by_cases hc : c.val < 9
    · rw [ite_eq_left hc, show (P.drop (17 * k / 2)).getD c.val 0 = P.getD (17 * k / 2 + c.val) 0 by
        simp [List.getD_eq_getElem?_getD, List.getElem?_drop]]
      rcases k with _ | k
      · have hv : l0V z b pr c.val = b + c.val := by
          rw [l0V, ite_eq_right (by omega), ite_eq_left (by omega)]
        simp only [l0LeafI, l0LeafO, hc, ↓reduceIte, zero_add, Nat.mul_zero, Nat.zero_div]
        rw [hPv _ (by omega) (by simp [l0Has]; omega), hv]
      · simp only [l0LeafI, l0LeafO, hc, ↓reduceIte]
        exact l0In_val hz hk hL hPv hP0 hPc hc
    · rw [ite_eq_right hc, add_zero]
      rcases k with _ | k
      · simp only [l0LeafI, l0LeafO, hc, ↓reduceIte]
        have := hzr (c.val - 9) (by omega)
        rwa [show pr + 1 + (c.val - 9) = pr + (c.val - 8) by omega] at this
      · simp [l0LeafI, l0LeafO, hc]
  -- block `k` absorbs its block into the state before it
  have hwrite : ∀ k < l0Bk z, (∀ c : Fin 13, l0LeafO z kL σ k c =
        cellsOfState (chainPrev zeroState O k) (Keccak.inLayout k) c) →
      ∀ c : Fin 13, c.val < l0OutN z k →
        (((List.range (l0OutN z k)).map fun c ↦ V.n (l0Out z kL k c)).map σ).getD c.val 0 =
          cellsOfState (O k) (l0Flags z k).outOdd c := by
    intro k hk hprev c hc
    obtain ⟨ins, hcells, hv⟩ := l0Block_keccak hk hL
    have := (hv.out_block (l0Flags_val z k) (S := chainPrev zeroState O k)
      (blk := P.drop (17 * k / 2)) (fun c ↦ by
        rw [hcells, l0Flags_odd, ← hprev c]
        exact hin k hk c)).cell (l0Flags_place z k) c
      (by rw [← keccakOutCount_l0Flags] at hc; exact hc)
    rwa [l0Flags_odd, ← oqLeafS_eq] at this
  -- the states the blocks before the last write
  have hstate : ∀ k, k + 1 < l0Bk z → ∀ c : Fin 13,
      σ (.n (l0Out z kL k c)) = cellsOfState (O k) (Keccak.inLayout (k + 1)) c := by
    intro k
    induction k with
    | zero =>
      intro hk c
      have hON : l0OutN z 0 = 13 := by simp [l0OutN, show ¬ 0 + 1 = l0Bk z by omega]
      have := hwrite 0 (by omega) (fun c ↦ by
        simp [l0LeafO, chainPrev, Value.Keccak.cellsOfState_zero]) c (by rw [hON]; exact c.isLt)
      rw [getD_map_range (by rw [hON]; exact c.isLt)] at this
      simpa [l0Flags, show ¬ 0 + 1 = l0Bk z by omega] using this
    | succ k ih =>
      intro hk c
      have hON : l0OutN z (k + 1) = 13 := by simp [l0OutN, show ¬ k + 1 + 1 = l0Bk z by omega]
      have := hwrite (k + 1) (by omega) (fun c ↦ by
        simp only [l0LeafO, chainPrev, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact ih (by omega) c) c (by rw [hON]; exact c.isLt)
      rw [getD_map_range (by rw [hON]; exact c.isLt)] at this
      simpa [l0Flags, show ¬ k + 1 + 1 = l0Bk z by omega] using this
  -- the last block writes the digest's two cells
  have hlast := hwrite (l0Bk z - 1) (by omega) (fun c ↦ by
    obtain ⟨k, hk⟩ : ∃ k, l0Bk z - 1 = k + 1 := ⟨l0Bk z - 2, by omega⟩
    rw [hk]
    simp only [l0LeafO, chainPrev, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact hstate k (by omega) c)
  have hfo : (l0Flags z (l0Bk z - 1)).outOdd = false := by
    simp [l0Flags, show l0Bk z - 1 + 1 = l0Bk z by omega]
  have hON : l0OutN z (l0Bk z - 1) = 2 := by simp [l0OutN, show l0Bk z - 1 + 1 = l0Bk z by omega]
  have h0 := hlast 0 (by rw [hON]; decide)
  have h1 := hlast 1 (by rw [hON]; decide)
  rw [getD_map_range (by rw [hON]; omega), hfo] at h0
  rw [getD_map_range (by rw [hON]; omega), hfo] at h1
  -- the message cells are the leaf's, zero-extended to whole cells
  obtain ⟨htop, hodd⟩ := l0Leaf_tops hz hP hL hpad
  set row := l0Row z b σ with hrow
  have hlen : row.length = l0Lanes z := length_l0Row z b σ
  set row' := row ++ List.replicate (2 * l0N z - l0Lanes z) 0 with hrow'
  have hgetR : ∀ i, row'.getD i 0 = row.getD i 0 := fun i ↦ by
    rcases Nat.lt_or_ge i row.length with h | h
    · rw [hrow', List.getD_append _ _ _ _ h]
    · rw [hrow', List.getD_append_right _ _ _ _ h, List.getD_eq_getElem?_getD, List.getElem?_replicate,
        List.getD_eq_getElem?_getD (l := row), List.getElem?_eq_none h]
      split <;> rfl
  have hcsR : l0Cs z b σ = (List.range (l0N z)).map fun j ↦
      E.ofLimbs (row'.getD (2 * j) 0) (row'.getD (2 * j + 1) 0) 0 := by
    refine List.map_congr_left fun j hj ↦ ?_
    rw [hgetR, hgetR]
    exact (rowCell_l0Row (List.mem_range.mp hj) (htop j (List.mem_range.mp hj)) hodd).symm
  have hbytes : cellsBytes (l0Cs z b σ) = row.flatMap K.toBytes ++
      List.replicate (8 * (2 * l0N z - l0Lanes z)) 0 := by
    rw [hcsR, cellsBytes_packed row' (l0N z) (by simp [hrow', hlen]; omega), hrow', List.flatMap_append,
      flatMap_toBytes_zeros]
  have hrb : (row.flatMap K.toBytes).length = 8 * l0Lanes z := by rw [length_flatMap_toBytes, hlen]
  -- the chain is Keccak-256 of the leaf's bytes
  have key := final_chain (cells := l0Cs z b σ) (len := 8 * l0Lanes z) (pre := []) (n := 0) (O := O) rfl
    (by simp [l0Cs]; omega)
    (fun j hj ↦ by
      rw [hbytes]
      rcases Nat.lt_or_ge j (row.flatMap K.toBytes).length with h | h
      · omega
      · rw [List.getD_append_right _ _ _ _ h, List.getD_eq_getElem?_getD, List.getElem?_replicate]
        split <;> rfl)
    (fun k _ ↦ oqLeafS_eq P k)
  simp only [List.nil_append] at key
  rw [hbytes, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at key
  rw [show 8 * l0Lanes z / rate = l0Bk z - 1 by omega] at key
  rw [merkleLeafDigest, ← key.2, digestHalves_digestOf]
  have e1 : l0Out z kL (l0Bk z - 1) 1 = l0Dig z kL + 1 := by
    simp only [l0Dig, l0Out]; split <;> omega
  rw [← e1]
  exact Prod.ext h0 h1

/-! ## The conjugate -/

/-- **`conjugate`'s limbs, pinned**: the hinted values are the word's two low limbs, the derived one its top
limb. -/
theorem conj_limbs {v k : ℕ} {c : E} (hA : ∀ a, Stmt.atom a ∈ conjT v k c → a.Holds rd σ) :
    σ (.n k) = ofK ((σ (.n v)).limb 0) ∧ σ (.n (k + 1)) = ofK ((σ (.n v)).limb 1) ∧
      σ (.n (k + 7)) = ofK ((σ (.n v)).limb 2) := by
  have a2 := hA (.add (.n (k + 2)) (.n v) (.n k)) (by simp [conjT])
  have c3 := hA (.const (.n (k + 3)) (word 1 0 1)) (by simp [conjT])
  have m4 := hA (.mul (.n (k + 4)) (.n (k + 2)) (.n (k + 3))) (by simp [conjT])
  have a5 := hA (.add (.n (k + 5)) (.n (k + 4)) (.n (k + 1))) (by simp [conjT])
  have c6 := hA (.const (.n (k + 6)) (word 1 0 1)) (by simp [conjT])
  have m7 := hA (.mul (.n (k + 7)) (.n (k + 5)) (.n (k + 6))) (by simp [conjT])
  have k1 := hA (.assertInK (.n k) (.n (k + 1))) (by simp [conjT])
  have k2 := hA (.assertInK (.n (k + 7)) (.n (k + 7))) (by simp [conjT])
  simp only [Atom.Holds] at a2 c3 m4 a5 c6 m7 k1 k2
  have h7 : σ (.n (k + 7)) = ((σ (.n v) + σ (.n k)) * y⁻¹ + σ (.n (k + 1))) * y⁻¹ := by
    rw [m7, a5, m4, a2, c3, c6, word_y_inv]
  obtain ⟨e0, e1⟩ := (limbs_iff _ _ _).mp ⟨k1.1, k1.2, h7 ▸ k2.1⟩
  exact ⟨e0, e1, by rw [h7, e0, e1, limbs_top]⟩

/-- **`conjugate`**: its value from the word's limbs. -/
theorem conj_value {v k : ℕ} {c : E} (hA : ∀ a, Stmt.atom a ∈ conjT v k c → a.Holds rd σ) :
    σ (.n (k + 13)) = ofK ((σ (.n v)).limb 0) + c * (ofK ((σ (.n v)).limb 1) + c * ofK ((σ (.n v)).limb 2)) := by
  obtain ⟨e0, e1, e7⟩ := conj_limbs hA
  have c8 := hA (.const (.n (k + 8)) c) (by simp [conjT])
  have c9 := hA (.const (.n (k + 9)) c) (by simp [conjT])
  have m10 := hA (.mul (.n (k + 10)) (.n (k + 9)) (.n (k + 7))) (by simp [conjT])
  have a11 := hA (.add (.n (k + 11)) (.n (k + 1)) (.n (k + 10))) (by simp [conjT])
  have m12 := hA (.mul (.n (k + 12)) (.n (k + 8)) (.n (k + 11))) (by simp [conjT])
  have a13 := hA (.add (.n (k + 13)) (.n k) (.n (k + 12))) (by simp [conjT])
  simp only [Atom.Holds] at c8 c9 m10 a11 m12 a13
  rw [a13, m12, a11, m10, c8, c9, e0, e1, e7]

/-! ## The fold -/

/-- A dot product of `m ≥ 1` terms: its last sum. -/
theorem l0Sum_sound {w m k : ℕ} {v : ℕ → ℕ} (hm : 1 ≤ m)
    (hA : ∀ a, Stmt.atom a ∈ l0SumT w v m k → a.Holds rd σ) :
    σ (.n (k + 2 * m - 2)) = ∑ i ∈ Finset.range m, σ (.n (w + i)) * σ (.n (v i)) := by
  have step : ∀ i < m, ∀ a, Stmt.atom a ∈ (if i = 0 then [Stmt.atom (.mul (.n k) (.n w) (.n (v 0)))]
      else [.atom (.mul (.n (k + 2 * i - 1)) (.n (w + i)) (.n (v i))),
        .atom (.add (.n (k + 2 * i)) (.n (k + 2 * i - 2)) (.n (k + 2 * i - 1)))]) → a.Holds rd σ :=
    fun i hi a h ↦ hA a (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, h⟩)
  have h := dotRun_eq (acc := fun i ↦ σ (.n (k + 2 * i))) (w := fun i ↦ σ (.n (w + i)))
    (v := fun i ↦ σ (.n (v i))) hm
    (step 0 (by omega) (.mul (.n k) (.n w) (.n (v 0))) (by simp)) fun i hi ↦ by
      have m1 := step (i + 1) hi (.mul (.n (k + 2 * (i + 1) - 1)) (.n (w + (i + 1))) (.n (v (i + 1)))) (by simp)
      have a1 := step (i + 1) hi (.add (.n (k + 2 * (i + 1))) (.n (k + 2 * (i + 1) - 2))
        (.n (k + 2 * (i + 1) - 1))) (by simp)
      simp only [Atom.Holds] at m1 a1
      rw [a1, m1, show k + 2 * (i + 1) - 2 = k + 2 * i by omega]
  rw [← h, show k + 2 * (m - 1) = k + 2 * m - 2 by omega]

/-- The cells of the groups up to `g`. -/
private theorem l0M_full {z g : ℕ} (hg : g + 1 < l0Gs z) : l0M z g = 8 := by
  unfold l0Gs at hg; unfold l0M; omega

private theorem l0M_pos {z g : ℕ} (hg : g < l0Gs z) : 1 ≤ l0M z g := by
  unfold l0Gs at hg; unfold l0M; omega

/-- **The groups of a dot product up to `g`**: the terms of their cells, each its two weights' product times its
cell. -/
theorem l0Tot_sound {z w b D : ℕ} (hA : ∀ a, Stmt.atom a ∈ l0DotT z w b D → a.Holds rd σ) :
    ∀ g < l0Gs z, σ (.n (l0Tot z D g)) = ∑ n ∈ Finset.range (8 * g + l0M z g),
      σ (.n (w + n % 8)) * σ (.n (w + 8 + n / 8)) * σ (.n (b + n)) := by
  have grp : ∀ g < l0Gs z, ∀ a, Stmt.atom a ∈ l0GroupT z w b D g → a.Holds rd σ := fun g hg a h ↦
    hA a (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨g, List.mem_range.mpr hg, rfl⟩, h⟩)
  -- a group's product
  have hgrp : ∀ g < l0Gs z, σ (.n (l0G D g + 2 * l0M z g - 1)) = ∑ i ∈ Finset.range (l0M z g),
      σ (.n (w + (8 * g + i) % 8)) * σ (.n (w + 8 + (8 * g + i) / 8)) *
        σ (.n (b + (8 * g + i))) := fun g hg ↦ by
    have hp := l0M_pos hg
    have hs := l0Sum_sound hp fun a h ↦ grp g hg a (by
      unfold l0GroupT; exact List.mem_append_left _ h)
    have m1 := grp g hg (.mul (.n (l0G D g + 2 * l0M z g - 1)) (.n (w + 8 + g))
      (.n (l0G D g + 2 * l0M z g - 1 - 1))) (by
        unfold l0GroupT; exact List.mem_append_right _ (List.mem_cons_self))
    simp only [Atom.Holds] at m1
    rw [m1, show l0G D g + 2 * l0M z g - 1 - 1 = l0G D g + 2 * l0M z g - 2 by omega, hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi8 : i < 8 := lt_of_lt_of_le (Finset.mem_range.mp hi) (by unfold l0M; omega)
    rw [show (8 * g + i) % 8 = i by omega, show (8 * g + i) / 8 = g by omega]
    ring
  intro g
  induction g with
  | zero =>
    intro h0
    have h := hgrp 0 h0
    simp only [Nat.mul_zero, Nat.zero_add] at h
    simpa [l0Tot] using h
  | succ g ih =>
    intro hg
    have hf := l0M_full hg
    have a1 := grp (g + 1) hg (.add (.n (l0G D (g + 1) + 2 * l0M z (g + 1) - 1 + 1)) (.n (l0Tot z D g))
      (.n (l0G D (g + 1) + 2 * l0M z (g + 1) - 1))) (by
        unfold l0GroupT
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (by simp)))
    simp only [Atom.Holds] at a1
    rw [show l0Tot z D (g + 1) = l0G D (g + 1) + 2 * l0M z (g + 1) - 1 + 1 by unfold l0Tot; omega, a1,
      ih (by omega), hgrp (g + 1) hg, hf, show 8 * g + 8 = 8 * (g + 1) by ring, Finset.sum_range_add]

/-- **A dot product of the leaf's cells**: over its `l0N z` cells. -/
theorem l0Dot_sound {z w b D : ℕ} (hz : z < 32) (hA : ∀ a, Stmt.atom a ∈ l0DotT z w b D → a.Holds rd σ) :
    σ (.n (l0DotV z D)) = ∑ n ∈ Finset.range (l0N z),
      σ (.n (w + n % 8)) * σ (.n (w + 8 + n / 8)) * σ (.n (b + n)) := by
  have hN : 17 ≤ l0N z := by unfold l0N l0Lanes; omega
  rw [l0DotV, l0Tot_sound hA (l0Gs z - 1) (by unfold l0Gs; omega),
    show 8 * (l0Gs z - 1) + l0M z (l0Gs z - 1) = l0N z by unfold l0M l0Gs; omega]

/-- **A level-0 leaf's fold** (`lanesOf 0 6`), from its cells: `u + s(v)` for their two dot products
with the weights (`foldRow_eq_cells`). -/
theorem foldRow_lanesOf_zero {row : List K} (hrow : row.length ≤ 64) {alphas : List E}
    (hal : alphas.length = 6) :
    foldRow (lanesOf 0 6 row) alphas =
      (∑ j ∈ Finset.range 32, (l0Weights alphas).getD (j % 8) 0 * (l0Weights alphas).getD (8 + j / 8) 0 *
          rowCell row j) +
        conjK (∑ j ∈ Finset.range 32, (l0Weights alphas).getD (12 + j % 8) 0 *
          (l0Weights alphas).getD (20 + j / 8) 0 * rowCell row j) :=
  foldRow_eq_cells (length_lanesOf_zero hrow) (fun l _ ↦ getD_lanesOf_zero 6 row l) hal

/-- **The fold**: where the values from `w` are the weights of the level's six challenges `alphas` and the
cells from `b` a leaf's of at most `2 · l0N z` words, its value is `foldRow` of the leaf's lanes at
`alphas`. -/
theorem l0Fold_sound {z w b D : ℕ} (hz : z < 32)
    (hD : ∀ a, Stmt.atom a ∈ l0FoldT z w b D → a.Holds rd σ)
    {row : List K} (hrow : row.length ≤ 2 * l0N z) (hcell : ∀ c < l0N z, σ (.n (b + c)) = rowCell row c)
    {alphas : List E} (hal : alphas.length = 6)
    (hW : ∀ k < 24, σ (.n (w + k)) = (l0Weights alphas).getD k 0) :
    σ (.n (l0Val z D)) = foldRow (lanesOf 0 6 row) alphas := by
  have hN32 : l0N z ≤ 32 := by unfold l0N l0Lanes; omega
  have mem : ∀ {a}, (Stmt.atom a ∈ l0DotT z w b D ∨ Stmt.atom a ∈ l0DotT z (w + 12) b (l0D2 z D) ∨
      Stmt.atom a ∈ conjT (l0DotV z (l0D2 z D)) (l0Cj z D) (word 0 0 1) ∨
      a = .add (.n (l0Val z D)) (.n (l0DotV z D)) (.n (l0Cj z D + 13))) → a.Holds rd σ := fun h ↦ hD _ (by
    unfold l0FoldT; simp only [List.mem_append, List.mem_singleton, Stmt.atom.injEq]; tauto)
  -- a dot product over all `32` cells: those past the leaf's add nothing
  have hdot : ∀ u D', u ≤ 12 → (∀ a, Stmt.atom a ∈ l0DotT z (w + u) b D' → a.Holds rd σ) →
      σ (.n (l0DotV z D')) = ∑ j ∈ Finset.range 32, (l0Weights alphas).getD (u + j % 8) 0 *
        (l0Weights alphas).getD (u + 8 + j / 8) 0 * rowCell row j := fun u D' hu h ↦ by
    rw [l0Dot_sound hz h, ← Finset.sum_range_add_sum_Ico _ hN32,
      Finset.sum_eq_zero (s := Finset.Ico (l0N z) 32) fun j hj ↦ by
        rw [rowCell_of_le (by have := (Finset.mem_Ico.mp hj).1; omega), mul_zero], add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj : j < l0N z := Finset.mem_range.mp hj
    rw [hcell _ hj, Nat.add_assoc w u, Nat.add_assoc w u, Nat.add_assoc w, hW _ (by omega),
      hW _ (by omega)]
  have hu := hdot 0 D (by omega) fun a h ↦ mem (Or.inl h)
  have hv := hdot 12 (l0D2 z D) le_rfl fun a h ↦ mem (Or.inr (Or.inl h))
  have hc := conj_value (c := word 0 0 1) fun a h ↦ mem (Or.inr (Or.inr (Or.inl h)))
  have hs := mem (Or.inr (Or.inr (Or.inr rfl)))
  simp only [Atom.Holds] at hs
  rw [show word 0 0 1 = E.ofLimbs 0 0 1 from rfl, conjK_eq] at hc
  rw [hs, hc, hu, hv, foldRow_lanesOf_zero (by omega) hal]
  simp only [Nat.zero_add]

/-! ## The functions -/

/-- **What a row's call gives**, at `z` lanes left out and the weights at `eqw`: the leaf is
`l0Lanes z` words; `d0, d1` are its digest's halves and `v` its fold at any six challenges whose
weights `eqw` holds. -/
def L0RowOk (rd : Reader) (z : ℕ) (eqw : E) (row : List K) (d0 d1 v : E) : Prop :=
  row.length = l0Lanes z ∧ (d0, d1) = digestHalves (merkleLeafDigest row) ∧
    ∀ alphas : List E, alphas.length = 6 → FoldTabAt rd 1 eqw alphas →
      v = foldRow (lanesOf 0 6 row) alphas

/-- The weights loaded are the words at their pointer. -/
theorem l0Load_sound {p : V} {k : ℕ} (hA : ∀ a, Stmt.atom a ∈ l0LoadT p k eqw0 → a.Holds rd σ)
    {alphas : List E} (hal : alphas.length = 6) (hE : FoldTabAt rd 1 (σ p) alphas) :
    ∀ c < 24, σ (.n (k + c)) = (l0Weights alphas).getD c 0 := fun c hc ↦ by
  have hE' : WordsAt rd (σ p) (l0Weights alphas) := by simpa [FoldTabAt] using hE
  have h := hA (.load (.n (k + c)) p c) (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)
  exact loadHolds_unique h (hE' c (by rw [length_l0Weights hal]; exact hc))

/-- A row's pieces give `L0RowOk`: its leaf, its leaf hash and its fold. -/
theorem l0RowOk_of {z w D : ℕ} (hz : z < 32) {eqw : V} {b pr kL : ℕ}
    (hW : ∀ a, Stmt.atom a ∈ l0LoadT eqw w eqw0 → a.Holds rd σ)
    (hP : ∀ a, Stmt.atom a ∈ l0PrepT z b → a.Holds rd σ)
    (hL : ∀ a, Stmt.atom a ∈ l0LeafT z b pr kL → a.Holds rd σ)
    (hpad : σ (.n pr) = word 1 0) (hzr : ∀ i < 4, σ (.n (pr + 1 + i)) = 0)
    (hD : ∀ a, Stmt.atom a ∈ l0FoldT z w b D → a.Holds rd σ) :
    L0RowOk rd z (σ eqw) (l0Row z b σ) (σ (.n (l0Dig z kL))) (σ (.n (l0Dig z kL + 1)))
      (σ (.n (l0Val z D))) := by
  obtain ⟨htop, hodd⟩ := l0Leaf_tops hz hP hL hpad
  refine ⟨length_l0Row z b σ, l0Leaf_sound hz hP hL hpad hzr, fun _ hal hE ↦ ?_⟩
  exact l0Fold_sound hz hD (by rw [length_l0Row]; unfold l0N; omega)
    (fun c hc ↦ (rowCell_l0Row hc (htop c hc) hodd).symm) hal (l0Load_sound hW hal hE)

/-! ### Where a piece's atoms sit in the bodies -/

theorem mem_l0RowA_load {z : ℕ} {s : Stmt} (h : s ∈ l0LoadT (.n 0) 2 eqw0) : s ∈ l0RowA z := by
  simp only [l0RowA, List.mem_append]; tauto

theorem mem_l0RowA_prep {z : ℕ} {s : Stmt} (h : s ∈ l0PrepT z l0B) : s ∈ l0RowA z := by
  simp only [l0RowA, List.mem_append]; tauto

theorem mem_l0RowA_pad {z : ℕ} {s : Stmt} (h : s ∈ oqPadT (l0K1 z l0B)) : s ∈ l0RowA z := by
  simp only [l0RowA, List.mem_append]; tauto

theorem mem_l0RowA_leaf {z : ℕ} {s : Stmt}
    (h : s ∈ l0LeafT z l0B (l0K1 z l0B) (l0K1 z l0B + 5)) : s ∈ l0RowA z := by
  simp only [l0RowA, List.mem_append]; tauto

theorem mem_l0RowA_fold {z : ℕ} {s : Stmt} (h : s ∈ l0FoldT z 2 l0B (l0F1 z)) :
    s ∈ l0RowA z := by
  simp only [l0RowA, List.mem_append]; tauto

theorem mem_l0RowA_store (z : ℕ) :
    Stmt.atom (.load (.n (l0Val z (l0F1 z))) (.n 1) qFold) ∈ l0RowA z := by
  simp only [l0RowA, List.mem_append, List.mem_singleton]; tauto

theorem mem_l0RowsA_load {z : ℕ} {s : Stmt} (h : s ∈ l0LoadT (.n 0) 3 eqw0) : s ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append]; tauto

theorem mem_l0RowsA_prep0 {z : ℕ} {s : Stmt} (h : s ∈ l0PrepT z l0B0) : s ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append]; tauto

theorem mem_l0RowsA_pad {z : ℕ} {s : Stmt} (h : s ∈ oqPadT (l0K1 z l0B0)) : s ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append]; tauto

theorem mem_l0RowsA_leaf0 {z : ℕ} {s : Stmt}
    (h : s ∈ l0LeafT z l0B0 (l0K1 z l0B0) (l0K1 z l0B0 + 5)) : s ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append]; tauto

theorem mem_l0RowsA_prep1 {z : ℕ} {s : Stmt} (h : s ∈ l0PrepT z (l0B1 z)) : s ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append]; tauto

theorem mem_l0RowsA_leaf1 {z : ℕ} {s : Stmt}
    (h : s ∈ l0LeafT z (l0B1 z) (l0K1 z l0B0) (l0K1 z (l0B1 z))) : s ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append]; tauto

theorem mem_l0RowsA_fold0 {z : ℕ} {s : Stmt} (h : s ∈ l0FoldT z 3 l0B0 (l0F2 z)) :
    s ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append]; tauto

theorem mem_l0RowsA_fold1 {z : ℕ} {s : Stmt} (h : s ∈ l0FoldT z 3 (l0B1 z) (l0F3 z)) :
    s ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append]; tauto

theorem mem_l0RowsA_store0 (z : ℕ) :
    Stmt.atom (.load (.n (l0Val z (l0F2 z))) (.n 1) qFold) ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append, List.mem_singleton]; tauto

theorem mem_l0RowsA_store1 (z : ℕ) :
    Stmt.atom (.load (.n (l0Val z (l0F3 z))) (.n 2) qFold) ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append, List.mem_singleton]; tauto

/-- **`level0_row`'s atoms** at `z` lanes left out: the row's fold is stored at the query's cell
`qFold`, and its leaf digest and fold are `L0RowOk`'s. -/
theorem l0RowA_sound {z : ℕ} (hz : z < 32) (hA : ∀ a, Stmt.atom a ∈ l0RowA z → a.Holds rd σ) :
    LoadHolds rd (σ (.n 1)) qFold (σ (.n (l0Val z (l0F1 z)))) ∧
      L0RowOk rd z (σ (.n 0)) (l0Row z l0B σ) (σ (.n (l0Dig z (l0K1 z l0B + 5))))
        (σ (.n (l0Dig z (l0K1 z l0B + 5) + 1))) (σ (.n (l0Val z (l0F1 z)))) := by
  have hpadA := oqPad_values (rd := rd) (σ := σ) (pr := l0K1 z l0B) fun a ha ↦
    hA a (mem_l0RowA_pad ha)
  exact ⟨hA _ (mem_l0RowA_store z), l0RowOk_of hz (fun a ha ↦ hA a (mem_l0RowA_load ha))
    (fun a ha ↦ hA a (mem_l0RowA_prep ha))
    (fun a ha ↦ hA a (mem_l0RowA_leaf ha)) hpadA.1 hpadA.2 (fun a ha ↦ hA a (mem_l0RowA_fold ha))⟩

/-- **`level0_rows`' atoms** at `z` lanes left out: each row's fold is stored at its query's cell
`qFold`, and its leaf digest and fold are `L0RowOk`'s. -/
theorem l0RowsA_sound {z : ℕ} (hz : z < 32) (hA : ∀ a, Stmt.atom a ∈ l0RowsA z → a.Holds rd σ) :
    LoadHolds rd (σ (.n 1)) qFold (σ (.n (l0Val z (l0F2 z)))) ∧
      LoadHolds rd (σ (.n 2)) qFold (σ (.n (l0Val z (l0F3 z)))) ∧
      L0RowOk rd z (σ (.n 0)) (l0Row z l0B0 σ) (σ (.n (l0Dig z (l0K1 z l0B0 + 5))))
        (σ (.n (l0Dig z (l0K1 z l0B0 + 5) + 1))) (σ (.n (l0Val z (l0F2 z)))) ∧
      L0RowOk rd z (σ (.n 0)) (l0Row z (l0B1 z) σ)
        (σ (.n (l0Dig z (l0K1 z (l0B1 z))))) (σ (.n (l0Dig z (l0K1 z (l0B1 z)) + 1)))
        (σ (.n (l0Val z (l0F3 z)))) := by
  have hpadA := oqPad_values (rd := rd) (σ := σ) (pr := l0K1 z l0B0) fun a ha ↦
    hA a (mem_l0RowsA_pad ha)
  exact ⟨hA _ (mem_l0RowsA_store0 z), hA _ (mem_l0RowsA_store1 z),
    l0RowOk_of hz (fun a ha ↦ hA a (mem_l0RowsA_load ha))
      (fun a ha ↦ hA a (mem_l0RowsA_prep0 ha))
      (fun a ha ↦ hA a (mem_l0RowsA_leaf0 ha)) hpadA.1 hpadA.2
      (fun a ha ↦ hA a (mem_l0RowsA_fold0 ha)),
    l0RowOk_of hz (fun a ha ↦ hA a (mem_l0RowsA_load ha))
      (fun a ha ↦ hA a (mem_l0RowsA_prep1 ha))
      (fun a ha ↦ hA a (mem_l0RowsA_leaf1 ha)) hpadA.1 hpadA.2
      (fun a ha ↦ hA a (mem_l0RowsA_fold1 ha))⟩

/-- **`level0_row`'s body** at `z` lanes left out: it returns its row's leaf digest, the row's fold
at the query's cell `qFold`. -/
theorem l0Row_holds {C : CallRel} {z : ℕ} (hz : z < 32) {rets : List E}
    (h : Stmt.HoldsList C rd σ (l0RowT z) False (fun rs ↦ rs = rets)) :
    ∃ d0 d1 v, rets = [d0, d1] ∧ LoadHolds rd (σ (.n 1)) qFold v ∧
      L0RowOk rd z (σ (.n 0)) (l0Row z l0B σ) d0 d1 v := by
  unfold l0RowT at h
  rw [holdsList_append, holdsList_atoms (l0RowA_atoms z)] at h
  obtain ⟨hA, hT⟩ := h
  simp only [l0RowE, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at hT
  obtain ⟨c0, c1, rfl⟩ := hT
  obtain ⟨hst, hok⟩ := l0RowA_sound hz hA
  refine ⟨_, _, _, rfl, hst, ?_⟩
  rw [c0, c1]
  exact hok

/-- **`level0_rows`' body** at `z` lanes left out: it returns each row's leaf digest, the row's fold
at its query's cell `qFold`. -/
theorem l0Rows_holds {C : CallRel} {z : ℕ} (hz : z < 32) {rets : List E}
    (h : Stmt.HoldsList C rd σ (l0RowsT z) False (fun rs ↦ rs = rets)) :
    ∃ a0 a1 b0 b1 v0 v1, rets = [a0, a1, b0, b1] ∧
      LoadHolds rd (σ (.n 1)) qFold v0 ∧ LoadHolds rd (σ (.n 2)) qFold v1 ∧
      L0RowOk rd z (σ (.n 0)) (l0Row z l0B0 σ) a0 a1 v0 ∧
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

/-- **The functions of `P` at `z` lanes left out**: entry `z` of `row` finds `level0_row`'s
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
      L0RowOk rd z eqw (l0Row z l0B (V (row.getD z 1) [eqw, query] [d0, d1])) d0 d1 v := by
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
`[eqw, qa, qb]` it stores each row's fold at its query's cell `qFold`, with `L0RowOk` of each leaf
in the callee's frame. -/
theorem l0Rows_call {P : Program} {C : CallRel} {V : FrameMap} (hU : UnfoldsVP P rd C V)
    {row rows : List FnId} {z : ℕ} (hz : z < 32) (hfn : L0FnsP P row rows z)
    {eqw qa qb a0 a1 b0 b1 : E} (h : C (rows.getD z 1) [eqw, qa, qb] [a0, a1, b0, b1]) :
    ∃ v0 v1, LoadHolds rd qa qFold v0 ∧ LoadHolds rd qb qFold v1 ∧
      L0RowOk rd z eqw
        (l0Row z l0B0 (V (rows.getD z 1) [eqw, qa, qb] [a0, a1, b0, b1])) a0 a1 v0 ∧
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
