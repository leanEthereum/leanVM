/-
  Guest.Functions.Opening.Level0

  `level0_row` and `level0_rows`: a row's leaf digest and fold, from their templates.
-/

module

public import Guest.Functions.Opening.Level0T
public import Guest.Functions.Opening.QueriesLeaf
public import Guest.Functions.Main.FramesP
public import Guest.Functions.Opening.Interface
public import Guest.Functions.Opening.FoldAlg
import Guest.Functions.Opening.QueriesRow
import Guest.Value.Tower
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.NormNum

/-!
# A level-0 row's leaf digest and fold (`level0_row`, `level0_rows`)

A level-0 leaf is `64` words of `K`, the first `z` the zeros of the lanes the commitment leaves
out. `l0Row z b σ` is the row hinted from `b`: `z` zeros, then the hinted words.

* `l0Prep_sound`: the hinted words are in `K`, and the leaf's cells are the row's words two by
  two; `l0Leaf_sound`: the leaf hash's digest is `merkleLeafDigest` of the row.
* `l0Fold_sound`: the fold's value is `foldRowE` of the row's lanes (the row reversed) at the
  point, the rounds read at `coefs` (`FoldAlg.guestFoldLive_value`).
* `l0Row_holds`, `l0Rows_holds`: what the functions' bodies give of their rows (`L0RowOk`), each
  row's point read at its query's cell `0` and its fold at the query's cell `qFold`.
* `l0Row_call`, `l0Rows_call`: the same of a call of a specialization, its rows read off the
  callee's frame, in a program that finds the functions (`L0FnsP`, `L0All`).
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common.KeccakHash Common.Parameters
open Pcs.Verifier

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

theorem l0LoadsT_atoms (z R F : ℕ) (coefs : V) (j : ℕ) : AllAtoms (l0LoadsT z R F coefs j) := by
  unfold l0LoadsT; l0_atoms

theorem l0HalfT_atoms (z R F : ℕ) (x : V) (b j r : ℕ) : AllAtoms (l0HalfT z R F x b j r) := by
  unfold l0HalfT
  refine allAtoms_append (allAtoms_append (by l0_atoms) (allAtoms_map_flatten fun _ _ ↦ ?_)) ?_
  · l0_atoms
  · split
    · l0_atoms
    · exact allAtoms_nil

theorem l0RowA_atoms (z : ℕ) : AllAtoms (l0RowA z) := by
  unfold l0RowA
  exact allAtoms_append (allAtoms_append (allAtoms_append (allAtoms_append (l0PrepT_atoms _ _)
    (oqPadT_atoms _)) (oqLeafT_atoms _ _ _ _)) (by l0_atoms)) (allAtoms_map_flatten fun _ _ ↦
      allAtoms_append (l0LoadsT_atoms _ _ _ _ _) (l0HalfT_atoms _ _ _ _ _ _ _))

theorem l0RowsA_atoms (z : ℕ) : AllAtoms (l0RowsA z) := by
  unfold l0RowsA
  exact allAtoms_append (allAtoms_append (allAtoms_append (allAtoms_append (allAtoms_append
    (allAtoms_append (l0PrepT_atoms _ _) (oqPadT_atoms _)) (oqLeafT_atoms _ _ _ _))
    (l0PrepT_atoms _ _)) (oqLeafT_atoms _ _ _ _)) (by l0_atoms))
    (allAtoms_map_flatten fun _ _ ↦ allAtoms_append (allAtoms_append
      (l0LoadsT_atoms _ _ _ _ _) (l0HalfT_atoms _ _ _ _ _ _ _)) (l0HalfT_atoms _ _ _ _ _ _ _))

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
      σ (.n (q + 2)) = E.ofLimbs ((σ (.n w0)).limb 0) ((σ (.n w1)).limb 0) := by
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
        E.ofLimbs ((l0Row z b σ).getD (2 * c) 0) ((l0Row z b σ).getD (2 * c + 1) 0) := by
  have hpack : ∀ i < 32 - (z + 1) / 2, _ := fun i hi ↦
    l0Pack_sound (rd := rd) (σ := σ) fun a h ↦ hA a (mem_l0PrepT_pack hi h)
  have hhalf : z % 2 = 1 → IsInK (σ (.n (l0W z b z))) ∧
      σ (.n (l0P z b + z / 2 + 1)) = E.ofLimbs 0 ((σ (.n (l0W z b z))).limb 0) := fun hodd ↦ by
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
      E.ofLimbs ((l0Row z b σ).getD (2 * c) 0) ((l0Row z b σ).getD (2 * c + 1) 0))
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

/-- The rounds a fold reads: round `j`'s `α, β` at its first two values. -/
def l0Rounds (z R F : ℕ) (σ : Val) : List FoldRound :=
  (List.range 6).map fun j ↦ ⟨σ (.n (l0RK z R F j)), σ (.n (l0RK z R F j + 1))⟩

theorem l0Rounds_getD {z R F : ℕ} {σ : Val} {j : ℕ} (hj : j < 6) :
    (l0Rounds z R F σ).getD j ⟨0, 0⟩ = ⟨σ (.n (l0RK z R F j)), σ (.n (l0RK z R F j + 1))⟩ := by
  simp [l0Rounds, List.getD_eq_getElem?_getD, hj]

/-- The live lanes halve, rounded up, each round. -/
theorem l0L_succ (z j : ℕ) : l0L z (j + 1) = (l0L z j + 1) / 2 := by
  unfold l0L
  have hp := Nat.two_pow_pos j
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.add_div_right _ hp]
  congr 2
  omega

theorem l0L_zero (z : ℕ) : l0L z 0 = l0N z := by simp [l0L]

theorem mem_l0HalfT_head {z R F : ℕ} {x : V} {b j r : ℕ} {a : Atom}
    (h : Stmt.atom a ∈ [Stmt.atom (.mul (.n (l0HK z R F j r)) (.n (l0RK z R F j + 1)) x),
      .atom (.add (.n (l0HK z R F j r + 1)) (.n (l0RK z R F j)) (.n (l0HK z R F j r)))]) :
    Stmt.atom a ∈ l0HalfT z R F x b j r := by
  unfold l0HalfT
  exact List.mem_append_left _ (List.mem_append_left _ h)

theorem mem_l0HalfT_out {z R F : ℕ} {x : V} {b j r m : ℕ} (hm : m < l0L z j / 2) {a : Atom}
    (h : Stmt.atom a ∈ [Stmt.atom (.mul (.n (l0HK z R F j r + 2 + 2 * m))
        (.n (l0HK z R F j r + 1)) (.n (l0LoHi z R F b j r m).1)),
      .atom (.add (.n (l0HK z R F j r + 2 + 2 * m + 1)) (.n (l0LoHi z R F b j r m).2)
        (.n (l0HK z R F j r + 2 + 2 * m)))]) :
    Stmt.atom a ∈ l0HalfT z R F x b j r := by
  unfold l0HalfT
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩, h⟩))

theorem mem_l0HalfT_last {z R F : ℕ} {x : V} {b j r : ℕ} (hodd : l0L z j % 2 = 1) :
    Stmt.atom (.mul (.n (l0HK z R F j r + 2 + 2 * (l0L z j / 2))) (.n (l0HK z R F j r + 1))
      (.n (l0LoHi z R F b j r (l0L z j / 2)).1)) ∈ l0HalfT z R F x b j r := by
  unfold l0HalfT
  exact List.mem_append_right _ (by rw [ite_eq_left hodd]; exact List.mem_cons_self ..)

/-- **A row's part of a round**: `t = α + β·x`; a pair of live lanes folds to `hi + t·lo`, a last
live lane alone to `t·lo`. -/
theorem l0Half_sound {z R F : ℕ} {x : V} {b j r : ℕ}
    (hA : ∀ a, Stmt.atom a ∈ l0HalfT z R F x b j r → a.Holds rd σ) :
    σ (.n (l0HK z R F j r + 1)) =
        σ (.n (l0RK z R F j)) + σ (.n (l0RK z R F j + 1)) * σ x ∧
      (∀ m, 2 * m + 2 ≤ l0L z j → σ (.n (l0Acc z R F j r m)) =
        σ (.n (l0LoHi z R F b j r m).2) +
          σ (.n (l0HK z R F j r + 1)) * σ (.n (l0LoHi z R F b j r m).1)) ∧
      ∀ m, 2 * m + 1 = l0L z j → σ (.n (l0Acc z R F j r m)) =
        σ (.n (l0HK z R F j r + 1)) * σ (.n (l0LoHi z R F b j r m).1) := by
  have m0 := hA _ (mem_l0HalfT_head (b := b) (List.mem_cons_self ..))
  have a1 := hA _ (mem_l0HalfT_head (b := b) (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  simp only [Atom.Holds] at m0 a1
  refine ⟨by rw [a1, m0], fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · have hmul := hA _ (mem_l0HalfT_out (m := m) (by omega) (List.mem_cons_self ..))
    have hadd := hA _ (mem_l0HalfT_out (m := m) (by omega)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    simp only [Atom.Holds] at hmul hadd
    rw [l0Acc, ite_eq_left hm, hadd, hmul]
  · have hmul := hA _ (mem_l0HalfT_last (x := x) (b := b) (r := r) (R := R) (F := F) (by omega))
    simp only [Atom.Holds] at hmul
    rw [show l0L z j / 2 = m by omega] at hmul
    rw [l0Acc, ite_eq_right (by omega), Nat.add_zero, hmul]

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

/-- **The fold**: its value is `foldRowE` of the row's lanes at the point, the rounds read at
`coefs`. -/
theorem l0Fold_sound {z R F : ℕ} (hz : z < 32) {coefs x : V} {b r : ℕ}
    (hLd : ∀ j < 6, ∀ a, Stmt.atom a ∈ l0LoadsT z R F coefs j → a.Holds rd σ)
    (hH : ∀ j < 6, ∀ a, Stmt.atom a ∈ l0HalfT z R F x b j r → a.Holds rd σ)
    (hK : ∀ j, z ≤ j → j < 64 → IsInK (σ (.n (l0W z b j)))) :
    RoundsAt rd (σ coefs) (l0Rounds z R F σ) ∧
      σ (.n (l0Val z R F r)) =
        foldRowE (lanesOf 1 (l0Row z b σ)) (σ x) (l0Rounds z R F σ) := by
  have hlen : (l0Rounds z R F σ).length = 6 := by simp [l0Rounds]
  have hN : l0N z = 64 - z := rfl
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · rw [hlen] at hj
    rw [l0Rounds_getD hj]
    have l0 := hLd j hj (.load (.n (l0RK z R F j)) coefs (2 * j)) (by simp [l0LoadsT])
    have l1 := hLd j hj (.load (.n (l0RK z R F j + 1)) coefs (2 * j + 1)) (by simp [l0LoadsT])
    exact ⟨l0, l1⟩
  · have hlane := fun i ↦ getD_lanesOf_l0Row (σ := σ) (b := b) hz hK (i := i)
    refine guestFoldLive_value hlen (by norm_num)
      (by simp [lanesOf, length_l0Row (show z ≤ 64 by omega)]) (live := l0L z)
      (acc := fun j m ↦ σ (.n (l0Acc z R F j r m))) (ts := fun j ↦ σ (.n (l0HK z R F j r + 1)))
      (l0L_succ z) (by rw [l0L_zero]; omega)
      (fun i hi ↦ by rw [l0L_zero] at hi; rw [hlane, ite_eq_right (by omega)])
      (fun j hj ↦ by rw [l0Rounds_getD hj]; exact (l0Half_sound (hH j hj)).1)
      (fun m hm ↦ ?_) (fun m hm ↦ ?_) (fun j hj m hm ↦ ?_) (fun j hj m hm ↦ ?_)
    · have h := (l0Half_sound (hH 0 (by norm_num))).2.1 m hm
      rw [l0L_zero] at hm
      rw [h, hlane, hlane, ite_eq_left (by omega), ite_eq_left (by omega)]
      simp only [l0LoHi, ↓reduceIte]
      rw [show 63 - (2 * m + 1) = 62 - 2 * m by omega]
    · have h := (l0Half_sound (hH 0 (by norm_num))).2.2 m hm
      rw [l0L_zero] at hm
      rw [h, hlane, ite_eq_left (by omega)]
      simp only [l0LoHi, ↓reduceIte]
    · rw [(l0Half_sound (hH (j + 1) hj)).2.1 m hm]
      simp only [l0LoHi, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    · rw [(l0Half_sound (hH (j + 1) hj)).2.2 m hm]
      simp only [l0LoHi, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]

/-! ## The functions -/

/-- **What a row's call gives**, at `z` zero lanes, the challenges at `coefs` and the point `x`:
the row is `64` words, its first `z` zero; `d0, d1` are its leaf digest's halves and `v` its fold
at `x`, by some rounds read at `coefs`. -/
def L0RowOk (rd : Reader) (z : ℕ) (coefs x : E) (row : List K) (d0 d1 v : E) : Prop :=
  row.length = 64 ∧ row.take z = List.replicate z 0 ∧
    (d0, d1) = digestHalves (merkleLeafDigest row) ∧
    ∃ rounds : List FoldRound, rounds.length = 6 ∧ RoundsAt rd coefs rounds ∧
      v = foldRowE (lanesOf 1 row) x rounds

/-- A row's pieces give `L0RowOk`: its cells, its leaf hash and its part of the fold. -/
theorem l0RowOk_of {z R F : ℕ} (hz : z < 32) {coefs x : V} {b r pr kL : ℕ}
    (hP : ∀ a, Stmt.atom a ∈ l0PrepT z b → a.Holds rd σ)
    (hL : ∀ a, Stmt.atom a ∈ oqLeafT l0Oq (l0Pk z b) pr kL → a.Holds rd σ)
    (hpad : σ (.n pr) = word 1 0) (hzr : ∀ i < 4, σ (.n (pr + 1 + i)) = 0)
    (hLd : ∀ j < 6, ∀ a, Stmt.atom a ∈ l0LoadsT z R F coefs j → a.Holds rd σ)
    (hH : ∀ j < 6, ∀ a, Stmt.atom a ∈ l0HalfT z R F x b j r → a.Holds rd σ) :
    L0RowOk rd z (σ coefs) (σ x) (l0Row z b σ) (σ (.n (l0Dig kL))) (σ (.n (l0Dig kL + 1)))
      (σ (.n (l0Val z R F r))) := by
  obtain ⟨hRA, hv⟩ := l0Fold_sound hz hLd hH (l0Prep_sound hz hP).1
  exact ⟨length_l0Row (by omega) b σ, take_l0Row z b σ, l0Leaf_sound hz hP hL hpad hzr,
    _, by simp [l0Rounds], hRA, hv⟩

theorem mem_l0RoundsT {α : Type} {f : ℕ → List α} {j : ℕ} (hj : j < 6) {a : α} (h : a ∈ f j) :
    a ∈ ((List.range 6).map f).flatten :=
  List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, h⟩

/-! ### Where a piece's atoms sit in the bodies -/

theorem mem_l0RowA_prep {z : ℕ} {s : Stmt} (h : s ∈ l0PrepT z 2) : s ∈ l0RowA z := by
  simp only [l0RowA, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl h)))

theorem mem_l0RowA_pad {z : ℕ} {s : Stmt} (h : s ∈ oqPadT (l0K1 z 2)) : s ∈ l0RowA z := by
  simp only [l0RowA, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr h)))

theorem mem_l0RowA_leaf {z : ℕ} {s : Stmt}
    (h : s ∈ oqLeafT l0Oq (l0Pk z 2) (l0K1 z 2) (l0K1 z 2 + 5)) : s ∈ l0RowA z := by
  simp only [l0RowA, List.mem_append]; exact Or.inl (Or.inl (Or.inr h))

theorem mem_l0RowA_point (z : ℕ) : Stmt.atom (.load (.n (l0X1 z)) (.n 1) 0) ∈ l0RowA z := by
  simp only [l0RowA, List.mem_append]; exact Or.inl (Or.inr (List.mem_singleton.mpr rfl))

theorem mem_l0RowA_round {z j : ℕ} (hj : j < 6) {s : Stmt}
    (h : s ∈ l0LoadsT z 1 (l0F1 z) (.n 0) j ++ l0HalfT z 1 (l0F1 z) (.n (l0X1 z)) 2 j 0) :
    s ∈ l0RowA z := by
  simp only [l0RowA, List.mem_append]; exact Or.inr (mem_l0RoundsT hj h)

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

theorem mem_l0RowsA_points {z : ℕ} {s : Stmt}
    (h : s ∈ [Stmt.atom (.load (.n (l0X2 z)) (.n 1) 0),
      .atom (.load (.n (l0X2 z + 1)) (.n 2) 0)]) : s ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append]; tauto

theorem mem_l0RowsA_round {z j : ℕ} (hj : j < 6) {s : Stmt}
    (h : s ∈ l0LoadsT z 2 (l0F2 z) (.n 0) j ++ l0HalfT z 2 (l0F2 z) (.n (l0X2 z)) 3 j 0 ++
      l0HalfT z 2 (l0F2 z) (.n (l0X2 z + 1)) (l0B1 z) j 1) : s ∈ l0RowsA z := by
  simp only [l0RowsA, List.mem_append]; exact Or.inr (mem_l0RoundsT hj h)

/-- **`level0_row`'s atoms** at `z` zero lanes: the point `x` is read at the query's cell `0`,
and the row's leaf digest and fold at `x` are `L0RowOk`'s. -/
theorem l0RowA_sound {z : ℕ} (hz : z < 32) (hA : ∀ a, Stmt.atom a ∈ l0RowA z → a.Holds rd σ) :
    LoadHolds rd (σ (.n 1)) 0 (σ (.n (l0X1 z))) ∧
      L0RowOk rd z (σ (.n 0)) (σ (.n (l0X1 z))) (l0Row z 2 σ) (σ (.n (l0Dig (l0K1 z 2 + 5))))
        (σ (.n (l0Dig (l0K1 z 2 + 5) + 1))) (σ (.n (l0Val z 1 (l0F1 z) 0))) := by
  have hpadA := oqPad_values (rd := rd) (σ := σ) (pr := l0K1 z 2) fun a ha ↦
    hA a (mem_l0RowA_pad ha)
  exact ⟨hA _ (mem_l0RowA_point z), l0RowOk_of hz (fun a ha ↦ hA a (mem_l0RowA_prep ha))
    (fun a ha ↦ hA a (mem_l0RowA_leaf ha)) hpadA.1 hpadA.2
    (fun j hj a ha ↦ hA a (mem_l0RowA_round hj (List.mem_append_left _ ha)))
    (fun j hj a ha ↦ hA a (mem_l0RowA_round hj (List.mem_append_right _ ha)))⟩

/-- **`level0_rows`' atoms** at `z` zero lanes: each row's point is read at its query's cell `0`,
and its leaf digest and fold at the point are `L0RowOk`'s. -/
theorem l0RowsA_sound {z : ℕ} (hz : z < 32) (hA : ∀ a, Stmt.atom a ∈ l0RowsA z → a.Holds rd σ) :
    LoadHolds rd (σ (.n 1)) 0 (σ (.n (l0X2 z))) ∧
      LoadHolds rd (σ (.n 2)) 0 (σ (.n (l0X2 z + 1))) ∧
      L0RowOk rd z (σ (.n 0)) (σ (.n (l0X2 z))) (l0Row z 3 σ) (σ (.n (l0Dig (l0K1 z 3 + 5))))
        (σ (.n (l0Dig (l0K1 z 3 + 5) + 1))) (σ (.n (l0Val z 2 (l0F2 z) 0))) ∧
      L0RowOk rd z (σ (.n 0)) (σ (.n (l0X2 z + 1))) (l0Row z (l0B1 z) σ)
        (σ (.n (l0Dig (l0K1 z (l0B1 z))))) (σ (.n (l0Dig (l0K1 z (l0B1 z)) + 1)))
        (σ (.n (l0Val z 2 (l0F2 z) 1))) := by
  have hpadA := oqPad_values (rd := rd) (σ := σ) (pr := l0K1 z 3) fun a ha ↦
    hA a (mem_l0RowsA_pad ha)
  refine ⟨hA _ (mem_l0RowsA_points (List.mem_cons_self ..)),
    hA _ (mem_l0RowsA_points (List.mem_cons_of_mem _ (List.mem_cons_self ..))), ?_, ?_⟩
  · exact l0RowOk_of hz (fun a ha ↦ hA a (mem_l0RowsA_prep0 ha))
      (fun a ha ↦ hA a (mem_l0RowsA_leaf0 ha)) hpadA.1 hpadA.2
      (fun j hj a ha ↦ hA a (mem_l0RowsA_round hj
        (List.mem_append_left _ (List.mem_append_left _ ha))))
      (fun j hj a ha ↦ hA a (mem_l0RowsA_round hj
        (List.mem_append_left _ (List.mem_append_right _ ha))))
  · exact l0RowOk_of hz (fun a ha ↦ hA a (mem_l0RowsA_prep1 ha))
      (fun a ha ↦ hA a (mem_l0RowsA_leaf1 ha)) hpadA.1 hpadA.2
      (fun j hj a ha ↦ hA a (mem_l0RowsA_round hj
        (List.mem_append_left _ (List.mem_append_left _ ha))))
      (fun j hj a ha ↦ hA a (mem_l0RowsA_round hj (List.mem_append_right _ ha)))

/-- **`level0_row`'s body** at `z` zero lanes: it returns its row's leaf digest, the row's point
read at the query's cell `0` and its fold at the query's cell `qFold`. -/
theorem l0Row_holds {C : CallRel} {z : ℕ} (hz : z < 32) {rets : List E}
    (h : Stmt.HoldsList C rd σ (l0RowT z) False (fun rs ↦ rs = rets)) :
    ∃ d0 d1 x v, rets = [d0, d1] ∧ LoadHolds rd (σ (.n 1)) 0 x ∧
      LoadHolds rd (σ (.n 1)) qFold v ∧ L0RowOk rd z (σ (.n 0)) x (l0Row z 2 σ) d0 d1 v := by
  unfold l0RowT at h
  rw [holdsList_append, holdsList_atoms (l0RowA_atoms z)] at h
  obtain ⟨hA, hT⟩ := h
  simp only [l0RowE, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at hT
  obtain ⟨hst, c0, c1, rfl⟩ := hT
  obtain ⟨hx, hok⟩ := l0RowA_sound hz hA
  refine ⟨_, _, _, _, rfl, hx, hst, ?_⟩
  rw [c0, c1]
  exact hok

/-- **`level0_rows`' body** at `z` zero lanes: it returns each row's leaf digest, the row's point
read at its query's cell `0` and its fold at that query's cell `qFold`. -/
theorem l0Rows_holds {C : CallRel} {z : ℕ} (hz : z < 32) {rets : List E}
    (h : Stmt.HoldsList C rd σ (l0RowsT z) False (fun rs ↦ rs = rets)) :
    ∃ a0 a1 b0 b1 x0 v0 x1 v1, rets = [a0, a1, b0, b1] ∧
      LoadHolds rd (σ (.n 1)) 0 x0 ∧ LoadHolds rd (σ (.n 1)) qFold v0 ∧
      LoadHolds rd (σ (.n 2)) 0 x1 ∧ LoadHolds rd (σ (.n 2)) qFold v1 ∧
      L0RowOk rd z (σ (.n 0)) x0 (l0Row z 3 σ) a0 a1 v0 ∧
      L0RowOk rd z (σ (.n 0)) x1 (l0Row z (l0B1 z) σ) b0 b1 v1 := by
  unfold l0RowsT at h
  rw [holdsList_append, holdsList_atoms (l0RowsA_atoms z)] at h
  obtain ⟨hA, hT⟩ := h
  simp only [l0RowsE, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at hT
  obtain ⟨hs0, hs1, c0, c1, c2, c3, rfl⟩ := hT
  obtain ⟨hx0, hx1, hok0, hok1⟩ := l0RowsA_sound hz hA
  refine ⟨_, _, _, _, _, _, _, _, rfl, hx0, hs0, hx1, hs1, ?_, ?_⟩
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
`[coefs, query]` returning `[d0, d1]` it reads the row's point `x` at the query's cell `0` and
its fold `v` at the query's cell `qFold`, with `L0RowOk` of the row in the callee's frame. -/
theorem l0Row_call {P : Program} {C : CallRel} {V : FrameMap} (hU : UnfoldsVP P rd C V)
    {row rows : List FnId} {z : ℕ} (hz : z < 32) (hfn : L0FnsP P row rows z) {coefs query d0 d1 : E}
    (h : C (row.getD z 1) [coefs, query] [d0, d1]) :
    ∃ x v, LoadHolds rd query 0 x ∧ LoadHolds rd query qFold v ∧
      L0RowOk rd z coefs x (l0Row z 2 (V (row.getD z 1) [coefs, query] [d0, d1])) d0 d1 v := by
  obtain ⟨fr, -, hfr, hpr, hbr, -⟩ := hfn
  obtain ⟨fn, hfn', hp, hb⟩ := hU _ _ _ h
  rw [hfr] at hfn'
  cases hfn'
  rw [hbr] at hb
  rw [hpr] at hp
  obtain ⟨e0, e1, x, v, he, hx, hv, hok⟩ := l0Row_holds hz hb
  simp only [l0RowParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp he
  obtain ⟨rfl, rfl⟩ := he
  rw [hp.2] at hx hv
  rw [hp.1] at hok
  exact ⟨x, v, hx, hv, hok⟩

/-- **A call of `level0_rows`' specialization at `z`**: under a call relation unfolding at `V`, on
`[coefs, qa, qb]` it reads each row's point at its query's cell `0` and its fold at that query's
cell `qFold`, with `L0RowOk` of each row in the callee's frame. -/
theorem l0Rows_call {P : Program} {C : CallRel} {V : FrameMap} (hU : UnfoldsVP P rd C V)
    {row rows : List FnId} {z : ℕ} (hz : z < 32) (hfn : L0FnsP P row rows z)
    {coefs qa qb a0 a1 b0 b1 : E} (h : C (rows.getD z 1) [coefs, qa, qb] [a0, a1, b0, b1]) :
    ∃ x0 v0 x1 v1, LoadHolds rd qa 0 x0 ∧ LoadHolds rd qa qFold v0 ∧
      LoadHolds rd qb 0 x1 ∧ LoadHolds rd qb qFold v1 ∧
      L0RowOk rd z coefs x0
        (l0Row z 3 (V (rows.getD z 1) [coefs, qa, qb] [a0, a1, b0, b1])) a0 a1 v0 ∧
      L0RowOk rd z coefs x1
        (l0Row z (l0B1 z) (V (rows.getD z 1) [coefs, qa, qb] [a0, a1, b0, b1])) b0 b1 v1 := by
  obtain ⟨-, frs, -, -, -, hfr, hpr, hbr⟩ := hfn
  obtain ⟨fn, hfn', hp, hb⟩ := hU _ _ _ h
  rw [hfr] at hfn'
  cases hfn'
  rw [hbr] at hb
  rw [hpr] at hp
  obtain ⟨e0, e1, e2, e3, x0, v0, x1, v1, he, hx0, hv0, hx1, hv1, hok0, hok1⟩ :=
    l0Rows_holds hz hb
  simp only [l0RowsParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  rw [hp.2.1] at hx0 hv0
  rw [hp.2.2] at hx1 hv1
  rw [hp.1] at hok0 hok1
  exact ⟨x0, v0, x1, v1, hx0, hv0, hx1, hv1, hok0, hok1⟩

end
end LeanVM.Guest.Functions
