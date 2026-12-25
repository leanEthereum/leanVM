/-
  LeanVM.Guest.B1.Pcs.LeafComplete

  `pcs_leaf0` and `pcs_leaf1`, conversely: the honest valuation of a row's leaf and fold.
-/

module

public import LeanVM.Guest.B1.Pcs.Leaf
public import LeanVM.Guest.B1.Whir.Level0Tab
public import LeanVM.Guest.Exact.Defs
import LeanVM.Guest.B1.Opening.Level0Placed
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«pcs_leaf0»
import LeanVM.Guest.Data.ValNames.«pcs_leaf1»
import LeanVM.Guest.B1.Opening.QueriesLeaf
import LeanVM.Guest.B1.Opening.QueriesComplete2
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Core.Value.Tower
import Mathlib.Tactic.IntervalCases

/-!
# A row's leaf and fold, conversely

For a row `row` of level `i` and the words `ws` of the table at `eqw`,
`leafVal i eqw query p row ws` is the frame a call of the level's leaf function leaves: the
arguments, the row's hinted cells, the values each statement defines from them, and the address `p`
of the last state's cells.

* `spV`, **`sponge_honest`**: a sponge's values over its message cells, and its atoms hold at
  them (the converse of `sponge_sound`).
* `dotV`, `dot_honest`, `dotAccW_eq_sum`: a dot product's values, its atoms hold at them, and its
  last sum is the sum of the products.
* `l0FoldW`, `l0Fold_honest`, `l0Fold_exact`: the values of a level-0 row's fold with no zero lane
  (`l0FoldT 0`), its atoms hold at them and its limb hint is exact.
* `leaf0Val`, `leaf1Val`: the frames of `pcs_leaf0` and `pcs_leaf1`, a value by its number.
* **`leafA_honest`**, `leafA_exact`: every atom of the body holds at `leafVal`, where the table,
  the query's fold cell and the returned address do, and is exact.
* `leafVal_hint`: the frame's hinted cells are the row's (`Prover.leafCells`).
* `leafRunW_node`: the frame's last state starts with the row's leaf digest.
* `leafFoldW_eqw`: the frame's fold over what the level's rows fold by (`foldTabW`) is the row's
  fold.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest
open LeanVM.Guest.B1 LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Core.Value.Keccak
open LeanPcs

@[expose] public section

variable {rd : Reader}

/-! ## A sponge's honest values -/

/-- The cells a later block reads, over the cells `out` the block before wrote: each of the first
nine plus its message cell. -/
def spAbsorb (out : Fin 13 → E) (blk : ℕ → E) (c : Fin 13) : E :=
  if c.val < 9 then out c + blk c.val else out c

/-- The state block `k` of a sponge of `B` blocks over the message cells `msg` leaves. -/
def spS (msg : ℕ → E) (B : ℕ) : ℕ → KeccakState
  | 0 => keccakF1600 (stateOfCells (fun c ↦ if c.val < 9 then msg c.val else 0) (inLayout 0))
  | k + 1 => keccakF1600 (stateOfCells
      (spAbsorb (cellsOfState (spS msg B k) (spOutOdd B k)) fun c ↦ msg (17 * (k + 1) / 2 + c))
      (inLayout (k + 1)))

/-- The cells block `k` reads: the message's first nine over the zero capacity, then the state
before with the block's nine message cells added. -/
def spInC (msg : ℕ → E) (B : ℕ) : ℕ → Fin 13 → E
  | 0 => fun c ↦ if c.val < 9 then msg c.val else 0
  | k + 1 =>
    spAbsorb (cellsOfState (spS msg B k) (spOutOdd B k)) fun c ↦ msg (17 * (k + 1) / 2 + c)

/-- The value at offset `o` of a sponge of `B` blocks over `msg`: block `0`'s thirteen cells, then
each later block's nine sums, in `spPerm`'s order, and its thirteen cells. -/
def spV (msg : ℕ → E) (B o : ℕ) : E :=
  if o < 13 then cellsOfState (spS msg B 0) (spOutOdd B 0) (Fin.ofNat 13 o)
  else if (o - 13) % 22 < 9 then
    spInC msg B ((o - 13) / 22 + 1) (Fin.ofNat 13 (spPerm ((o - 13) % 22)))
  else
    cellsOfState (spS msg B ((o - 13) / 22 + 1)) (spOutOdd B ((o - 13) / 22 + 1))
      (Fin.ofNat 13 ((o - 13) % 22 - 9))

theorem spInC_zero (msg : ℕ → E) (B : ℕ) (c : Fin 13) :
    spInC msg B 0 c = if c.val < 9 then msg c.val else 0 := rfl

theorem spInC_succ (msg : ℕ → E) (B k : ℕ) (c : Fin 13) :
    spInC msg B (k + 1) c =
      if c.val < 9 then
        cellsOfState (spS msg B k) (spOutOdd B k) c + msg (17 * (k + 1) / 2 + c.val)
      else cellsOfState (spS msg B k) (spOutOdd B k) c := rfl

theorem spS_eq (msg : ℕ → E) (B k : ℕ) :
    spS msg B k = keccakF1600 (stateOfCells (spInC msg B k) (inLayout k)) := by
  cases k <;> rfl

theorem spPerm_lt13 {i : ℕ} (hi : i < 9) : spPerm i < 13 :=
  lt_trans (spPerm_lt hi) (by decide)

theorem spOut_zero (kL c : ℕ) : spOut kL 0 c = kL + c := rfl

theorem spBs_succ (kL k : ℕ) : spBs kL (k + 1) = kL + 13 + k * 22 := by
  rw [spBs, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]

theorem spOut_succ (kL k c : ℕ) : spOut kL (k + 1) c = kL + 13 + k * 22 + 9 + c := by
  rw [spOut, ite_eq_right (Nat.succ_ne_zero k), spBs_succ]

theorem spV_out0 (msg : ℕ → E) (B : ℕ) {c : ℕ} (hc : c < 13) :
    spV msg B c = cellsOfState (spS msg B 0) (spOutOdd B 0) ⟨c, hc⟩ := by
  rw [spV, ite_eq_left hc, fin13_ofNat hc]

theorem spV_out (msg : ℕ → E) (B k : ℕ) {c : ℕ} (hc : c < 13) :
    spV msg B (13 + k * 22 + (9 + c)) =
      cellsOfState (spS msg B (k + 1)) (spOutOdd B (k + 1)) ⟨c, hc⟩ := by
  rw [spV, ite_eq_right (by omega), ite_eq_right (by omega),
    show (13 + k * 22 + (9 + c) - 13) / 22 + 1 = k + 1 by omega,
    show (13 + k * 22 + (9 + c) - 13) % 22 - 9 = c by omega, fin13_ofNat hc]

theorem spV_sum (msg : ℕ → E) (B k : ℕ) {i : ℕ} (hi : i < 9) :
    spV msg B (13 + k * 22 + i) = spInC msg B (k + 1) ⟨spPerm i, spPerm_lt13 hi⟩ := by
  rw [spV, ite_eq_right (by omega), ite_eq_left (by omega),
    show (13 + k * 22 + i - 13) / 22 + 1 = k + 1 by omega,
    show (13 + k * 22 + i - 13) % 22 = i by omega, fin13_ofNat (spPerm_lt13 hi)]

/-- The cells a block reads have zero top limbs where the message's do. -/
theorem spInC_limb2 {msg : ℕ → E} (htop : ∀ m, (msg m).limb 2 = 0) (B k : ℕ) (c : Fin 13) :
    (spInC msg B k c).limb 2 = 0 := by
  rcases k with _ | k
  · rw [spInC_zero]
    split
    · exact htop _
    · exact limb_zero 2
  · rw [spInC_succ]
    split
    · rw [limb_add, htop, add_zero]
      exact cellsOfState_limb2 _ _ _
    · exact cellsOfState_limb2 _ _ _

/-- A `KECCAK` that writes its state's thirteen cells holds on cells with zero top limbs, zero
value slots, and outputs that are the cells of the permutation. -/
private theorem keccakHolds_state {f : KeccakFlags} (hv : f.val = false) (hp : f.place = none)
    {ins outs : List E} (ht : ∀ c : Fin 13, (cells13 ins c).limb 2 = 0)
    (hz : ∀ k : Fin 4, ins.getD (13 + k) 0 = 0)
    (hw : ∀ c : Fin 13, outs.getD c.val 0 =
      cellsOfState (keccakF1600 (stateOfCells (cells13 ins) f.odd)) f.outOdd c) :
    KeccakHolds f ins outs := by
  refine (keccakHolds_noVal hv).mpr ⟨QD.tops13 ht hz, hz, ?_⟩
  simp only [KeccakWrites, hp]
  exact fun c _ ↦ hw c

/-- **A sponge's atoms hold at its honest values**: the message cells hold `msg`, their top limbs
zero, the padding run's zeros are zero, and the values from `kL` are `spV`'s. -/
theorem sponge_honest {pk : ℕ → ℕ} {pr kL B : ℕ} {msg : ℕ → E} {σ : Val}
    (hmsg : ∀ m < (17 * B + 1) / 2, σ (.n (pk m)) = msg m) (htop : ∀ m, (msg m).limb 2 = 0)
    (hz : ∀ i < 4, σ (.n (pr + 1 + i)) = 0)
    (hσ : ∀ o < 13 + (B - 1) * 22, σ (.n (kL + o)) = spV msg B o) :
    ∀ a, Stmt.atom a ∈ spongeT pk pr kL B → a.Holds rd σ := by
  have hout : ∀ k < B, ∀ c (hc : c < 13), σ (.n (spOut kL k c)) =
      cellsOfState (spS msg B k) (spOutOdd B k) ⟨c, hc⟩ := fun k hk c hc ↦ by
    rcases k with _ | k
    · rw [spOut_zero, hσ c (by omega), spV_out0 msg B hc]
    · rw [spOut_succ, show kL + 13 + k * 22 + 9 + c = kL + (13 + k * 22 + (9 + c)) by omega,
        hσ _ (by omega), spV_out msg B k hc]
  have hsum : ∀ k, k + 1 < B → ∀ i (hi : i < 9), σ (.n (spBs kL (k + 1) + i)) =
      spInC msg B (k + 1) ⟨spPerm i, spPerm_lt13 hi⟩ := fun k hk i hi ↦ by
    rw [spBs_succ, show kL + 13 + k * 22 + i = kL + (13 + k * 22 + i) by omega, hσ _ (by omega),
      spV_sum msg B k hi]
  intro a ha
  obtain ⟨_, hb, ha⟩ := List.mem_flatten.mp ha
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
  have hk := List.mem_range.mp hk
  rw [spBlockT, List.mem_append, List.mem_singleton] at ha
  rcases ha with ha | ha
  · -- the sums
    rcases k with _ | k
    · exact absurd ha (by simp [spSumsT])
    · rw [spSumsT, ite_eq_right (Nat.succ_ne_zero k)] at ha
      obtain ⟨i, hi, ha⟩ := List.mem_map.mp ha
      have hi := List.mem_range.mp hi
      have hp := spPerm_lt hi
      cases ha
      show σ _ = σ _ + σ _
      rw [hsum k hk i hi, Nat.add_sub_cancel, hout k (by omega) (spPerm i) (by omega),
        hmsg _ (by omega)]
      exact (spInC_succ msg B k _).trans (ite_eq_left hp)
  · -- the `KECCAK`
    cases ha
    have eI : cells13 ((spIns pk pr kL k).map σ) = spInC msg B k := by
      funext c
      rw [spIns, cells13_block]
      by_cases hc : c.val < 9
      · rw [ite_eq_left hc, spInV]
        rcases k with _ | k
        · rw [ite_eq_left rfl, hmsg _ (by omega)]
          exact ((spInC_zero msg B c).trans (ite_eq_left hc)).symm
        · rw [ite_eq_right (Nat.succ_ne_zero k), hsum k hk _ (spPerm_lt hc)]
          exact congrArg (spInC msg B (k + 1)) (Fin.ext (spPerm_spPerm hc))
      · rw [ite_eq_right hc, spCapV]
        rcases k with _ | k
        · rw [ite_eq_left rfl, hz _ (by omega)]
          exact ((spInC_zero msg B c).trans (ite_eq_right hc)).symm
        · rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel,
            hout k (by omega) _ (by omega)]
          rw [spInC_succ, ite_eq_right hc]
          exact congrArg (cellsOfState (spS msg B k) (spOutOdd B k))
            (Fin.ext (show 9 + (c.val - 9) = c.val by omega))
    have hzs : ∀ j : Fin 4, ((spIns pk pr kL k).map σ).getD (13 + j) 0 = 0 := by
      rw [spIns]
      exact slots_zero hz
    refine ⟨by simp [spIns, oqZeroSlots], by simp [spOuts]; rfl,
      keccakHolds_state rfl rfl (fun c ↦ by rw [eI]; exact spInC_limb2 htop B k c) hzs
        fun c ↦ ?_⟩
    rw [eI, spOuts, getD_map_range c.isLt, hout k hk c c.isLt, spS_eq]
    rfl

/-- A sponge's atoms are exact: it has no hint. -/
theorem spongeT_exact {pk : ℕ → ℕ} {pr kL B : ℕ} {σ : Val} :
    ∀ a, Stmt.atom a ∈ spongeT pk pr kL B → a.Exact rd σ := by
  intro a ha
  obtain ⟨_, hb, ha⟩ := List.mem_flatten.mp ha
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hb
  rw [spBlockT, List.mem_append, List.mem_singleton] at ha
  rcases ha with ha | ha
  · unfold spSumsT at ha
    split at ha
    · exact absurd ha List.not_mem_nil
    · obtain ⟨i, -, h⟩ := List.mem_map.mp ha
      cases h
      trivial
  · cases ha
    trivial

/-! ## A dot product's honest values -/

/-- The sum after step `l` of the dot product of the entries `e` with the lanes `v`. -/
def dotAccW (e v : ℕ → E) : ℕ → E
  | 0 => e 0 * v 0
  | l + 1 => dotAccW e v l + e (l + 1) * v (l + 1)

/-- The value at offset `o` of a dot product (`dotT`): step `0` is an entry and its product, a
later step `l`, from `3l - 1`, an entry, its product and the sum. -/
def dotV (e v : ℕ → E) (o : ℕ) : E :=
  if o = 0 then e 0
  else
    [e ((o + 1) / 3), e ((o + 1) / 3) * v ((o + 1) / 3), dotAccW e v ((o + 1) / 3)].getD
      ((o + 1) % 3) 0

theorem dotV_zero (e v : ℕ → E) : dotV e v 0 = e 0 := rfl

theorem dotV_load (e v : ℕ → E) {l : ℕ} (hl : 0 < l) : dotV e v (3 * l - 1) = e l := by
  rw [dotV, ite_eq_right (by omega), show (3 * l - 1 + 1) / 3 = l by omega,
    show (3 * l - 1 + 1) % 3 = 0 by omega]
  rfl

theorem dotV_mul (e v : ℕ → E) {l : ℕ} (hl : 0 < l) : dotV e v (3 * l) = e l * v l := by
  rw [dotV, ite_eq_right (by omega), show (3 * l + 1) / 3 = l by omega,
    show (3 * l + 1) % 3 = 1 by omega]
  rfl

theorem dotV_acc (e v : ℕ → E) (l : ℕ) : dotV e v (3 * l + 1) = dotAccW e v l := by
  rw [dotV, ite_eq_right (by omega), show (3 * l + 1 + 1) / 3 = l by omega,
    show (3 * l + 1 + 1) % 3 = 2 by omega]
  rfl

/-- **A dot product's atoms hold at its honest values**: the table's words at `eqw` are `e`, the
lanes hold `ln`, and the values from `D` are `dotV`'s. -/
theorem dot_honest {eqw : V} {D n : ℕ} {v : ℕ → ℕ} {e ln : ℕ → E} {σ : Val}
    (hE : ∀ l < n, LoadHolds rd (σ eqw) l (e l)) (hv : ∀ l < n, σ (.n (v l)) = ln l)
    (hσ : ∀ o < 3 * n - 1, σ (.n (D + o)) = dotV e ln o) :
    ∀ a, Stmt.atom a ∈ dotT eqw D v n → a.Holds rd σ := by
  intro a ha
  obtain ⟨_, hb, ha⟩ := List.mem_flatten.mp ha
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hb
  have hl := List.mem_range.mp hl
  rcases l with _ | l
  · rw [dotStepT, ite_eq_left rfl] at ha
    have e0 : σ (.n D) = e 0 := (hσ 0 (by omega)).trans (dotV_zero e ln)
    have e1 : σ (.n (D + 1)) = e 0 * ln 0 := (hσ 1 (by omega)).trans (dotV_acc e ln 0)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
    rcases ha with rfl | rfl
    · show LoadHolds rd (σ eqw) 0 (σ (.n D))
      rw [e0]
      exact hE 0 hl
    · show σ (.n (D + 1)) = σ (.n D) * σ (.n (v 0))
      rw [e1, e0, hv 0 hl]
  · rw [dotStepT, ite_eq_right (Nat.succ_ne_zero l)] at ha
    have e0 : σ (.n (D + 3 * (l + 1) - 1)) = e (l + 1) := by
      rw [show D + 3 * (l + 1) - 1 = D + (3 * (l + 1) - 1) by omega, hσ _ (by omega),
        dotV_load e ln (Nat.succ_pos l)]
    have e1 : σ (.n (D + 3 * (l + 1))) = e (l + 1) * ln (l + 1) := by
      rw [hσ _ (by omega), dotV_mul e ln (Nat.succ_pos l)]
    have e2 : σ (.n (D + 3 * (l + 1) + 1)) = dotAccW e ln (l + 1) := by
      rw [Nat.add_assoc, hσ _ (by omega), dotV_acc]
    have ep : σ (.n (D + 3 * (l + 1) - 2)) = dotAccW e ln l := by
      rw [show D + 3 * (l + 1) - 2 = D + (3 * l + 1) by omega, hσ _ (by omega), dotV_acc]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
    rcases ha with rfl | rfl | rfl
    · show LoadHolds rd (σ eqw) (l + 1) (σ _)
      rw [e0]
      exact hE _ hl
    · show σ _ = σ _ * σ _
      rw [e1, e0, hv _ hl]
    · show σ _ = σ _ + σ _
      rw [e2, ep, e1]
      rfl

/-- A dot product's atoms are exact: it has no hint. -/
theorem dotT_exact {eqw : V} {D n : ℕ} {v : ℕ → ℕ} {σ : Val} :
    ∀ a, Stmt.atom a ∈ dotT eqw D v n → a.Exact rd σ := by
  intro a ha
  obtain ⟨_, hb, ha⟩ := List.mem_flatten.mp ha
  obtain ⟨l, -, rfl⟩ := List.mem_map.mp hb
  unfold dotStepT at ha
  split at ha <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
  · rcases ha with rfl | rfl <;> trivial
  · rcases ha with rfl | rfl | rfl <;> trivial

/-- **A dot product's last sum** is the sum of its products. -/
theorem dotAccW_eq_sum (e v : ℕ → E) {n : ℕ} (hn : 1 ≤ n) :
    dotAccW e v (n - 1) = ∑ l ∈ Finset.range n, e l * v l :=
  dotRun_eq hn rfl fun _ _ ↦ rfl

/-- The padding run's atoms are exact. -/
theorem oqPadT_exact {pr : ℕ} {σ : Val} :
    ∀ a, Stmt.atom a ∈ oqPadT pr → a.Exact rd σ := by
  intro a ha
  simp only [oqPadT, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> trivial

/-! ## A row's cells -/

/-- The message cells of a row's sponge: the row's `n` cells, then the padding's. -/
def leafMsg (row : List K) (n : ℕ) (pad : List E) (m : ℕ) : E :=
  if m < n then rowCell row m else pad.getD (m - n) 0

theorem leafMsg_limb2 (row : List K) (n : ℕ) {pad : List E} (hpad : ∀ x ∈ pad, x.limb 2 = 0)
    (m : ℕ) : (leafMsg row n pad m).limb 2 = 0 := by
  unfold leafMsg
  split
  · rfl
  · rw [List.getD_eq_getElem?_getD]
    rcases h : pad[m - n]? with _ | x
    · exact limb_zero 2
    · exact hpad x (List.mem_of_getElem? h)

/-- The middle cell's high limb, from its low one (`split_limbs`). -/
theorem rowCell_split (row : List K) (q : ℕ) :
    (rowCell row (3 * q + 1) + ofK (row.getD (6 * q + 2) 0)) * yInvW =
      ofK (row.getD (6 * q + 3) 0) := by
  have h := split_hi (x := rowCell row (3 * q + 1)) rfl
  have e0 : (rowCell row (3 * q + 1)).limb 0 = row.getD (6 * q + 2) 0 := by
    rw [show 6 * q + 2 = 2 * (3 * q + 1) by omega]
    rfl
  have e1 : (rowCell row (3 * q + 1)).limb 1 = row.getD (6 * q + 3) 0 := by
    rw [show 6 * q + 3 = 2 * (3 * q + 1) + 1 by omega]
    rfl
  rw [e0, e1] at h
  rw [show yInvW = y⁻¹ by rw [y_inv]; rfl]
  exact h

/-! ## A level-0 row's fold with no zero lane -/

/-- A group's partial sum of a level-0 dot product: its first `i + 1` cells' products with the
weights `w`, the cells `c` from the last one down. -/
def l0SumW (w c : ℕ → E) (g : ℕ) : ℕ → E
  | 0 => w 0 * c (8 * g)
  | i + 1 => l0SumW w c g i + w (i + 1) * c (8 * g + (i + 1))

/-- The sum of a level-0 dot product's groups up to `g`, each its cells' sum times its weight. -/
def l0TotW (w c : ℕ → E) : ℕ → E
  | 0 => w 8 * l0SumW w c 0 7
  | g + 1 => l0TotW w c g + w (8 + (g + 1)) * l0SumW w c (g + 1) 7

/-- The value at place `q` of group `g` (`l0GroupT`): a cell's product at an odd place, the
partial sum at an even one, the group's product at `15`, the groups' sum at `16`. -/
def l0GroupW (w c : ℕ → E) (g q : ℕ) : E :=
  if q = 15 then w (8 + g) * l0SumW w c g 7
  else if q = 16 then l0TotW w c g
  else if q % 2 = 0 then l0SumW w c g (q / 2)
  else w ((q + 1) / 2) * c (8 * g + (q + 1) / 2)

/-- The value at offset `o` of a level-0 dot product with no zero lane (`l0DotT 0`): group `0`'s
sixteen values, then seventeen a group. -/
def l0DotW (w c : ℕ → E) (o : ℕ) : E :=
  if o < 16 then l0GroupW w c 0 o else l0GroupW w c ((o + 1) / 17) ((o + 1) % 17)

/-- The value at offset `o` of a level-0 fold with no zero lane (`l0FoldT 0`), the `24` weights
`w` and the cells `c`: the two dot products, the second's conjugate, and their sum. -/
def l0FoldW (w c : ℕ → E) (o : ℕ) : E :=
  if o < 67 then l0DotW w c o
  else if o < 134 then l0DotW (fun k ↦ w (12 + k)) c (o - 67)
  else if o < 148 then
    (Whir.conjVals (l0TotW (fun k ↦ w (12 + k)) c 3) (word 0 0 1)).getD (o - 134) 0
  else l0TotW w c 3 + (Whir.conjVals (l0TotW (fun k ↦ w (12 + k)) c 3) (word 0 0 1)).getD 13 0

theorem l0GroupW_mul (w c : ℕ → E) (g : ℕ) {i : ℕ} (h1 : 1 ≤ i) (h7 : i ≤ 7) :
    l0GroupW w c g (2 * i - 1) = w i * c (8 * g + i) := by
  rw [l0GroupW, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    show (2 * i - 1 + 1) / 2 = i by omega]

theorem l0GroupW_sum (w c : ℕ → E) (g : ℕ) {i : ℕ} (h7 : i ≤ 7) :
    l0GroupW w c g (2 * i) = l0SumW w c g i := by
  rw [l0GroupW, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show 2 * i / 2 = i by omega]

/-- With no zero lane, the leaf's cell `c` is the `c`-th hinted one. -/
theorem l0Cell_zero (b c : ℕ) : l0Cell 0 b c = b + c := by
  unfold l0Cell
  rw [ite_eq_right (by omega)]
  omega

/-- A dot product with no zero lane ends `66` values on. -/
theorem l0DotV_zero (D : ℕ) : l0DotV 0 D = D + 66 := by
  show D + 50 + 2 * 8 - 1 + min 3 1 = D + 66
  omega

/-- **A level-0 dot product's atoms hold at its honest values**, with no zero lane: the twelve
weights from `w` hold `wt`, the cells hold `cl` from the last one down, and the values from `D`
are `l0DotW`'s. -/
theorem l0Dot_honest {w b D : ℕ} {wt cl : ℕ → E} {σ : Val}
    (hw : ∀ k < 12, σ (.n (w + k)) = wt k)
    (hc : ∀ n < 32, σ (.n (l0Cell 0 b (31 - n))) = cl n)
    (hσ : ∀ o < 67, σ (.n (D + o)) = l0DotW wt cl o) :
    ∀ a, Stmt.atom a ∈ l0DotT 0 w b D → a.Holds rd σ := by
  have hG : ∀ g < 4, ∀ q < 16 + min g 1, σ (.n (l0G D g + q)) = l0GroupW wt cl g q :=
    fun g hg q hq ↦ by
      rcases g with _ | g
      · rw [show l0G D 0 + q = D + q by unfold l0G; omega, hσ q (by omega), l0DotW,
          ite_eq_left (by omega)]
      · rw [show l0G D (g + 1) + q = D + (17 * g + 16 + q) by unfold l0G; omega,
          hσ _ (by omega), l0DotW, ite_eq_right (by omega),
          show (17 * g + 16 + q + 1) / 17 = g + 1 by omega,
          show (17 * g + 16 + q + 1) % 17 = q by omega]
  have hT : ∀ g < 4, σ (.n (l0Tot 0 D g)) = l0TotW wt cl g := fun g hg ↦ by
    rcases g with _ | g
    · rw [show l0Tot 0 D 0 = l0G D 0 + 15 by unfold l0Tot l0M l0N; omega,
        hG 0 (by omega) 15 (by omega)]
      rfl
    · rw [show l0Tot 0 D (g + 1) = l0G D (g + 1) + 16 by unfold l0Tot l0M l0N; omega,
        hG _ hg 16 (by omega)]
      rfl
  intro a ha
  obtain ⟨_, hb, ha⟩ := List.mem_flatten.mp ha
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hb
  have hg : g < 4 := List.mem_range.mp hg
  have hM : l0M 0 g = 8 := by unfold l0M l0N; omega
  unfold l0GroupT at ha
  simp only [List.mem_append, List.mem_cons] at ha
  rcases ha with ha | ha | ha
  · -- a cell's product and the partial sum
    obtain ⟨_, hb, ha⟩ := List.mem_flatten.mp ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    have hi : i < 8 := hM ▸ List.mem_range.mp hi
    have hci : σ (.n (l0Cell 0 b (31 - (8 * g + i)))) = cl (8 * g + i) := hc _ (by omega)
    rcases i with _ | i
    · rw [ite_eq_left rfl] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
      subst ha
      show σ _ = σ _ * σ _
      rw [hci, show σ (.n w) = wt 0 from hw 0 (by omega),
        show σ (.n (l0G D g)) = l0GroupW wt cl g 0 from hG g hg 0 (by omega)]
      rfl
    · rw [ite_eq_right (Nat.succ_ne_zero i)] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
      have e1 : σ (.n (l0G D g + 2 * (i + 1) - 1)) = wt (i + 1) * cl (8 * g + (i + 1)) := by
        rw [show l0G D g + 2 * (i + 1) - 1 = l0G D g + (2 * (i + 1) - 1) by omega,
          hG g hg _ (by omega), l0GroupW_mul _ _ _ (by omega) (by omega)]
      have e2 : σ (.n (l0G D g + 2 * (i + 1))) = l0SumW wt cl g (i + 1) := by
        rw [hG g hg _ (by omega), l0GroupW_sum _ _ _ (by omega)]
      have ep : σ (.n (l0G D g + 2 * (i + 1) - 2)) = l0SumW wt cl g i := by
        rw [show l0G D g + 2 * (i + 1) - 2 = l0G D g + 2 * i by omega, hG g hg _ (by omega),
          l0GroupW_sum _ _ _ (by omega)]
      rcases ha with rfl | rfl
      · show σ _ = σ _ * σ _
        rw [e1, hw _ (by omega), hci]
      · show σ _ = σ _ + σ _
        rw [e2, ep, e1]
        rfl
  · -- the group's product
    obtain rfl := Stmt.atom.inj ha
    show σ (.n (l0G D g + 2 * l0M 0 g - 1)) =
      σ (.n (w + 8 + g)) * σ (.n (l0G D g + 2 * l0M 0 g - 1 - 1))
    rw [show l0G D g + 2 * l0M 0 g - 1 = l0G D g + 15 by omega,
      show l0G D g + 15 - 1 = l0G D g + 14 from rfl, hG g hg 15 (by omega),
      hG g hg 14 (by omega), Nat.add_assoc w, hw _ (by omega)]
    rfl
  · -- the groups' sum
    rcases g with _ | g
    · rw [ite_eq_left rfl] at ha
      exact absurd ha List.not_mem_nil
    · rw [ite_eq_right (Nat.succ_ne_zero g)] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
      subst ha
      show σ (.n (l0G D (g + 1) + 2 * l0M 0 (g + 1) - 1 + 1)) =
        σ (.n (l0Tot 0 D (g + 1 - 1))) + σ (.n (l0G D (g + 1) + 2 * l0M 0 (g + 1) - 1))
      rw [show l0G D (g + 1) + 2 * l0M 0 (g + 1) - 1 = l0G D (g + 1) + 15 by omega,
        show l0G D (g + 1) + 15 + 1 = l0G D (g + 1) + 16 from rfl, hG _ hg 16 (by omega),
        hG _ hg 15 (by omega), Nat.add_sub_cancel, hT g (by omega)]
      rfl

/-- A level-0 dot product's atoms are exact: it has no hint. -/
theorem l0DotT_exact {z w b D : ℕ} {σ : Val} :
    ∀ a, Stmt.atom a ∈ l0DotT z w b D → a.Exact rd σ := by
  intro a ha
  obtain ⟨_, hb, ha⟩ := List.mem_flatten.mp ha
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp hb
  unfold l0GroupT at ha
  simp only [List.mem_append, List.mem_cons] at ha
  rcases ha with ha | ha | ha
  · obtain ⟨_, hb, ha⟩ := List.mem_flatten.mp ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
    split at ha <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
    · subst ha
      trivial
    · rcases ha with rfl | rfl <;> trivial
  · obtain rfl := Stmt.atom.inj ha
    trivial
  · split at ha
    · exact absurd ha List.not_mem_nil
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
      subst ha
      trivial

/-- Where a level-0 fold's parts start, with no zero lane. -/
private theorem l0Fold_offs (D : ℕ) :
    l0DotV 0 D = D + 66 ∧ l0D2 0 D = D + 67 ∧ l0DotV 0 (l0D2 0 D) = D + 133 ∧
      l0Cj 0 D = D + 134 ∧ l0Val 0 D = D + 148 := by
  have e1 := l0DotV_zero D
  have e2 : l0D2 0 D = D + 67 := by unfold l0D2; omega
  have e3 : l0DotV 0 (l0D2 0 D) = D + 133 := by
    have := l0DotV_zero (l0D2 0 D)
    omega
  have e4 : l0Cj 0 D = D + 134 := by unfold l0Cj; omega
  exact ⟨e1, e2, e3, e4, by unfold l0Val; omega⟩

/-- **A level-0 fold's atoms hold at its honest values**, with no zero lane: the `24` weights
from `w` hold `wt`, the cells hold `cl` from the last one down, and the values from `D` are
`l0FoldW`'s. -/
theorem l0Fold_honest {w b D : ℕ} {wt cl : ℕ → E} {σ : Val}
    (hw : ∀ k < 24, σ (.n (w + k)) = wt k)
    (hc : ∀ n < 32, σ (.n (l0Cell 0 b (31 - n))) = cl n)
    (hσ : ∀ o < 149, σ (.n (D + o)) = l0FoldW wt cl o) :
    ∀ a, Stmt.atom a ∈ l0FoldT 0 w b D → a.Holds rd σ := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := l0Fold_offs D
  intro a ha
  unfold l0FoldT at ha
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
  rcases ha with ((h | h) | h) | rfl
  · exact l0Dot_honest (fun k hk ↦ hw k (by omega)) hc
      (fun o ho ↦ by rw [hσ o (by omega), l0FoldW, ite_eq_left ho]) a h
  · refine l0Dot_honest (wt := fun k ↦ wt (12 + k))
      (fun k hk ↦ by rw [Nat.add_assoc]; exact hw _ (by omega)) hc (fun o ho ↦ ?_) a h
    rw [e2, Nat.add_assoc, hσ _ (by omega), l0FoldW, ite_eq_right (by omega),
      ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · rw [e3, e4] at h
    refine Whir.allOk_atom (C := fun _ _ _ ↦ True)
      (Whir.conjT_complete (x := l0TotW (fun k ↦ wt (12 + k)) cl 3) ?_ fun j hj ↦ ?_) a h
    · rw [hσ 133 (by omega)]
      rfl
    · rw [Nat.add_assoc, hσ _ (by omega), l0FoldW, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · show σ (.n (l0Val 0 D)) = σ (.n (l0DotV 0 D)) + σ (.n (l0Cj 0 D + 13))
    rw [e5, e1, e4, show D + 134 + 13 = D + 147 from rfl, hσ 148 (by omega), hσ 66 (by omega),
      hσ 147 (by omega)]
    rfl

/-- **A level-0 fold's atoms are exact at its honest values**: the conjugate's hinted limbs are
its word's. -/
theorem l0Fold_exact {w b D : ℕ} {wt cl : ℕ → E} {σ : Val}
    (hσ : ∀ o < 149, σ (.n (D + o)) = l0FoldW wt cl o) :
    ∀ a, Stmt.atom a ∈ l0FoldT 0 w b D → a.Exact rd σ := by
  obtain ⟨-, -, e3, e4, -⟩ := l0Fold_offs D
  intro a ha
  unfold l0FoldT at ha
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
  rcases ha with ((h | h) | h) | rfl
  · exact l0DotT_exact a h
  · exact l0DotT_exact a h
  · rw [e3, e4] at h
    simp only [conjT, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    · show [σ (.n (D + 134)), σ (.n (D + 134 + 1))] =
        [ofK ((σ (.n (D + 133))).limb 0), ofK ((σ (.n (D + 133))).limb 1)]
      rw [show D + 134 + 1 = D + 135 from rfl, hσ 134 (by omega), hσ 135 (by omega),
        hσ 133 (by omega)]
      rfl
    all_goals trivial
  · trivial

/-! ## `pcs_leaf0`'s frame -/

/-- `pcs_leaf0`'s honest value of the number `k`: the arguments, then from the first value of each
on, the row's `32` cells, the padding's cells and the zero/padding run, the sponge, the `24`
weights `ws`, the fold of the cells by them (`l0FoldW`), and the returned address. -/
def leaf0W (eqw query p : E) (row : List K) (ws : List E) (k : ℕ) : E :=
  if k < val% «pcs_leaf0» "cells[0]" then ([eqw, query] : List E).getD k 0
  else if k < val% «pcs_leaf0» "pad_lo" then rowCell row (k - val% «pcs_leaf0» "cells[0]")
  else if k < val% «pcs_leaf0» "sponge" then
    ([padLo, closeHi, 1, 0, 0, 0, 0] : List E).getD (k - val% «pcs_leaf0» "pad_lo") 0
  else if k < val% «pcs_leaf0» "weights" then
    spV (leafMsg row 32 [padLo, closeHi]) 4 (k - val% «pcs_leaf0» "sponge")
  else if k < val% «pcs_leaf0» "dot" then ws.getD (k - val% «pcs_leaf0» "weights") 0
  else if k < val% «pcs_leaf0» "node" then
    l0FoldW (fun j ↦ ws.getD j 0) (fun n ↦ rowCell row (31 - n)) (k - val% «pcs_leaf0» "dot")
  else p

/-- **`pcs_leaf0`'s honest frame.** -/
def leaf0Val (eqw query p : E) (row : List K) (ws : List E) : Val :=
  fun v ↦ leaf0W eqw query p row ws v.idx

section Leaf0

variable {eqw query p : E} {row : List K} {ws : List E}

theorem leaf0Val_row {j : ℕ} (hj : j < 32) :
    leaf0Val eqw query p row ws (.n (val% «pcs_leaf0» "cells[0]" + j)) = rowCell row j := by
  show leaf0W eqw query p row ws (2 + j) = _
  rw [leaf0W, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem leaf0Val_pad {i : ℕ} (hi : i < 7) :
    leaf0Val eqw query p row ws (.n (val% «pcs_leaf0» "pad_lo" + i)) =
      ([padLo, closeHi, 1, 0, 0, 0, 0] : List E).getD i 0 := by
  show leaf0W eqw query p row ws (34 + i) = _
  rw [leaf0W, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem leaf0Val_sp {o : ℕ} (ho : o < 79) :
    leaf0Val eqw query p row ws (.n (val% «pcs_leaf0» "sponge" + o)) =
      spV (leafMsg row 32 [padLo, closeHi]) 4 o := by
  show leaf0W eqw query p row ws (41 + o) = _
  rw [leaf0W, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem leaf0Val_wt {k : ℕ} (hk : k < 24) :
    leaf0Val eqw query p row ws (.n (val% «pcs_leaf0» "weights" + k)) = ws.getD k 0 := by
  show leaf0W eqw query p row ws (120 + k) = _
  rw [leaf0W, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem leaf0Val_fold {o : ℕ} (ho : o < 149) :
    leaf0Val eqw query p row ws (.n (val% «pcs_leaf0» "dot" + o)) =
      l0FoldW (fun j ↦ ws.getD j 0) (fun n ↦ rowCell row (31 - n)) o := by
  show leaf0W eqw query p row ws (144 + o) = _
  rw [leaf0W, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem leaf0Val_padAt {i : ℕ} (hi : i < 7) {x : E}
    (hx : ([padLo, closeHi, 1, 0, 0, 0, 0] : List E).getD i 0 = x) :
    leaf0Val eqw query p row ws (.n (val% «pcs_leaf0» "pad_lo" + i)) = x :=
  (leaf0Val_pad hi).trans hx

/-- `pcs_leaf0`'s message cells: the row's cells, then the padding's two. -/
theorem leaf0Val_msg {m : ℕ} (hm : m < 34) :
    leaf0Val eqw query p row ws (.n (pl0Pk m)) = leafMsg row 32 [padLo, closeHi] m := by
  by_cases h : m < 32
  · rw [pl0Pk, leaf0Val_row h, leafMsg, ite_eq_left h]
  · rw [pl0Pk, show 2 + m = 34 + (m - 32) by omega, leaf0Val_pad (by omega), leafMsg,
      ite_eq_right h]
    obtain ⟨j, hj⟩ : ∃ j, m - 32 = j := ⟨_, rfl⟩
    rw [hj]
    have hj2 : j < 2 := by omega
    interval_cases j <;> rfl

/-- The zero/padding run's zeros in `pcs_leaf0`'s frame. -/
theorem leaf0Val_zeros :
    ∀ i < 4, leaf0Val eqw query p row ws (.n (val% «pcs_leaf0» "pad_run" + 1 + i)) = 0 :=
  fun i hi ↦ by
    rw [show 36 + 1 + i = 34 + (3 + i) by omega]
    refine leaf0Val_padAt (by omega) ?_
    interval_cases i <;> rfl

/-- `pcs_leaf0`'s sponge holds at the honest frame. -/
theorem leaf0_sponge :
    ∀ a, Stmt.atom a ∈ spongeT pl0Pk 36 41 4 → a.Holds rd (leaf0Val eqw query p row ws) :=
  sponge_honest (fun m hm ↦ leaf0Val_msg (by omega))
    (leafMsg_limb2 row 32 (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl))
    leaf0Val_zeros (fun o ho ↦ leaf0Val_sp (by omega))

/-- The padding's first cell. -/
private theorem leaf0_padLo :
    (Atom.const (.n (val% «pcs_leaf0» "pad_lo")) (word 31 0)).Holds rd
      (leaf0Val eqw query p row ws) :=
  leaf0Val_padAt (i := 0) (by omega) word_padLo.symm

/-- The padding's closing cell. -/
private theorem leaf0_closeHi :
    (Atom.const (.n (val% «pcs_leaf0» "pad_lo" + 1)) (word 0 (2 ^ 63))).Holds rd
      (leaf0Val eqw query p row ws) :=
  leaf0Val_padAt (i := 1) (by omega) word_closeHi.symm

/-- The zero/padding run: a one, then four zeros. -/
private theorem leaf0_padRun :
    ∀ a, Stmt.atom a ∈ oqPadT (val% «pcs_leaf0» "pad_run") →
      a.Holds rd (leaf0Val eqw query p row ws) := by
  intro a ha
  simp only [oqPadT, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact leaf0Val_padAt (i := 2) (by omega) word_one.symm
  · exact leaf0Val_padAt (i := 3) (by omega) word_zero.symm
  · exact leaf0Val_padAt (i := 4) (by omega) word_zero.symm
  · exact leaf0Val_padAt (i := 5) (by omega) word_zero.symm
  · exact leaf0Val_padAt (i := 6) (by omega) word_zero.symm

/-- The returned value is the address: each side evaluated alone, as the kernel compares the two
if-chains slowly. -/
private theorem leaf0_copy :
    (Atom.copy (.n (val% «pcs_leaf0» "node" + 1)) (.n (val% «pcs_leaf0» "node"))).Holds rd
      (leaf0Val eqw query p row ws) := by
  have h1 : leaf0Val eqw query p row ws (.n (val% «pcs_leaf0» "node" + 1)) = p := rfl
  have h2 : leaf0Val eqw query p row ws (.n (val% «pcs_leaf0» "node")) = p := rfl
  exact h1.trans h2.symm

/-- The weights loaded are the table's words. -/
private theorem leaf0_load (hws : ws.length = 24) (heqw : WordsAt rd eqw ws) :
    ∀ a, Stmt.atom a ∈ l0LoadT (.n 0) 120 eqw0 → a.Holds rd (leaf0Val eqw query p row ws) := by
  intro a ha
  obtain ⟨c, hc, h⟩ := List.mem_map.mp ha
  cases h
  have hc : c < 24 := List.mem_range.mp hc
  show LoadHolds rd (leaf0Val eqw query p row ws (.n 0)) c
    (leaf0Val eqw query p row ws (.n (120 + c)))
  rw [leaf0Val_wt hc, show leaf0Val eqw query p row ws (.n 0) = eqw from rfl]
  exact heqw c (by omega)

/-- The frame's cells, from the last one down, as the fold reads them. -/
private theorem leaf0Val_cell {n : ℕ} (hn : n < 32) :
    leaf0Val eqw query p row ws (.n (l0Cell 0 2 (31 - n))) = rowCell row (31 - n) := by
  rw [l0Cell_zero]
  exact leaf0Val_row (by omega)

/-- `pcs_leaf0`'s fold holds at the honest frame. -/
theorem leaf0_fold :
    ∀ a, Stmt.atom a ∈ l0FoldT 0 120 2 144 → a.Holds rd (leaf0Val eqw query p row ws) :=
  l0Fold_honest (fun _ hk ↦ leaf0Val_wt hk) (fun _ hn ↦ leaf0Val_cell hn)
    (fun _ ho ↦ leaf0Val_fold ho)

/-- **`pcs_leaf0`'s atoms hold at the honest frame**, where the table's words, the query's fold
cell and the returned address do. -/
theorem leaf0A_honest (hws : ws.length = 24) (heqw : WordsAt rd eqw ws)
    (hfold : LoadHolds rd query qFold
      (leaf0Val eqw query p row ws (.n (val% «pcs_leaf0» "fold"))))
    (hF : (Atom.frameAddr (.n (val% «pcs_leaf0» "node"))
      ((List.range 13).map fun c ↦ V.n (val% «pcs_leaf0» "digest" + c))).Holds rd
        (leaf0Val eqw query p row ws)) :
    ∀ a, Stmt.atom a ∈ pcsLeaf0A → a.Holds rd (leaf0Val eqw query p row ws) := by
  intro a ha
  simp only [pcsLeaf0A, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Stmt.atom.injEq] at ha
  rcases ha with (((((rfl | rfl | rfl) | ha) | ha) | ha) | ha) | rfl | rfl | rfl
  · trivial
  · exact leaf0_padLo
  · exact leaf0_closeHi
  · exact leaf0_padRun a ha
  · exact leaf0_sponge a ha
  · exact leaf0_load hws heqw a ha
  · exact leaf0_fold a ha
  · exact hfold
  · exact hF
  · exact leaf0_copy

/-- `pcs_leaf0`'s atoms are exact at the honest frame. -/
theorem leaf0A_exact :
    ∀ a, Stmt.atom a ∈ pcsLeaf0A → a.Exact rd (leaf0Val eqw query p row ws) := by
  intro a ha
  simp only [pcsLeaf0A, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Stmt.atom.injEq] at ha
  rcases ha with (((((rfl | rfl | rfl) | ha) | ha) | ha) | ha) | rfl | rfl | rfl
  · trivial
  · trivial
  · trivial
  · exact oqPadT_exact a ha
  · exact spongeT_exact a ha
  · obtain ⟨c, -, h⟩ := List.mem_map.mp ha
    cases h
    trivial
  · exact l0Fold_exact (fun _ ho ↦ leaf0Val_fold ho) a ha
  · trivial
  · trivial
  · trivial

end Leaf0

/-! ## `pcs_leaf1`'s frame -/

/-- Pair `q`'s ten values (`oqSplitT`): the middle cell's limbs `lo` and `hi`, then the lanes
`c₀ + y²·lo` and `hi + y·c₂`. -/
def splitW (row : List K) (q : ℕ) : List E :=
  [ofK (row.getD (6 * q + 2) 0), rowCell row (3 * q + 1) + ofK (row.getD (6 * q + 2) 0), yInvW,
    ofK (row.getD (6 * q + 3) 0), word 0 0 1, word 0 0 1 * ofK (row.getD (6 * q + 2) 0),
    rowCell row (3 * q) + word 0 0 1 * ofK (row.getD (6 * q + 2) 0), word 0 1,
    word 0 1 * rowCell row (3 * q + 2),
    ofK (row.getD (6 * q + 3) 0) + word 0 1 * rowCell row (3 * q + 2)]

/-- The value at offset `o` of the lanes. -/
def splitV (row : List K) (o : ℕ) : E := (splitW row (o / 10)).getD (o % 10) 0

/-- Lane `l`'s value. -/
def laneW (row : List K) (l : ℕ) : E := (splitW row (l / 2)).getD (if l % 2 = 0 then 6 else 9) 0

/-- **A lane's value is the row's lane**: three words of `K`. -/
theorem laneW_eq (row : List K) (l : ℕ) :
    laneW row l =
      E.ofLimbs (row.getD (3 * l) 0) (row.getD (3 * l + 1) 0) (row.getD (3 * l + 2) 0) := by
  rcases Nat.mod_two_eq_zero_or_one l with h | h
  · obtain ⟨q, rfl⟩ : ∃ q, l = 2 * q := ⟨l / 2, by omega⟩
    rw [laneW, ite_eq_left h, show 2 * q / 2 = q by omega]
    show rowCell row (3 * q) + word 0 0 1 * ofK (row.getD (6 * q + 2) 0) = _
    rw [show word 0 0 1 = y * y by rw [y_mul_y]; rfl, add_y_mul_y_mul_ofK, rowCell,
      show 2 * (3 * q) = 3 * (2 * q) by omega, show 6 * q + 2 = 3 * (2 * q) + 2 by omega]
    simp
  · obtain ⟨q, rfl⟩ : ∃ q, l = 2 * q + 1 := ⟨l / 2, by omega⟩
    rw [laneW, ite_eq_right (by omega), show (2 * q + 1) / 2 = q by omega]
    show ofK (row.getD (6 * q + 3) 0) + word 0 1 * rowCell row (3 * q + 2) = _
    rw [word_y, mul_comm y, rowCell, ofLimbs_mul_y, ofK_eq_ofLimbs, add_limbs,
      show 6 * q + 3 = 3 * (2 * q + 1) by omega,
      show 2 * (3 * q + 2) = 3 * (2 * q + 1) + 1 by omega]
    simp

/-- `pcs_leaf1`'s honest value of the number `k`: the arguments, then from the first value of each
on, the row's `48` cells, the padding's cells and the zero/padding run, the sponge, the lanes, the
fold's dot product, and the returned address. -/
def leaf1W (eqw query p : E) (row : List K) (ws : List E) (k : ℕ) : E :=
  if k < val% «pcs_leaf1» "cells[0]" then ([eqw, query] : List E).getD k 0
  else if k < val% «pcs_leaf1» "pad_lo" then rowCell row (k - val% «pcs_leaf1» "cells[0]")
  else if k < val% «pcs_leaf1» "sponge" then
    ([padLo, 0, closeHi, 1, 0, 0, 0, 0] : List E).getD (k - val% «pcs_leaf1» "pad_lo") 0
  else if k < val% «pcs_leaf1» "lanes" then
    spV (leafMsg row 48 [padLo, 0, closeHi]) 6 (k - val% «pcs_leaf1» "sponge")
  else if k < val% «pcs_leaf1» "dot" then splitV row (k - val% «pcs_leaf1» "lanes")
  else if k < val% «pcs_leaf1» "node" then
    dotV (fun l ↦ ws.getD l 0) (laneW row) (k - val% «pcs_leaf1» "dot")
  else p

/-- **`pcs_leaf1`'s honest frame.** -/
def leaf1Val (eqw query p : E) (row : List K) (ws : List E) : Val :=
  fun v ↦ leaf1W eqw query p row ws v.idx

section Leaf1

variable {eqw query p : E} {row : List K} {ws : List E}

theorem leaf1Val_row {j : ℕ} (hj : j < 48) :
    leaf1Val eqw query p row ws (.n (val% «pcs_leaf1» "cells[0]" + j)) = rowCell row j := by
  show leaf1W eqw query p row ws (2 + j) = _
  rw [leaf1W, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem leaf1Val_pad {i : ℕ} (hi : i < 8) :
    leaf1Val eqw query p row ws (.n (val% «pcs_leaf1» "pad_lo" + i)) =
      ([padLo, 0, closeHi, 1, 0, 0, 0, 0] : List E).getD i 0 := by
  show leaf1W eqw query p row ws (50 + i) = _
  rw [leaf1W, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem leaf1Val_sp {o : ℕ} (ho : o < 123) :
    leaf1Val eqw query p row ws (.n (val% «pcs_leaf1» "sponge" + o)) =
      spV (leafMsg row 48 [padLo, 0, closeHi]) 6 o := by
  show leaf1W eqw query p row ws (58 + o) = _
  rw [leaf1W, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem leaf1Val_split {o : ℕ} (ho : o < 160) :
    leaf1Val eqw query p row ws (.n (val% «pcs_leaf1» "lanes" + o)) = splitV row o := by
  show leaf1W eqw query p row ws (181 + o) = _
  rw [leaf1W, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem leaf1Val_dot {o : ℕ} (ho : o < 95) :
    leaf1Val eqw query p row ws (.n (val% «pcs_leaf1» "dot" + o)) =
      dotV (fun l ↦ ws.getD l 0) (laneW row) o := by
  show leaf1W eqw query p row ws (341 + o) = _
  rw [leaf1W, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

/-- A pair's values at the honest frame. -/
theorem leaf1Val_pair {q r : ℕ} (hq : q < 16) (hr : r < 10) :
    leaf1Val eqw query p row ws (.n (val% «pcs_leaf1» "lanes" + 10 * q + r)) =
      (splitW row q).getD r 0 := by
  rw [Nat.add_assoc, leaf1Val_split (by omega), splitV, show (10 * q + r) / 10 = q by omega,
    show (10 * q + r) % 10 = r by omega]

/-- A lane's value at the honest frame. -/
theorem leaf1Val_lane {l : ℕ} (hl : l < 32) :
    leaf1Val eqw query p row ws (.n (oqLane (val% «pcs_leaf1» "lanes") l)) = laneW row l := by
  rw [oqLane, leaf1Val_pair (by omega) (by split <;> omega), laneW]

/-- `pcs_leaf1`'s lanes hold at the honest frame. -/
theorem leaf1_splits :
    ∀ a, Stmt.atom a ∈ oqSplitsT pl1Oq 2 181 → a.Holds rd (leaf1Val eqw query p row ws) := by
  intro a ha
  obtain ⟨_, hb, ha⟩ := List.mem_flatten.mp ha
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
  have hq : q < 16 := List.mem_range.mp hq
  have c0 : leaf1Val eqw query p row ws (.n (2 + 3 * q)) = rowCell row (3 * q) :=
    leaf1Val_row (by omega)
  have c1 : leaf1Val eqw query p row ws (.n (2 + 3 * q + 1)) = rowCell row (3 * q + 1) := by
    rw [Nat.add_assoc]
    exact leaf1Val_row (by omega)
  have c2 : leaf1Val eqw query p row ws (.n (2 + 3 * q + 2)) = rowCell row (3 * q + 2) := by
    rw [Nat.add_assoc]
    exact leaf1Val_row (by omega)
  have g : ∀ r < 10, leaf1Val eqw query p row ws (.n (181 + 10 * q + r)) =
      (splitW row q).getD r 0 := fun r hr ↦ leaf1Val_pair hq hr
  have g0 := g 0 (by omega); have g1 := g 1 (by omega); have g2 := g 2 (by omega)
  have g3 := g 3 (by omega); have g4 := g 4 (by omega); have g5 := g 5 (by omega)
  have g6 := g 6 (by omega); have g7 := g 7 (by omega); have g8 := g 8 (by omega)
  have g9 := g 9 (by omega)
  simp only [splitW, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at g0 g1 g2 g3 g4
  simp only [splitW, List.getD_cons_zero, List.getD_cons_succ] at g5 g6 g7 g8 g9
  unfold oqSplitT at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · show _ = _ + _
    rw [g1, c1, g0]
  · exact g2
  · show _ = _ * _
    rw [g3, g1, g2, rowCell_split row q]
  · show IsInK _ ∧ IsInK _
    rw [g0, g3]
    exact ⟨ofK_isInK _, ofK_isInK _⟩
  · exact g4
  · show _ = _ * _
    rw [g5, g4, g0]
  · show _ = _ + _
    rw [g6, c0, g5]
  · exact g7
  · show _ = _ * _
    rw [g8, g7, c2]
  · show _ = _ + _
    rw [g9, g3, g8]

/-- `pcs_leaf1`'s lanes are exact at the honest frame: a pair's hinted limb is its middle cell's
low limb. -/
theorem leaf1_splits_exact :
    ∀ a, Stmt.atom a ∈ oqSplitsT pl1Oq 2 181 → a.Exact rd (leaf1Val eqw query p row ws) := by
  intro a ha
  obtain ⟨_, hb, ha⟩ := List.mem_flatten.mp ha
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
  have hq : q < 16 := List.mem_range.mp hq
  have c1 : leaf1Val eqw query p row ws (.n (2 + 3 * q + 1)) = rowCell row (3 * q + 1) := by
    rw [Nat.add_assoc]
    exact leaf1Val_row (by omega)
  have g0 : leaf1Val eqw query p row ws (.n (181 + 10 * q)) = ofK (row.getD (6 * q + 2) 0) :=
    leaf1Val_pair (r := 0) hq (by omega)
  unfold oqSplitT at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show [leaf1Val eqw query p row ws (.n (181 + 10 * q))] =
      [ofK ((leaf1Val eqw query p row ws (.n (2 + 3 * q + 1))).limb 0)]
    rw [g0, c1, show 6 * q + 2 = 2 * (3 * q + 1) by omega]
    rfl
  all_goals trivial

theorem leaf1Val_padAt {i : ℕ} (hi : i < 8) {x : E}
    (hx : ([padLo, 0, closeHi, 1, 0, 0, 0, 0] : List E).getD i 0 = x) :
    leaf1Val eqw query p row ws (.n (val% «pcs_leaf1» "pad_lo" + i)) = x :=
  (leaf1Val_pad hi).trans hx

/-- `pcs_leaf1`'s message cells: the row's cells, then the padding's three. -/
theorem leaf1Val_msg {m : ℕ} (hm : m < 51) :
    leaf1Val eqw query p row ws (.n (pl1Pk m)) = leafMsg row 48 [padLo, 0, closeHi] m := by
  by_cases h : m < 48
  · rw [pl1Pk, leaf1Val_row h, leafMsg, ite_eq_left h]
  · rw [pl1Pk, show 2 + m = 50 + (m - 48) by omega, leaf1Val_pad (by omega), leafMsg,
      ite_eq_right h]
    obtain ⟨j, hj⟩ : ∃ j, m - 48 = j := ⟨_, rfl⟩
    rw [hj]
    have hj3 : j < 3 := by omega
    interval_cases j <;> rfl

/-- The zero/padding run's zeros in `pcs_leaf1`'s frame. -/
theorem leaf1Val_zeros :
    ∀ i < 4, leaf1Val eqw query p row ws (.n (val% «pcs_leaf1» "pad_run" + 1 + i)) = 0 :=
  fun i hi ↦ by
    rw [show 53 + 1 + i = 50 + (4 + i) by omega]
    refine leaf1Val_padAt (by omega) ?_
    interval_cases i <;> rfl

/-- `pcs_leaf1`'s sponge holds at the honest frame. -/
theorem leaf1_sponge :
    ∀ a, Stmt.atom a ∈ spongeT pl1Pk 53 58 6 → a.Holds rd (leaf1Val eqw query p row ws) :=
  sponge_honest (fun m hm ↦ leaf1Val_msg (by omega))
    (leafMsg_limb2 row 48 (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> rfl))
    leaf1Val_zeros (fun o ho ↦ leaf1Val_sp (by omega))

/-- The padding's first cell. -/
private theorem leaf1_padLo :
    (Atom.const (.n (val% «pcs_leaf1» "pad_lo")) (word 31 0)).Holds rd
      (leaf1Val eqw query p row ws) :=
  leaf1Val_padAt (i := 0) (by omega) word_padLo.symm

/-- The padding's middle cell. -/
private theorem leaf1_padZero :
    (Atom.const (.n (val% «pcs_leaf1» "pad_lo" + 1)) (word 0 0)).Holds rd
      (leaf1Val eqw query p row ws) :=
  leaf1Val_padAt (i := 1) (by omega) word_zero.symm

/-- The padding's closing cell. -/
private theorem leaf1_closeHi :
    (Atom.const (.n (val% «pcs_leaf1» "pad_lo" + 2)) (word 0 (2 ^ 63))).Holds rd
      (leaf1Val eqw query p row ws) :=
  leaf1Val_padAt (i := 2) (by omega) word_closeHi.symm

/-- The zero/padding run: a one, then four zeros. -/
private theorem leaf1_padRun :
    ∀ a, Stmt.atom a ∈ oqPadT (val% «pcs_leaf1» "pad_run") →
      a.Holds rd (leaf1Val eqw query p row ws) := by
  intro a ha
  simp only [oqPadT, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact leaf1Val_padAt (i := 3) (by omega) word_one.symm
  · exact leaf1Val_padAt (i := 4) (by omega) word_zero.symm
  · exact leaf1Val_padAt (i := 5) (by omega) word_zero.symm
  · exact leaf1Val_padAt (i := 6) (by omega) word_zero.symm
  · exact leaf1Val_padAt (i := 7) (by omega) word_zero.symm

/-- The returned value is the address: each side evaluated alone, as the kernel compares the two
if-chains slowly. -/
private theorem leaf1_copy :
    (Atom.copy (.n (val% «pcs_leaf1» "node" + 1)) (.n (val% «pcs_leaf1» "node"))).Holds rd
      (leaf1Val eqw query p row ws) := by
  have h1 : leaf1Val eqw query p row ws (.n (val% «pcs_leaf1» "node" + 1)) = p := rfl
  have h2 : leaf1Val eqw query p row ws (.n (val% «pcs_leaf1» "node")) = p := rfl
  exact h1.trans h2.symm

private theorem leaf1_dot (hws : ws.length = 32) (heqw : WordsAt rd eqw ws) :
    ∀ a, Stmt.atom a ∈ dotT (.n 0) 341 (oqLane 181) 32 →
      a.Holds rd (leaf1Val eqw query p row ws) :=
  dot_honest (eqw := .n 0) (D := 341) (n := 32) (e := fun l ↦ ws.getD l 0)
    (ln := laneW row) (fun l hl ↦ heqw l (by omega)) (fun l hl ↦ leaf1Val_lane hl)
    (fun o ho ↦ leaf1Val_dot (by omega))

/-- **`pcs_leaf1`'s atoms hold at the honest frame**, where the table's words, the query's fold
cell and the returned address do. -/
theorem leaf1A_honest (hws : ws.length = 32) (heqw : WordsAt rd eqw ws)
    (hfold : LoadHolds rd query qFold
      (leaf1Val eqw query p row ws (.n (val% «pcs_leaf1» "fold"))))
    (hF : (Atom.frameAddr (.n (val% «pcs_leaf1» "node"))
      ((List.range 13).map fun c ↦ V.n (val% «pcs_leaf1» "digest" + c))).Holds rd
        (leaf1Val eqw query p row ws)) :
    ∀ a, Stmt.atom a ∈ pcsLeaf1A → a.Holds rd (leaf1Val eqw query p row ws) := by
  intro a ha
  simp only [pcsLeaf1A, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Stmt.atom.injEq] at ha
  rcases ha with (((((rfl | rfl | rfl | rfl) | ha) | ha) | ha) | ha) | rfl | rfl | rfl
  · trivial
  · exact leaf1_padLo
  · exact leaf1_padZero
  · exact leaf1_closeHi
  · exact leaf1_padRun a ha
  · exact leaf1_sponge a ha
  · exact leaf1_splits a ha
  · exact leaf1_dot hws heqw a ha
  · exact hfold
  · exact hF
  · exact leaf1_copy

/-- `pcs_leaf1`'s atoms are exact at the honest frame. -/
theorem leaf1A_exact :
    ∀ a, Stmt.atom a ∈ pcsLeaf1A → a.Exact rd (leaf1Val eqw query p row ws) := by
  intro a ha
  simp only [pcsLeaf1A, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Stmt.atom.injEq] at ha
  rcases ha with (((((rfl | rfl | rfl | rfl) | ha) | ha) | ha) | ha) | rfl | rfl | rfl
  · trivial
  · trivial
  · trivial
  · trivial
  · exact oqPadT_exact a ha
  · exact spongeT_exact a ha
  · exact leaf1_splits_exact a ha
  · exact dotT_exact a ha
  · trivial
  · trivial
  · trivial

end Leaf1

/-! ## The honest frame of a level's leaf function -/

/-- The number of the returned address's value in the frame of level `i`'s leaf function; the
returned value is the next. -/
def leafAddrV (i : ℕ) : ℕ := if i = 0 then val% «pcs_leaf0» "node" else val% «pcs_leaf1» "node"

/-- The number of the fold's value, which the store into the query's fold cell loads. -/
def leafFoldV (i : ℕ) : ℕ := if i = 0 then val% «pcs_leaf0» "fold" else val% «pcs_leaf1» "fold"

/-- The atoms of level `i`'s leaf function. -/
def leafA (i : ℕ) : List Stmt := if i = 0 then pcsLeaf0A else pcsLeaf1A

/-- The values the row's hint writes: `32` cells at level `0`, `48` later. -/
def leafHintVs (i : ℕ) : List V :=
  (List.range (if i = 0 then 32 else 48)).map fun j ↦ .n (2 + j)

/-- **The honest frame of level `i`'s leaf function**: `eqw`, `query` the arguments, `p` the
returned address, `row` the leaf's words, `ws` the words of the table at `eqw`. -/
def leafVal (i : ℕ) (eqw query p : E) (row : List K) (ws : List E) : Val :=
  if i = 0 then leaf0Val eqw query p row ws else leaf1Val eqw query p row ws

/-- The fold the honest frame holds: the row's fold by the words `ws`. -/
def leafFoldW (i : ℕ) (row : List K) (ws : List E) : E :=
  leafVal i 0 0 0 row ws (.n (leafFoldV i))

/-- The thirteen cells of the last state the honest frame holds. -/
def leafRunW (i : ℕ) (row : List K) : List E :=
  (List.range 13).map fun c ↦ leafVal i 0 0 0 row [] (.n (leafOut i + c))

section Leaf

variable {i : ℕ} {eqw query p : E} {row : List K} {ws : List E}

/-- Level `0`'s frame is `pcs_leaf0`'s. The proofs rewrite by it: the kernel compares a value of
`leafVal 0` with `leaf0Val`'s slowly, one if-chain a step behind the other. -/
theorem leafVal_zero : leafVal 0 eqw query p row ws = leaf0Val eqw query p row ws := by
  rw [leafVal, ite_eq_left rfl]

theorem leafFoldV_zero : leafFoldV 0 = val% «pcs_leaf0» "fold" := rfl

theorem leafVal_succ (i : ℕ) :
    leafVal (i + 1) eqw query p row ws = leaf1Val eqw query p row ws := by
  rw [leafVal, ite_eq_right (Nat.succ_ne_zero i)]

theorem leafFoldV_succ (i : ℕ) : leafFoldV (i + 1) = val% «pcs_leaf1» "fold" := by
  rw [leafFoldV, ite_eq_right (Nat.succ_ne_zero i)]

theorem leafAddrV_succ (i : ℕ) : leafAddrV (i + 1) = val% «pcs_leaf1» "node" := by
  rw [leafAddrV, ite_eq_right (Nat.succ_ne_zero i)]

theorem leafOut_succ (i : ℕ) : leafOut (i + 1) = val% «pcs_leaf1» "digest" := by
  rw [leafOut, ite_eq_right (Nat.succ_ne_zero i)]

theorem leafA_succ (i : ℕ) : leafA (i + 1) = pcsLeaf1A := by
  rw [leafA, ite_eq_right (Nat.succ_ne_zero i)]

theorem leafVal_eqw :
    leafVal i eqw query p row ws (.n (val% «pcs_leaf0» «pcs_leaf1» "eqw")) = eqw := by
  rcases i with _ | i <;> rfl

theorem leafVal_query :
    leafVal i eqw query p row ws (.n (val% «pcs_leaf0» «pcs_leaf1» "query")) = query := by
  rcases i with _ | i <;> rfl

theorem leafVal_addr : leafVal i eqw query p row ws (.n (leafAddrV i)) = p := by
  rcases i with _ | i <;> rfl

theorem leafVal_ret : leafVal i eqw query p row ws (.n (leafAddrV i + 1)) = p := by
  rcases i with _ | i <;> rfl

/-- The fold in `pcs_leaf1`'s honest frame: the dot product's last sum. -/
theorem leafFoldW_succ (i : ℕ) (row : List K) (ws : List E) :
    leafFoldW (i + 1) row ws = dotAccW (fun l ↦ ws.getD l 0) (laneW row) 31 := by
  rw [leafFoldW, leafVal_succ, leafFoldV_succ]
  exact (leaf1Val_dot (eqw := 0) (query := 0) (p := 0) (row := row) (ws := ws) (o := 94)
    (by omega)).trans (dotV_acc _ _ 31)

theorem leafVal_fold : leafVal i eqw query p row ws (.n (leafFoldV i)) = leafFoldW i row ws := by
  rcases i with _ | i
  · rw [leafFoldW, leafVal_zero, leafVal_zero, leafFoldV_zero]
    exact (leaf0Val_fold (eqw := eqw) (query := query) (p := p) (row := row) (ws := ws)
      (o := 148) (by omega)).trans (leaf0Val_fold (eqw := 0) (query := 0) (p := 0) (row := row)
      (ws := ws) (o := 148) (by omega)).symm
  · rw [leafFoldW, leafVal_succ, leafVal_succ, leafFoldV_succ]
    exact (leaf1Val_dot (eqw := eqw) (query := query) (p := p) (row := row) (ws := ws)
      (o := 94) (by omega)).trans (leaf1Val_dot (eqw := 0) (query := 0) (p := 0) (row := row)
      (ws := ws) (o := 94) (by omega)).symm

theorem getD_leafRunW {c : ℕ} (hc : c < 13) :
    (leafRunW i row).getD c 0 = leafVal i 0 0 0 row [] (.n (leafOut i + c)) := by
  rw [leafRunW, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc]
  rfl

theorem leafVal_run {c : ℕ} (hc : c < 13) :
    leafVal i eqw query p row ws (.n (leafOut i + c)) = (leafRunW i row).getD c 0 := by
  rw [getD_leafRunW hc]
  rcases i with _ | i
  · have e : ∀ (eqw query p : E) (ws : List E),
        leafVal 0 eqw query p row ws (.n (leafOut 0 + c)) =
          spV (leafMsg row 32 [padLo, closeHi]) 4 (66 + c) := fun eqw query p ws ↦ by
      show leaf0Val eqw query p row ws (.n (107 + c)) = _
      rw [show 107 + c = 41 + (66 + c) by omega]
      exact leaf0Val_sp (by omega)
    exact (e _ _ _ _).trans (e _ _ _ _).symm
  · have e : ∀ (eqw query p : E) (ws : List E),
        leafVal (i + 1) eqw query p row ws (.n (leafOut (i + 1) + c)) =
          spV (leafMsg row 48 [padLo, 0, closeHi]) 6 (110 + c) := fun eqw query p ws ↦ by
      show leaf1Val eqw query p row ws (.n (168 + c)) = _
      rw [show 168 + c = 58 + (110 + c) by omega]
      exact leaf1Val_sp (by omega)
    exact (e _ _ _ _).trans (e _ _ _ _).symm

/-- **The honest frame's hinted cells are the row's**, as the prover lays them out. -/
theorem leafVal_hint (hrow : row.length = rowLen (levelBase i) (levelFolds i)) :
    (leafHintVs i).map (leafVal i eqw query p row ws) = LeanVM.Guest.Prover.leafCells row := by
  rcases i with _ | i
  · have h64 : row.length = 64 := hrow
    have e : LeanVM.Guest.Prover.leafCells row = (List.range 32).map (rowCell row) := by
      show (List.range (row.length / 2)).map (rowCell row) = _
      rw [h64]
    rw [e]
    show ((List.range 32).map fun j ↦ V.n (2 + j)).map (leaf0Val eqw query p row ws) = _
    rw [List.map_map]
    exact List.map_congr_left fun j hj ↦ leaf0Val_row (List.mem_range.mp hj)
  · have h96 : row.length = 96 := hrow
    have e : LeanVM.Guest.Prover.leafCells row = (List.range 48).map (rowCell row) := by
      show (List.range (row.length / 2)).map (rowCell row) = _
      rw [h96]
    rw [e]
    show ((List.range 48).map fun j ↦ V.n (2 + j)).map (leaf1Val eqw query p row ws) = _
    rw [List.map_map]
    exact List.map_congr_left fun j hj ↦ leaf1Val_row (List.mem_range.mp hj)

/-- **Every atom of the body holds at the honest frame**, where the table's words at `eqw`, the
fold in the query's fold cell and the returned address do. -/
theorem leafA_honest (_hrow : row.length = rowLen (levelBase i) (levelFolds i))
    (hws : ws.length = foldTabLen (levelBase i) (levelFolds i)) (heqw : WordsAt rd eqw ws)
    (hfold : LoadHolds rd query qFold (leafFoldW i row ws))
    (hF : (Atom.frameAddr (.n (leafAddrV i))
      ((List.range 13).map fun c ↦ V.n (leafOut i + c))).Holds rd
        (leafVal i eqw query p row ws)) :
    ∀ a, Stmt.atom a ∈ leafA i → a.Holds rd (leafVal i eqw query p row ws) := by
  rw [← leafVal_fold (eqw := eqw) (query := query) (p := p)] at hfold
  rcases i with _ | i
  · rw [leafVal_zero, leafFoldV_zero] at hfold
    rw [leafVal_zero] at hF ⊢
    exact leaf0A_honest hws heqw hfold hF
  · rw [leafVal_succ, leafFoldV_succ] at hfold
    rw [leafAddrV_succ, leafOut_succ, leafVal_succ] at hF
    rw [leafA_succ, leafVal_succ]
    exact leaf1A_honest hws heqw hfold hF

/-- **Every atom of the body is exact at the honest frame**, on every reader. -/
theorem leafA_exact (_hrow : row.length = rowLen (levelBase i) (levelFolds i)) :
    ∀ a, Stmt.atom a ∈ leafA i → a.Exact rd (leafVal i eqw query p row ws) := by
  rcases i with _ | i
  · exact leaf0A_exact
  · exact leaf1A_exact

/-- **The honest frame's last state starts with the row's leaf digest**, in the odd layout. -/
theorem leafRunW_node (hrow : row.length = rowLen (levelBase i) (levelFolds i)) {j : ℕ}
    (hj : j < 3) : (leafRunW i row).getD j 0 = (digestOdd (leafDigest row)).getD j 0 := by
  rw [getD_leafRunW (by omega)]
  rcases i with _ | i
  · have h64 : row.length = 64 := hrow
    obtain ⟨hS, -⟩ := sponge_sound (rd := fun _ ↦ none) (by decide)
      (leaf0_sponge (eqw := 0) (query := 0) (p := 0) (row := row) (ws := [])) leaf0Val_zeros
    have hcells : spCells pl0Pk 4 (leaf0Val 0 0 0 row []) =
        (List.range 32).map (rowCell row) ++ [padLo, closeHi] := by
      rw [spCells, show (17 * 4 + 1) / 2 = 32 + 2 from rfl, List.range_add, List.map_append]
      exact congrArg₂ (· ++ ·)
        (List.map_congr_left fun m hm ↦ leaf0Val_row (List.mem_range.mp hm)) rfl
    have hbytes : cellsBytes ((List.range 32).map (rowCell row)) = row.flatMap K.toBytes :=
      cellsBytes_packed row 32 h64
    have hdig := leafDigest_cells (z := 2) hbytes (by rw [h64]; decide) (by rw [h64]) pad2_bytes
    rw [show row.length / 17 + 1 = 4 by rw [h64]] at hdig
    rw [hcells] at hS
    exact (hS ⟨j, by omega⟩).trans
      ((digestOdd_digest320Of _ ⟨j, by omega⟩ hj).trans (by rw [hdig]))
  · have h96 : row.length = 96 := hrow
    obtain ⟨hS, -⟩ := sponge_sound (rd := fun _ ↦ none) (by decide)
      (leaf1_sponge (eqw := 0) (query := 0) (p := 0) (row := row) (ws := [])) leaf1Val_zeros
    have hcells : spCells pl1Pk 6 (leaf1Val 0 0 0 row []) =
        (List.range 48).map (rowCell row) ++ [padLo, 0, closeHi] := by
      rw [spCells, show (17 * 6 + 1) / 2 = 48 + 3 from rfl, List.range_add, List.map_append]
      exact congrArg₂ (· ++ ·)
        (List.map_congr_left fun m hm ↦ leaf1Val_row (List.mem_range.mp hm)) rfl
    have hbytes : cellsBytes ((List.range 48).map (rowCell row)) = row.flatMap K.toBytes :=
      cellsBytes_packed row 48 h96
    have hdig := leafDigest_cells (z := 4) hbytes (by rw [h96]; decide) (by rw [h96]) pad3_bytes
    rw [show row.length / 17 + 1 = 6 by rw [h96]] at hdig
    rw [hcells] at hS
    exact (hS ⟨j, by omega⟩).trans
      ((digestOdd_digest320Of _ ⟨j, by omega⟩ hj).trans (by rw [hdig]))

/-- **The honest frame's fold over what the level's rows fold by is the row's fold**: at level `0`
by the fold's soundness at the honest frame (`l0Fold_sound`), later the dot product with the eq
table. -/
theorem leafFoldW_eqw (hrow : row.length = rowLen (levelBase i) (levelFolds i)) {alphas : List E}
    (hal : alphas.length = levelFolds i) :
    leafFoldW i row (foldTabW (levelBase i) alphas) =
      foldRow (lanesOf (levelBase i) row) alphas := by
  rcases i with _ | i
  · have h64 : row.length = 64 := hrow
    have hal6 : alphas.length = 6 := hal
    have hP : ∀ a, Stmt.atom a ∈ l0PrepT 0 2 →
        a.Holds (fun _ ↦ none) (leaf0Val 0 0 0 row (l0Weights alphas)) := l0Prep_zero
    have hr : l0Row 0 2 (leaf0Val 0 0 0 row (l0Weights alphas)) = row :=
      l0Row_of_hint (by decide) h64 rfl hP fun j hj ↦
        (leaf0Val_row (show j < 32 from hj)).trans (by rw [Nat.zero_div, Nat.zero_add])
    have h := l0Fold_sound (rd := fun _ ↦ none) (z := 0) (w := 120) (b := 2) (D := 144)
      (by decide) leaf0_fold hP
      (fun c hc ↦ by rw [l0Cell_zero, leaf0Val_row hc]; exact rowCell_limb2 row c) hal6
      (fun k hk ↦ leaf0Val_wt hk)
    rw [hr] at h
    rw [foldTabW, ite_eq_left (show levelBase 0 = 1 from rfl), leafFoldW, leafVal_zero,
      leafFoldV_zero]
    exact h
  · have h96 : row.length = 96 := hrow
    have hal5 : alphas.length = 5 := hal
    have hlen : (lanesOf 0 row).length = 2 ^ alphas.length := by
      rw [hal5]
      show (extRow row).length = 32
      rw [length_extRow, h96]
    have hlane : ∀ l < 32, (lanesOf 0 row).getD l 0 = laneW row l := fun l hl ↦ by
      show (extRow row).getD l 0 = _
      rw [getD_extRow row l (by omega), laneW_eq]
    refine (leafFoldW_succ i row _).trans ((dotAccW_eq_sum _ _ (n := 32) (by omega)).trans ?_)
    rw [show foldRow (lanesOf (levelBase (i + 1)) row) alphas = foldRow (lanesOf 0 row) alphas
        from rfl,
      foldRow_eq_sum _ _ hlen, hal5, show (2 : ℕ) ^ 5 = 32 from rfl]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl := Finset.mem_range.mp hl
    show (eqKernel alphas).getD l 0 * laneW row l = _
    rw [hlane l hl]

end Leaf

end
end LeanVM.Guest.B1.Pcs
