/-
  LeanVM.Guest.B1.Pcs.LeafComplete

  `pcs_leaf0` and `pcs_leaf1`, conversely: the honest valuation of a row's leaf and fold.
-/

module

public import LeanVM.Guest.B1.Pcs.Leaf
public import LeanVM.Guest.Exact.Defs
import LeanVM.Guest.B1.Opening.QueriesLeaf
import LeanVM.Guest.B1.Opening.QueriesComplete2
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.CoreLemmas
import LeanVM.Guest.Value.Tower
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
* `leaf0Val`, `leaf1Val`: the frames of `pcs_leaf0` and `pcs_leaf1`, a value by its number.
* **`leafA_honest`**, `leafA_exact`: every atom of the body holds at `leafVal`, where the table,
  the query's fold cell and the returned address do, and is exact.
* `leafVal_hint`: the frame's hinted cells are the row's (`Prover.leafCells`).
* `leafRunW_node`: the frame's last state starts with the row's leaf digest.
* `leafFoldW_eqw`: the frame's fold over the eq table of the level's challenges is the row's fold.
* **`pcs_leaf_rel`**: the level's leaf function has the call `[eqw, query] ↦ [p]`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest
open LeanVM.Guest.B1 LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.Value.Keccak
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
      exact cellsOfState_top _ _ _
    · exact cellsOfState_top _ _ _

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

/-- A row's cell `j`: two words of `K`, the top limb zero. -/
def rowCell (row : List K) (j : ℕ) : E :=
  E.ofLimbs (row.getD (2 * j) 0) (row.getD (2 * j + 1) 0) 0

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

/-! ## `pcs_leaf0`'s frame -/

/-- The value at offset `o` of `pcs_leaf0`'s packs: pack `o / 3` is `y`, `y` times the pair's
second word, and the pair's cell. -/
def packV (row : List K) (o : ℕ) : E :=
  [word 0 1, word 0 1 * ofK (row.getD (2 * (o / 3) + 1) 0), rowCell row (o / 3)].getD (o % 3) 0

/-- `pcs_leaf0`'s honest value of the number `k`: the arguments, the row's `64` words, the packs,
the padding's cells and the zero/padding run, the sponge, the fold's dot product, lane `l` the word
`63 - l`, and the returned address. -/
def leaf0W (eqw query p : E) (row : List K) (ws : List E) (k : ℕ) : E :=
  if k < 2 then ([eqw, query] : List E).getD k 0
  else if k < 66 then ofK (row.getD (k - 2) 0)
  else if k < 162 then packV row (k - 66)
  else if k < 169 then ([padLo, closeHi, 1, 0, 0, 0, 0] : List E).getD (k - 162) 0
  else if k < 248 then spV (leafMsg row 32 [padLo, closeHi]) 4 (k - 169)
  else if k < 439 then
    dotV (fun l ↦ ws.getD l 0) (fun l ↦ ofK (row.getD (63 - l) 0)) (k - 248)
  else p

/-- **`pcs_leaf0`'s honest frame.** -/
def leaf0Val (eqw query p : E) (row : List K) (ws : List E) : Val :=
  fun v ↦ leaf0W eqw query p row ws v.idx

section Leaf0

variable {eqw query p : E} {row : List K} {ws : List E}

theorem leaf0Val_row {j : ℕ} (hj : j < 64) :
    leaf0Val eqw query p row ws (.n (2 + j)) = ofK (row.getD j 0) := by
  show leaf0W eqw query p row ws (2 + j) = _
  rw [leaf0W, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem leaf0Val_pack {o : ℕ} (ho : o < 96) :
    leaf0Val eqw query p row ws (.n (66 + o)) = packV row o := by
  show leaf0W eqw query p row ws (66 + o) = _
  rw [leaf0W, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem leaf0Val_pad {i : ℕ} (hi : i < 7) :
    leaf0Val eqw query p row ws (.n (162 + i)) =
      ([padLo, closeHi, 1, 0, 0, 0, 0] : List E).getD i 0 := by
  show leaf0W eqw query p row ws (162 + i) = _
  rw [leaf0W, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem leaf0Val_sp {o : ℕ} (ho : o < 79) :
    leaf0Val eqw query p row ws (.n (169 + o)) = spV (leafMsg row 32 [padLo, closeHi]) 4 o := by
  show leaf0W eqw query p row ws (169 + o) = _
  rw [leaf0W, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem leaf0Val_dot {o : ℕ} (ho : o < 191) :
    leaf0Val eqw query p row ws (.n (248 + o)) =
      dotV (fun l ↦ ws.getD l 0) (fun l ↦ ofK (row.getD (63 - l) 0)) o := by
  show leaf0W eqw query p row ws (248 + o) = _
  rw [leaf0W, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

/-- `pcs_leaf0`'s packs hold at the honest frame. -/
theorem leaf0_packs :
    ∀ a, Stmt.atom a ∈ pl0PacksT → a.Holds rd (leaf0Val eqw query p row ws) := by
  intro a ha
  obtain ⟨_, hb, ha⟩ := List.mem_flatten.mp ha
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
  have hi := List.mem_range.mp hi
  have w0 : leaf0Val eqw query p row ws (.n (2 + 2 * i)) = ofK (row.getD (2 * i) 0) :=
    leaf0Val_row (by omega)
  have w1 : leaf0Val eqw query p row ws (.n (2 + 2 * i + 1)) = ofK (row.getD (2 * i + 1) 0) := by
    rw [Nat.add_assoc]
    exact leaf0Val_row (by omega)
  have q0 : leaf0Val eqw query p row ws (.n (66 + 3 * i)) = word 0 1 := by
    rw [leaf0Val_pack (by omega), packV, Nat.mul_mod_right]
    rfl
  have q1 : leaf0Val eqw query p row ws (.n (66 + 3 * i + 1)) =
      word 0 1 * ofK (row.getD (2 * i + 1) 0) := by
    rw [Nat.add_assoc, leaf0Val_pack (by omega), packV, show (3 * i + 1) / 3 = i by omega,
      show (3 * i + 1) % 3 = 1 by omega]
    rfl
  have q2 : leaf0Val eqw query p row ws (.n (66 + 3 * i + 2)) = rowCell row i := by
    rw [Nat.add_assoc, leaf0Val_pack (by omega), packV, show (3 * i + 2) / 3 = i by omega,
      show (3 * i + 2) % 3 = 2 by omega]
    rfl
  simp only [l0PackT, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · show IsInK _ ∧ IsInK _
    rw [w0, w1]
    exact ⟨ofK_isInK _, ofK_isInK _⟩
  · exact q0
  · show _ = _ * _
    rw [q1, q0, w1]
  · show _ = _ + _
    rw [q2, w0, q1, word_y, ofK_add_y_mul_ofK]
    rfl

theorem leaf0Val_padAt {i : ℕ} (hi : i < 7) {x : E}
    (hx : ([padLo, closeHi, 1, 0, 0, 0, 0] : List E).getD i 0 = x) :
    leaf0Val eqw query p row ws (.n (162 + i)) = x :=
  (leaf0Val_pad hi).trans hx

/-- `pcs_leaf0`'s message cells: the row's packed cells, then the padding's two. -/
theorem leaf0Val_msg {m : ℕ} (hm : m < 34) :
    leaf0Val eqw query p row ws (.n (pl0Pk m)) = leafMsg row 32 [padLo, closeHi] m := by
  by_cases h : m < 32
  · rw [pl0Pk, ite_eq_left h, show 68 + 3 * m = 66 + (3 * m + 2) by omega,
      leaf0Val_pack (by omega), packV, show (3 * m + 2) / 3 = m by omega,
      show (3 * m + 2) % 3 = 2 by omega, leafMsg, ite_eq_left h]
    rfl
  · rw [pl0Pk, ite_eq_right h, show 130 + m = 162 + (m - 32) by omega, leaf0Val_pad (by omega),
      leafMsg, ite_eq_right h]
    obtain ⟨j, hj⟩ : ∃ j, m - 32 = j := ⟨_, rfl⟩
    rw [hj]
    have hj2 : j < 2 := by omega
    interval_cases j <;> rfl

/-- The zero/padding run's zeros in `pcs_leaf0`'s frame. -/
theorem leaf0Val_zeros : ∀ i < 4, leaf0Val eqw query p row ws (.n (164 + 1 + i)) = 0 :=
  fun i hi ↦ by
    rw [show 164 + 1 + i = 162 + (3 + i) by omega]
    refine leaf0Val_padAt (by omega) ?_
    interval_cases i <;> rfl

/-- `pcs_leaf0`'s sponge holds at the honest frame. -/
theorem leaf0_sponge :
    ∀ a, Stmt.atom a ∈ spongeT pl0Pk 164 169 4 → a.Holds rd (leaf0Val eqw query p row ws) :=
  sponge_honest (fun m hm ↦ leaf0Val_msg (by omega))
    (leafMsg_limb2 row 32 (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl))
    leaf0Val_zeros (fun o ho ↦ leaf0Val_sp (by omega))

private theorem leaf0_k162 :
    (Atom.const (.n 162) (word 31 0)).Holds rd (leaf0Val eqw query p row ws) :=
  leaf0Val_padAt (i := 0) (by omega) word_padLo.symm

private theorem leaf0_k163 :
    (Atom.const (.n 163) (word 0 (2 ^ 63))).Holds rd (leaf0Val eqw query p row ws) :=
  leaf0Val_padAt (i := 1) (by omega) word_closeHi.symm

private theorem leaf0_k164 :
    (Atom.const (.n 164) (word 1 0)).Holds rd (leaf0Val eqw query p row ws) :=
  leaf0Val_padAt (i := 2) (by omega) word_one.symm

private theorem leaf0_k165 :
    (Atom.const (.n 165) (word 0 0)).Holds rd (leaf0Val eqw query p row ws) :=
  leaf0Val_padAt (i := 3) (by omega) word_zero.symm

private theorem leaf0_k166 :
    (Atom.const (.n 166) (word 0 0)).Holds rd (leaf0Val eqw query p row ws) :=
  leaf0Val_padAt (i := 4) (by omega) word_zero.symm

private theorem leaf0_k167 :
    (Atom.const (.n 167) (word 0 0)).Holds rd (leaf0Val eqw query p row ws) :=
  leaf0Val_padAt (i := 5) (by omega) word_zero.symm

private theorem leaf0_k168 :
    (Atom.const (.n 168) (word 0 0)).Holds rd (leaf0Val eqw query p row ws) :=
  leaf0Val_padAt (i := 6) (by omega) word_zero.symm

/-- The returned value is the address: each side evaluated alone, as the kernel compares the two
if-chains slowly. -/
private theorem leaf0_copy :
    (Atom.copy (.n 440) (.n 439)).Holds rd (leaf0Val eqw query p row ws) := by
  have h1 : leaf0Val eqw query p row ws (.n 440) = p := rfl
  have h2 : leaf0Val eqw query p row ws (.n 439) = p := rfl
  exact h1.trans h2.symm

private theorem leaf0_dot (hws : ws.length = 64) (heqw : WordsAt rd eqw ws) :
    ∀ a, Stmt.atom a ∈ l0DotT 0 248 (.n 0) 2 → a.Holds rd (leaf0Val eqw query p row ws) :=
  dot_honest (eqw := .n 0) (D := 248) (n := 64) (e := fun l ↦ ws.getD l 0)
    (ln := fun l ↦ ofK (row.getD (63 - l) 0)) (fun l hl ↦ heqw l (by omega))
    (fun l hl ↦ leaf0Val_row (j := 63 - l) (by omega)) (fun o ho ↦ leaf0Val_dot (by omega))

/-- **`pcs_leaf0`'s atoms hold at the honest frame**, where the table's words, the query's fold
cell and the returned address do. -/
theorem leaf0A_honest (hws : ws.length = 64) (heqw : WordsAt rd eqw ws)
    (hfold : LoadHolds rd query qFold (leaf0Val eqw query p row ws (.n 438)))
    (hF : (Atom.frameAddr (.n 439) ((List.range 13).map fun c ↦ V.n (235 + c))).Holds rd
      (leaf0Val eqw query p row ws)) :
    ∀ a, Stmt.atom a ∈ pcsLeaf0A → a.Holds rd (leaf0Val eqw query p row ws) := by
  intro a ha
  simp only [pcsLeaf0A, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Stmt.atom.injEq] at ha
  rcases ha with (((((rfl | ha) | rfl | rfl) | ha) | ha) | ha) | rfl | rfl | rfl
  · trivial
  · exact leaf0_packs a ha
  · exact leaf0_k162
  · exact leaf0_k163
  · simp only [oqPadT, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact leaf0_k164
    · exact leaf0_k165
    · exact leaf0_k166
    · exact leaf0_k167
    · exact leaf0_k168
  · exact leaf0_sponge a ha
  · exact leaf0_dot hws heqw a ha
  · exact hfold
  · exact hF
  · exact leaf0_copy

/-- `pcs_leaf0`'s atoms are exact: its one hint is a witness. -/
theorem leaf0A_exact {σ : Val} : ∀ a, Stmt.atom a ∈ pcsLeaf0A → a.Exact rd σ := by
  intro a ha
  simp only [pcsLeaf0A, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Stmt.atom.injEq] at ha
  rcases ha with (((((rfl | ha) | rfl | rfl) | ha) | ha) | ha) | rfl | rfl | rfl
  · trivial
  · obtain ⟨_, hb, ha⟩ := List.mem_flatten.mp ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
    simp only [l0PackT, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> trivial
  · trivial
  · trivial
  · exact oqPadT_exact a ha
  · exact spongeT_exact a ha
  · exact dotT_exact a ha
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

/-- `pcs_leaf1`'s honest value of the number `k`: the arguments, the row's `48` cells, the
padding's cells and the zero/padding run, the sponge, the lanes, the fold's dot product, and the
returned address. -/
def leaf1W (eqw query p : E) (row : List K) (ws : List E) (k : ℕ) : E :=
  if k < 2 then ([eqw, query] : List E).getD k 0
  else if k < 50 then rowCell row (k - 2)
  else if k < 58 then ([padLo, 0, closeHi, 1, 0, 0, 0, 0] : List E).getD (k - 50) 0
  else if k < 181 then spV (leafMsg row 48 [padLo, 0, closeHi]) 6 (k - 58)
  else if k < 341 then splitV row (k - 181)
  else if k < 436 then dotV (fun l ↦ ws.getD l 0) (laneW row) (k - 341)
  else p

/-- **`pcs_leaf1`'s honest frame.** -/
def leaf1Val (eqw query p : E) (row : List K) (ws : List E) : Val :=
  fun v ↦ leaf1W eqw query p row ws v.idx

section Leaf1

variable {eqw query p : E} {row : List K} {ws : List E}

theorem leaf1Val_row {j : ℕ} (hj : j < 48) :
    leaf1Val eqw query p row ws (.n (2 + j)) = rowCell row j := by
  show leaf1W eqw query p row ws (2 + j) = _
  rw [leaf1W, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem leaf1Val_pad {i : ℕ} (hi : i < 8) :
    leaf1Val eqw query p row ws (.n (50 + i)) =
      ([padLo, 0, closeHi, 1, 0, 0, 0, 0] : List E).getD i 0 := by
  show leaf1W eqw query p row ws (50 + i) = _
  rw [leaf1W, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem leaf1Val_sp {o : ℕ} (ho : o < 123) :
    leaf1Val eqw query p row ws (.n (58 + o)) =
      spV (leafMsg row 48 [padLo, 0, closeHi]) 6 o := by
  show leaf1W eqw query p row ws (58 + o) = _
  rw [leaf1W, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem leaf1Val_split {o : ℕ} (ho : o < 160) :
    leaf1Val eqw query p row ws (.n (181 + o)) = splitV row o := by
  show leaf1W eqw query p row ws (181 + o) = _
  rw [leaf1W, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem leaf1Val_dot {o : ℕ} (ho : o < 95) :
    leaf1Val eqw query p row ws (.n (341 + o)) =
      dotV (fun l ↦ ws.getD l 0) (laneW row) o := by
  show leaf1W eqw query p row ws (341 + o) = _
  rw [leaf1W, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

/-- A pair's values at the honest frame. -/
theorem leaf1Val_pair {q r : ℕ} (hq : q < 16) (hr : r < 10) :
    leaf1Val eqw query p row ws (.n (181 + 10 * q + r)) = (splitW row q).getD r 0 := by
  rw [Nat.add_assoc, leaf1Val_split (by omega), splitV, show (10 * q + r) / 10 = q by omega,
    show (10 * q + r) % 10 = r by omega]

/-- A lane's value at the honest frame. -/
theorem leaf1Val_lane {l : ℕ} (hl : l < 32) :
    leaf1Val eqw query p row ws (.n (oqLane 181 l)) = laneW row l := by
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
    leaf1Val eqw query p row ws (.n (50 + i)) = x :=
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
theorem leaf1Val_zeros : ∀ i < 4, leaf1Val eqw query p row ws (.n (53 + 1 + i)) = 0 :=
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

private theorem leaf1_k50 :
    (Atom.const (.n 50) (word 31 0)).Holds rd (leaf1Val eqw query p row ws) :=
  leaf1Val_padAt (i := 0) (by omega) word_padLo.symm

private theorem leaf1_k51 :
    (Atom.const (.n 51) (word 0 0)).Holds rd (leaf1Val eqw query p row ws) :=
  leaf1Val_padAt (i := 1) (by omega) word_zero.symm

private theorem leaf1_k52 :
    (Atom.const (.n 52) (word 0 (2 ^ 63))).Holds rd (leaf1Val eqw query p row ws) :=
  leaf1Val_padAt (i := 2) (by omega) word_closeHi.symm

private theorem leaf1_k53 :
    (Atom.const (.n 53) (word 1 0)).Holds rd (leaf1Val eqw query p row ws) :=
  leaf1Val_padAt (i := 3) (by omega) word_one.symm

private theorem leaf1_k54 :
    (Atom.const (.n 54) (word 0 0)).Holds rd (leaf1Val eqw query p row ws) :=
  leaf1Val_padAt (i := 4) (by omega) word_zero.symm

private theorem leaf1_k55 :
    (Atom.const (.n 55) (word 0 0)).Holds rd (leaf1Val eqw query p row ws) :=
  leaf1Val_padAt (i := 5) (by omega) word_zero.symm

private theorem leaf1_k56 :
    (Atom.const (.n 56) (word 0 0)).Holds rd (leaf1Val eqw query p row ws) :=
  leaf1Val_padAt (i := 6) (by omega) word_zero.symm

private theorem leaf1_k57 :
    (Atom.const (.n 57) (word 0 0)).Holds rd (leaf1Val eqw query p row ws) :=
  leaf1Val_padAt (i := 7) (by omega) word_zero.symm

/-- The returned value is the address: each side evaluated alone, as the kernel compares the two
if-chains slowly. -/
private theorem leaf1_copy :
    (Atom.copy (.n 437) (.n 436)).Holds rd (leaf1Val eqw query p row ws) := by
  have h1 : leaf1Val eqw query p row ws (.n 437) = p := rfl
  have h2 : leaf1Val eqw query p row ws (.n 436) = p := rfl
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
    (hfold : LoadHolds rd query qFold (leaf1Val eqw query p row ws (.n 435)))
    (hF : (Atom.frameAddr (.n 436) ((List.range 13).map fun c ↦ V.n (168 + c))).Holds rd
      (leaf1Val eqw query p row ws)) :
    ∀ a, Stmt.atom a ∈ pcsLeaf1A → a.Holds rd (leaf1Val eqw query p row ws) := by
  intro a ha
  simp only [pcsLeaf1A, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Stmt.atom.injEq] at ha
  rcases ha with (((((rfl | rfl | rfl | rfl) | ha) | ha) | ha) | ha) | rfl | rfl | rfl
  · trivial
  · exact leaf1_k50
  · exact leaf1_k51
  · exact leaf1_k52
  · simp only [oqPadT, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact leaf1_k53
    · exact leaf1_k54
    · exact leaf1_k55
    · exact leaf1_k56
    · exact leaf1_k57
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
def leafAddrV (i : ℕ) : ℕ := if i = 0 then 439 else 436

/-- The number of the fold's value, which the store into the query's fold cell loads. -/
def leafFoldV (i : ℕ) : ℕ := if i = 0 then 438 else 435

/-- The atoms of level `i`'s leaf function. -/
def leafA (i : ℕ) : List Stmt := if i = 0 then pcsLeaf0A else pcsLeaf1A

/-- The values the row's hint writes: `64` words at level `0`, `48` cells later. -/
def leafHintVs (i : ℕ) : List V :=
  (List.range (if i = 0 then 64 else 48)).map fun j ↦ .n (2 + j)

/-- **The honest frame of level `i`'s leaf function**: `eqw`, `query` the arguments, `p` the
returned address, `row` the leaf's words, `ws` the words of the table at `eqw`. -/
def leafVal (i : ℕ) (eqw query p : E) (row : List K) (ws : List E) : Val :=
  if i = 0 then leaf0Val eqw query p row ws else leaf1Val eqw query p row ws

/-- The fold the honest frame holds: the dot product of the row's lanes with `ws`. -/
def leafFoldW (i : ℕ) (row : List K) (ws : List E) : E :=
  leafVal i 0 0 0 row ws (.n (leafFoldV i))

/-- The thirteen cells of the last state the honest frame holds. -/
def leafRunW (i : ℕ) (row : List K) : List E :=
  (List.range 13).map fun c ↦ leafVal i 0 0 0 row [] (.n (leafOut i + c))

section Leaf

variable {i : ℕ} {eqw query p : E} {row : List K} {ws : List E}

theorem leafVal_succ (i : ℕ) :
    leafVal (i + 1) eqw query p row ws = leaf1Val eqw query p row ws := by
  rw [leafVal, ite_eq_right (Nat.succ_ne_zero i)]

theorem leafFoldV_succ (i : ℕ) : leafFoldV (i + 1) = 435 := by
  rw [leafFoldV, ite_eq_right (Nat.succ_ne_zero i)]

theorem leafAddrV_succ (i : ℕ) : leafAddrV (i + 1) = 436 := by
  rw [leafAddrV, ite_eq_right (Nat.succ_ne_zero i)]

theorem leafOut_succ (i : ℕ) : leafOut (i + 1) = 168 := by
  rw [leafOut, ite_eq_right (Nat.succ_ne_zero i)]

theorem leafA_succ (i : ℕ) : leafA (i + 1) = pcsLeaf1A := by
  rw [leafA, ite_eq_right (Nat.succ_ne_zero i)]

theorem leafVal_eqw : leafVal i eqw query p row ws (.n 0) = eqw := by
  rcases i with _ | i <;> rfl

theorem leafVal_query : leafVal i eqw query p row ws (.n 1) = query := by
  rcases i with _ | i <;> rfl

theorem leafVal_addr : leafVal i eqw query p row ws (.n (leafAddrV i)) = p := by
  rcases i with _ | i <;> rfl

theorem leafVal_ret : leafVal i eqw query p row ws (.n (leafAddrV i + 1)) = p := by
  rcases i with _ | i <;> rfl

/-- The fold in `pcs_leaf0`'s honest frame: the dot product's last sum. -/
theorem leafFoldW_zero (row : List K) (ws : List E) :
    leafFoldW 0 row ws =
      dotAccW (fun l ↦ ws.getD l 0) (fun l ↦ ofK (row.getD (63 - l) 0)) 63 :=
  (leaf0Val_dot (eqw := 0) (query := 0) (p := 0) (row := row) (ws := ws) (o := 190)
    (by omega)).trans (dotV_acc _ _ 63)

/-- The fold in `pcs_leaf1`'s honest frame: the dot product's last sum. -/
theorem leafFoldW_succ (i : ℕ) (row : List K) (ws : List E) :
    leafFoldW (i + 1) row ws = dotAccW (fun l ↦ ws.getD l 0) (laneW row) 31 := by
  rw [leafFoldW, leafVal_succ, leafFoldV_succ]
  exact (leaf1Val_dot (eqw := 0) (query := 0) (p := 0) (row := row) (ws := ws) (o := 94)
    (by omega)).trans (dotV_acc _ _ 31)

theorem leafVal_fold : leafVal i eqw query p row ws (.n (leafFoldV i)) = leafFoldW i row ws := by
  rcases i with _ | i
  · exact (leaf0Val_dot (eqw := eqw) (query := query) (p := p) (row := row) (ws := ws)
      (o := 190) (by omega)).trans (leaf0Val_dot (eqw := 0) (query := 0) (p := 0) (row := row)
      (ws := ws) (o := 190) (by omega)).symm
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
      show leaf0Val eqw query p row ws (.n (235 + c)) = _
      rw [show 235 + c = 169 + (66 + c) by omega]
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
    (leafHintVs i).map (leafVal i eqw query p row ws) =
      LeanVM.Guest.Prover.leafCells (decide (i = 0)) row := by
  rcases i with _ | i
  · have h64 : row.length = 64 := hrow
    show ((List.range 64).map fun j ↦ V.n (2 + j)).map (leaf0Val eqw query p row ws) =
      row.map ofK
    refine List.ext_getElem (by simp [h64]) fun j h1 h2 ↦ ?_
    have hj : j < 64 := by simpa using h1
    simp only [List.getElem_map, List.getElem_range]
    rw [leaf0Val_row hj, List.getD_eq_getElem _ _ (by omega)]
  · have h96 : row.length = 96 := hrow
    have e : LeanVM.Guest.Prover.leafCells (decide (i + 1 = 0)) row =
        (List.range 48).map (rowCell row) := by
      show (List.range (row.length / 2)).map (rowCell row) = _
      rw [h96]
    rw [e]
    show ((List.range 48).map fun j ↦ V.n (2 + j)).map (leaf1Val eqw query p row ws) = _
    rw [List.map_map]
    exact List.map_congr_left fun j hj ↦ leaf1Val_row (List.mem_range.mp hj)

/-- **Every atom of the body holds at the honest frame**, where the table's words at `eqw`, the
fold in the query's fold cell and the returned address do. -/
theorem leafA_honest (_hrow : row.length = rowLen (levelBase i) (levelFolds i))
    (hws : ws.length = 2 ^ levelFolds i) (heqw : WordsAt rd eqw ws)
    (hfold : LoadHolds rd query qFold (leafFoldW i row ws))
    (hF : (Atom.frameAddr (.n (leafAddrV i))
      ((List.range 13).map fun c ↦ V.n (leafOut i + c))).Holds rd
        (leafVal i eqw query p row ws)) :
    ∀ a, Stmt.atom a ∈ leafA i → a.Holds rd (leafVal i eqw query p row ws) := by
  rw [← leafVal_fold (eqw := eqw) (query := query) (p := p)] at hfold
  rcases i with _ | i
  · exact leaf0A_honest hws heqw hfold hF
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

private theorem pad2_bytes : cellsBytes [padLo, closeHi] =
    ((0x1F : UInt64) :: (List.replicate 2 0 ++ [0x8000000000000000])).flatMap wordBytes := by
  decide

private theorem pad3_bytes : cellsBytes [padLo, 0, closeHi] =
    ((0x1F : UInt64) :: (List.replicate 4 0 ++ [0x8000000000000000])).flatMap wordBytes := by
  decide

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
      refine congrArg₂ (· ++ ·) (List.map_congr_left fun m hm ↦ ?_) rfl
      have hm := List.mem_range.mp hm
      rw [leaf0Val_msg (by omega), leafMsg, ite_eq_left hm]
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

/-- **The honest frame's fold over the eq table of the level's challenges is the row's fold.** -/
theorem leafFoldW_eqw (hrow : row.length = rowLen (levelBase i) (levelFolds i)) {alphas : List E}
    (hal : alphas.length = levelFolds i) :
    leafFoldW i row ((List.range (2 ^ levelFolds i)).map fun l ↦ (eqKernel alphas).getD l 0) =
      foldRow (lanesOf (levelBase i) row) alphas := by
  obtain ⟨ws', hw'⟩ : ∃ ws' : List E,
      ws' = (List.range (2 ^ levelFolds i)).map fun l ↦ (eqKernel alphas).getD l 0 := ⟨_, rfl⟩
  have hws : ∀ l < 2 ^ levelFolds i, ws'.getD l 0 = (eqKernel alphas).getD l 0 := fun l hl ↦ by
    rw [hw', List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl]
    rfl
  rw [← hw']
  rcases i with _ | i
  · have h64 : row.length = 64 := hrow
    have hal6 : alphas.length = 6 := hal
    have hlen : (lanesOf 1 row).length = 2 ^ alphas.length := by
      rw [hal6]
      show (row.reverse.map ofK).length = 64
      rw [List.length_map, List.length_reverse, h64]
    have hlane : ∀ l < 64, (lanesOf 1 row).getD l 0 = ofK (row.getD (63 - l) 0) := fun l hl ↦ by
      show (row.reverse.map ofK).getD l 0 = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_reverse (by omega), h64,
        show 64 - 1 - l = 63 - l by omega, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]
      rfl
    refine (leafFoldW_zero row ws').trans ((dotAccW_eq_sum _ _ (n := 64) (by omega)).trans ?_)
    rw [show foldRow (lanesOf (levelBase 0) row) alphas = foldRow (lanesOf 1 row) alphas from rfl,
      foldRow_eq_sum _ _ hlen, hal6, show (2 : ℕ) ^ 6 = 64 from rfl]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl := Finset.mem_range.mp hl
    show ws'.getD l 0 * ofK (row.getD (63 - l) 0) = _
    rw [hws l hl, hlane l hl]
  · have h96 : row.length = 96 := hrow
    have hal5 : alphas.length = 5 := hal
    have hlen : (lanesOf 0 row).length = 2 ^ alphas.length := by
      rw [hal5]
      show (extRow row).length = 32
      rw [length_extRow, h96]
    have hlane : ∀ l < 32, (lanesOf 0 row).getD l 0 = laneW row l := fun l hl ↦ by
      show (extRow row).getD l 0 = _
      rw [getD_extRow row l (by omega), laneW_eq]
    refine (leafFoldW_succ i row ws').trans ((dotAccW_eq_sum _ _ (n := 32) (by omega)).trans ?_)
    rw [show foldRow (lanesOf (levelBase (i + 1)) row) alphas = foldRow (lanesOf 0 row) alphas
        from rfl,
      foldRow_eq_sum _ _ hlen, hal5, show (2 : ℕ) ^ 5 = 32 from rfl]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl := Finset.mem_range.mp hl
    show ws'.getD l 0 * laneW row l = _
    rw [hws l hl, hlane l hl]

/-- **The leaf function of level `i` has the call `[eqw, query] ↦ [p]`**: for a row and the words
of the table at `eqw`, where the frame's fold is in the query's fold cell and the frame's last
state is read behind `p`. -/
theorem pcs_leaf_rel (i : ℕ) (hrow : row.length = rowLen (levelBase i) (levelFolds i))
    (hws : ws.length = 2 ^ levelFolds i) (heqw : WordsAt rd eqw ws)
    (hfold : LoadHolds rd query qFold (leafFoldW i row ws))
    (hF : (Atom.frameAddr (.n (leafAddrV i))
      ((List.range 13).map fun c ↦ V.n (leafOut i + c))).Holds rd
        (leafVal i eqw query p row ws)) :
    coreProgram.Rel rd (leafFn i) [eqw, query] [p] := by
  have hA := leafA_honest hrow hws heqw hfold hF
  rcases i with _ | i
  · obtain ⟨f, hf, hp, hb⟩ := pcs_leaf_fn (i := 0) (by decide)
    refine (rel_iff_sem (show coreProgram.find? (leafFn 0) = some f from hf) _ _).mpr
      ⟨leafVal 0 eqw query p row ws, ?_, ?_⟩
    · rw [hp]
      rfl
    · rw [hb]
      show Stmt.HoldsList _ rd _ (pcsLeaf0A ⧺ [.ret [.n 440]]) False _
      rw [holdsList_append, holdsList_atoms pcsLeaf0A_atoms]
      exact ⟨hA, rfl⟩
  · obtain ⟨f, hf, hp, hb⟩ := pcs_leaf_fn (i := 1) (by decide)
    refine (rel_iff_sem (show coreProgram.find? (leafFn (i + 1)) = some f from hf) _ _).mpr
      ⟨leafVal (i + 1) eqw query p row ws, ?_, ?_⟩
    · rw [hp]
      rfl
    · rw [hb]
      show Stmt.HoldsList _ rd _ (pcsLeaf1A ⧺ [.ret [.n 437]]) False _
      rw [holdsList_append, holdsList_atoms pcsLeaf1A_atoms]
      exact ⟨hA, rfl⟩

end Leaf

end
end LeanVM.Guest.B1.Pcs
