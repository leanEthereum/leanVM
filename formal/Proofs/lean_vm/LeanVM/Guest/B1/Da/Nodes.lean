/-
  LeanVM.Guest.B1.Da.Nodes

  The mathematics of LeanDA's trees of SHAKE256-320 as `da_verify` holds them: the trees as the
  specification's, their cells in memory, the padding blob's root and the commitment's last block.
-/

module

public import Common.LeanDa.WithHash
public import LeanVM.Guest.B1.Da.Tree
public import LeanVM.Guest.B1.Da.PadRoot
import Common.LeanDa.Commitment
import Common.LeanDa.WithHashBridge
public import LeanVM.Core.Value.Tower
import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import Mathlib.Tactic.IntervalCases

/-!
# LeanDA's trees and commitment

* `mRoot_congr`: trees agreeing on their leaves have one root (`Tree` has `mRoot`);
* `daPadRoot`: the root of the zero codeword's tree, whose cells are `DA_PAD_BLOB_0/1/2`
  (`paddingBlobRoot_eq_daPadRoot`, `daPadRoot_cells`), its levels checked by `decide +kernel`
  (`PadRoot.lean`);
* `countBlock`: the one state the commitment's hash permutes, `countCells` the cells
  `da_verify` hashes (`stateOfCells_countCells`, `shake_count`).
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open _root_.LeanPcs (Digest320 digestBytes)

@[expose] public section

/-! ## Trees -/

/-- Trees agreeing on their leaves have one root. -/
theorem mRoot_congr : ∀ (d : ℕ) {g g' : ℕ → Digest320}, (∀ i < 2 ^ d, g i = g' i) → mRoot d g = mRoot d g'
  | 0, g, g', h => h 0 (by norm_num)
  | d + 1, g, g', h => by
    simp only [mRoot]
    exact mRoot_congr d fun i hi => by
      simp only [upD]
      rw [h (2 * i) (by rw [pow_succ]; omega), h (2 * i + 1) (by rw [pow_succ]; omega)]

/-! ## The padding blob's root -/

/-- **The cells of the padding blob's root** are `DA_PAD_BLOB_0/1/2`. -/
theorem daPadRoot_cells : digestOdd daPadRoot =
    [eOfNat192 (guest_const% DA_PAD_BLOB_0), eOfNat192 (guest_const% DA_PAD_BLOB_1),
      eOfNat192 (guest_const% DA_PAD_BLOB_2)] := by
  simp only [digestOdd, daPadRoot, daPadLevel, eOfNat192]
  rfl

theorem daPadLevel_succ : ∀ k < 7, nodeOf (daPadLevel k) (daPadLevel k) = daPadLevel (k + 1) :=
  fun k hk => (nodeOf_eq _ _).trans (daPadLevel_pair k hk)

private theorem flatMap_replicate {α β : Type} (f : α → List β) (a : α) (b : β) (m : ℕ)
    (h : f a = List.replicate m b) : ∀ n, (List.replicate n a).flatMap f = List.replicate (n * m) b
  | 0 => by simp
  | n + 1 => by
    rw [List.replicate_succ, List.flatMap_cons, flatMap_replicate f a b m h n, h, Nat.succ_mul, Nat.add_comm,
      List.replicate_add]

/-- The tree over `2^k` copies of the zero cell's digest. -/
theorem mRoot_pad : ∀ k ≤ 7, ∀ l, k + l = 7 →
    mRoot k (fun _ => daPadLevel l) = daPadRoot := by
  intro k
  induction k with
  | zero =>
    intro _ l hl
    obtain rfl : l = 7 := by omega
    rfl
  | succ k ih =>
    intro hk l hl
    rw [mRoot, show upD (fun _ => daPadLevel l) = fun _ => daPadLevel (l + 1) from
      funext fun _ => daPadLevel_succ l (by omega)]
    exact ih (by omega) (l + 1) (by omega)

/-- **The specification's padding blob root** is `daPadRoot`. -/
theorem paddingBlobRoot_eq_daPadRoot :
    LeanDa.paddingBlobRootWithHash (LeanDa.hashOver keccakF1600) = daPadRoot.toRootBytes := by
  have hsym : LeanDa.Symbol.toBytes 0 = List.replicate 16 0 := by decide +kernel
  have hz : (List.replicate LeanDa.cellSymbols (0 : LeanDa.Symbol)).flatMap LeanDa.Symbol.toBytes =
      List.replicate 2048 0 := flatMap_replicate _ _ _ _ hsym _
  have hc : LeanDa.paddingCellWithHash (LeanDa.hashOver keccakF1600) =
      (daPadLevel 0).toRootBytes := by
    rw [LeanDa.paddingCellWithHash, hz, ← daPadLevel_zero]
    rfl
  have hrep : List.replicate LeanDa.cellsPerRow
      (LeanDa.paddingCellWithHash (LeanDa.hashOver keccakF1600)) =
      (List.range (2 ^ 7)).map fun _ => (daPadLevel 0).toRootBytes := by
    rw [hc, List.map_const', List.length_range]
    rfl
  rw [LeanDa.paddingBlobRootWithHash, hrep, LeanDa.treeRoot_map_range,
    ← mRoot_pad 7 le_rfl 0 rfl, toBytes_mRoot]
  rfl

/-! ## The commitment's last block -/

/-- The state the commitment's hash permutes: the tree root's five lanes, the count's four,
`0x1F`, and `0x80` in the top byte of the rate's last lane. -/
def countBlock (t : Digest320) (n : ℕ) : KeccakState :=
  #v[t[0], t[1], t[2], t[3], t[4], n.toUInt64, 0, 0, 0, 0x1F, 0, 0, 0, 0, 0, 0,
    0x8000000000000000, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The cells `da_verify` hashes last, in the odd layout, the tree root `t` and the count `n`. -/
def countCells (t : Digest320) (n : ℕ) : List E :=
  digestOdd t ++ [word n 0, 0, LeanPcs.padLo, 0, 0, LeanPcs.closeHi, 0, 0, 0, 0, 0, 0, 0, 0]

theorem stateOfCells_countCells (t : Digest320) (n : ℕ) :
    stateOfCells (cells13 (countCells t n)) true = countBlock t n := by
  refine Vector.ext fun i hi => ?_
  have h := lane_stateOfCells_nat (cells13 (countCells t n)) true i hi
  have hlane : ∀ S : KeccakState, Keccak.lane S i = S[i] := fun S => by
    simp [Keccak.lane, Array.getD, hi]
  rw [← hlane, h, ← hlane]
  interval_cases i <;> rfl

theorem countBytes_words : ∀ n ≤ LeanDa.maxRows,
    LeanDa.countBytes n = [n.toUInt64, 0, 0, 0].flatMap wordBytes := by
  decide +kernel

/-- **The commitment's hash is one permutation**, of `countBlock`. -/
theorem shake_count (t : Digest320) {n : ℕ} (hn : n ≤ LeanDa.maxRows) :
    LeanDa.shakeOver keccakF1600 (digestBytes t ++ LeanDa.countBytes n) =
      LeanPcs.digest320Of (keccakF1600 (countBlock t n)) := by
  have hb : digestBytes t ++ LeanDa.countBytes n =
      (t.toList ++ [n.toUInt64, 0, 0, 0]).flatMap wordBytes := by
    rw [List.flatMap_append, countBytes_words n hn]
    rfl
  have hl : (t.toList ++ [n.toUInt64, 0, 0, 0]).length = 9 := by simp
  change Id.run (LeanPcs.shake256_320With (M := Id) (fun s => pure (keccakF1600 s)) _) = _
  rw [hb, LeanPcs.shake256_320With_words (M := Id) _ _ (by rw [hl]; decide), hl,
    show 9 / 17 + 1 = 1 from rfl]
  have hs : (Vector.ofFn fun i : Fin 25 => if i.val < 17 then
      Keccak.lane (Vector.replicate 25 0) i ^^^
        (LeanPcs.shakePadLanes (t.toList ++ [n.toUInt64, 0, 0, 0])).getD i 0
      else Keccak.lane (Vector.replicate 25 0) i) = countBlock t n := by
    obtain ⟨⟨l⟩, h5⟩ := t
    match l, h5 with
    | [_, _, _, _, _], _ =>
      refine Vector.ext fun i hi => ?_
      interval_cases i <;> simp [LeanPcs.shakePadLanes, countBlock, Keccak.lane, Array.getD]
  simp only [absorbLanesWith, absorbLanesBlockWith, bind_pure, hs]
  rfl

end
end LeanVM.Guest.B1.Da
