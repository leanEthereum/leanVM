/-
  LeanVM.Guest.B1.Sig.Place

  The 18-byte values the signature schemes hash, as the guest holds them: a `KECCAK` window's two
  cells, a place-mode `KECCAK`'s, and a window of a one-block hash, as numbers.
-/

module

public import LeanVM.Guest.B1.Sig.Bytes
public import LeanVM.Guest.Value.KeccakSponge
import LeanVM.Guest.Value.KeccakLayout
import LeanVM.Semantics.KeccakCells

/-!
# Windows and placed values

Both schemes hash 18-byte values (`valueOf`: a cell's 16 bytes, then the low two of a second
cell). A `KECCAK` in window mode `k` writes two cells holding the first 18 bytes of its output from
byte `2k` on (`windowCells`, `Statement/LeanIsa.lean`), and in place mode the first 18 bytes of the
state its input cells hold (`keccak_place`, `lean_ethereum.py`). As numbers:

* `windowCells_zero`, `windowCells_one`, `cellNat_windowCells0`, `cellNat_windowCells1`: the window's
  two cells are the value `windowValue S` shifted by `16 k` bits, split at bit `128`;
* `windowValue_stateOfCells`: in place mode the value is that of the first two input cells
  (`valueOf`), whatever the second's high bytes;
* `windowValue_eq_cellsOfState`: the first 18 bytes of a state are the value of its first two output
  cells;
* `windowValue_one`: a window of a one-block Keccak-256 (`keccak_one`'s hypotheses) is the
  hash's truncation to 18 bytes, `truncateHash (keccakBits msg)`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Guest LeanVM.Guest.Value LeanVM.Guest.Value.Keccak

@[expose] public section

/-! ## A window's cells -/

/-- The first cell of window `k`: the value shifted by `16 k` bits, its low 128. -/
theorem cellNat_windowCells0 (k : Fin 8) (S : KeccakState) :
    cellNat (windowCells k S 0) = windowValue S * 2 ^ (16 * k.val) % 2 ^ 128 := by
  generalize hX : windowValue S * 2 ^ (16 * k.val) = X
  simp only [windowCells, show ((0 : Fin 13).val < 2) from by decide, ite_true, cellNat,
    ofLimbs_limb0, ofLimbs_limb1, kToNat_ofBits, hX]
  simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add, pow_zero, Nat.div_one, Nat.mul_one]
  rw [show (2 : ℕ) ^ 128 = 2 ^ 64 * 2 ^ 64 by norm_num, Nat.mod_mul]

/-- The second cell of window `k`: the value shifted by `16 k` bits, its bits `128` to `255`. -/
theorem cellNat_windowCells1 (k : Fin 8) (S : KeccakState) :
    cellNat (windowCells k S 1) = windowValue S * 2 ^ (16 * k.val) / 2 ^ 128 % 2 ^ 128 := by
  generalize hX : windowValue S * 2 ^ (16 * k.val) = X
  simp only [windowCells, show ((1 : Fin 13).val < 2) from by decide, ite_true, cellNat,
    ofLimbs_limb0, ofLimbs_limb1, kToNat_ofBits, hX]
  simp only [Fin.val_one]
  rw [show 64 * (2 * 1) = 128 from rfl, show 64 * (2 * 1 + 1) = 128 + 64 from rfl, pow_add,
    ← Nat.div_div_eq_div_mul, show (2 : ℕ) ^ 128 = 2 ^ 64 * 2 ^ 64 by norm_num, Nat.mod_mul]

/-- **A window's first cell is the shifted value's number** (`eOfNat128`, which adds by `xor`,
`eOfNat128_xor`, so windows of disjoint bytes add into one cell). -/
theorem windowCells_zero (k : Fin 8) (S : KeccakState) :
    windowCells k S 0 = eOfNat128 (windowValue S * 2 ^ (16 * k.val)) := by
  simp [windowCells, eOfNat128]

/-- **A window's second cell is the shifted value's bits from `128` on.** -/
theorem windowCells_one (k : Fin 8) (S : KeccakState) :
    windowCells k S 1 = eOfNat128 (windowValue S * 2 ^ (16 * k.val) / 2 ^ 128) := by
  simp only [windowCells, eOfNat128, Fin.val_one, Nat.div_div_eq_div_mul]
  norm_num

/-! ## The value a state's first 18 bytes are -/

/-- Lanes `0`, `1` and the low two bytes of lane `2`, as `cellNat` reads cells. -/
private theorem windowValue_lanes (S : KeccakState) :
    windowValue S = (Keccak.lane S 0).toNat + 2 ^ 64 * (Keccak.lane S 1).toNat +
      2 ^ 128 * ((Keccak.lane S 2).toNat % 2 ^ 16) := rfl

/-- **Place mode**: the first 18 bytes of the state thirteen cells hold in the even layout are the
value of the first two cells. -/
theorem windowValue_stateOfCells (I : Fin 13 → E) :
    windowValue (stateOfCells I false) = (valueOf (I 0) (I 1)).toNat := by
  have l0 : (Keccak.lane (stateOfCells I false) 0).toNat = kToNat ((I 0).limb 0) := by
    exact congrArg UInt64.toNat (lane_stateOfCells I false 0)
  have l1 : (Keccak.lane (stateOfCells I false) 1).toNat = kToNat ((I 0).limb 1) := by
    exact congrArg UInt64.toNat (lane_stateOfCells I false 1)
  have l2 : (Keccak.lane (stateOfCells I false) 2).toNat = kToNat ((I 1).limb 0) := by
    exact congrArg UInt64.toNat (lane_stateOfCells I false 2)
  rw [windowValue_lanes, toNat_valueOf, l0, l1, l2]
  simp only [cellNat]
  generalize kToNat ((I 1).limb 1) = d
  rw [show 2 ^ 64 * d = 2 ^ 16 * (2 ^ 48 * d) by ring, Nat.add_mul_mod_self_left]

/-- **The first 18 bytes of a state are the value of its first two output cells** (even layout). -/
theorem windowValue_eq_cellsOfState (S : KeccakState) :
    windowValue S = (valueOf (cellsOfState S false 0) (cellsOfState S false 1)).toNat := by
  rw [← windowValue_stateOfCells]
  have h : stateOfCells (cellsOfState S false) false = S := by
    rw [cellsOfState_eq_laneCells, stateOfCells_laneCells, laneState_stateLanes]
  rw [h]

/-- **A window of a one-block Keccak-256 is the hash's truncation**: a `KECCAK` from the zero state
of one padded block in the even layout (`keccak_one`'s hypotheses on its input cells `I`) leaves a
state whose first 18 bytes are `truncateHash (keccakBits msg)`, `msg` the message's bytes. -/
theorem windowValue_one {cells : List E} {len : ℕ} {I : Fin 13 → E}
    (hlen : len ≤ 16 * cells.length) (hlt : len < rate)
    (hz : ∀ j, len ≤ j → (cellsBytes cells).getD j 0 = 0)
    (hrate : ∀ c : Fin 13, c.val < 9 → I c = (padCells cells len).getD c 0)
    (hcap : ∀ c : Fin 13, 9 ≤ c.val → I c = 0) :
    windowValue (keccakF1600 (stateOfCells I false)) =
      (HashSig.truncateHash (Node.keccakBits ((cellsBytes cells).take len))).toNat := by
  have hK : KeccakCellsRelation I (cellsOfState (keccakF1600 (stateOfCells I false)) false)
      (.cells false false .all) := fun _ _ ↦ rfl
  obtain ⟨-, h⟩ := keccak_one hlen hlt hz hrate hcap hK
  rw [windowValue_eq_cellsOfState, truncateHash_keccakBits, ← h]
  rfl

end
end LeanVM.Guest.B1.Sig
