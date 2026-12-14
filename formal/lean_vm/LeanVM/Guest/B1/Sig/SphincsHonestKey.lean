/-
  LeanVM.Guest.B1.Sig.SphincsHonestKey

  The FORS key's stream and rows at the honest words: the roots' places in the stream, the three
  blocks of its hash.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonestFors
import LeanVM.Guest.Value.KeccakSponge
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The FORS key's stream

The FORS key hashes `P ‖ ADRS ‖ roots` (`shKeyInput`, `382` bytes) in three blocks of its padded
message `keyQ`. Its stream is hinted from cell `5` (bytes `80` on), each cell the stream's bytes
(the first `82` zero, then the roots from the third), its last cell (`23`) from the edges and the
padding's `0x01`. So every byte of the stream from `82` is the padded message's (`grid_byte`), the
roots sit where `chain_end` writes them (`rootsPlaced`) and the blocks' cells are the padded
message's bytes in their layouts.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref LeanVM.Guest.Value
  LeanVM.Guest.Value.Keccak

@[expose] public section

section Key

variable {pk : Sphincs.PublicKey} {m : HashSig.Message} {σ : Sphincs.Signature} {rd : Reader} {bb p : E}

theorem length_shKeyInput : (shKeyInput pk m σ).length = 382 := by
  simp only [shKeyInput, List.length_append, length_shP, length_shRoots, HashSig.address,
    length_bigEndian']

/-- The key's padded message. -/
def keyQ (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature) : List UInt8 :=
  padBytes (shKeyInput pk m σ)

theorem keyQ_eq : keyQ pk m σ = shKeyInput pk m σ ++ (1 :: List.replicate 24 0 ++ [128]) := by
  have hl := length_shKeyInput (pk := pk) (m := m) (σ := σ)
  have e : ((shKeyInput pk m σ).drop 272).length = 110 := by simp [hl]
  unfold keyQ padBytes
  rw [hl, show 382 / rate = 2 from rfl, show rate * 2 = 272 from rfl, padBlock_short (by rw [e]; omega), e]
  simp only [List.append_assoc, List.cons_append]
  rw [← List.append_assoc, List.take_append_drop]

theorem length_keyQ : (keyQ pk m σ).length = 408 := by
  rw [keyQ_eq]; simp [length_shKeyInput]

/-- The stream's input: zeros, then the roots from the third. -/
def keyInp (pk : Sphincs.PublicKey) (m : HashSig.Message) (σ : Sphincs.Signature) : List UInt8 :=
  List.replicate 82 0 ++ (shRoots pk m σ).drop 40

theorem length_keyInp : (keyInp pk m σ).length = 382 := by
  simp [keyInp, length_shRoots]

theorem getD_drop' (l : List UInt8) (n k : ℕ) : (l.drop n).getD k 0 = l.getD (n + k) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- **From byte `82` the stream's input is the message's.** -/
theorem keyInp_getD {j : ℕ} (h1 : 82 ≤ j) (h2 : j < 382) :
    (keyInp pk m σ).getD j 0 = (shKeyInput pk m σ).getD j 0 := by
  have hP := length_shP (pk := pk)
  unfold keyInp shKeyInput
  have hl : (shP pk ++ HashSig.address 0 (shTree pk m σ) Sphincs.AddressType.forsRoots (shLeaf pk m σ)).length =
      42 := by simp [hP, HashSig.address]
  rw [getD_append_right' (by simp; omega), getD_drop', getD_append_right' (by omega)]
  simp only [List.length_replicate, hl]
  congr 1
  omega

theorem keyQ_getD_lt {j : ℕ} (h : j < 382) : (keyQ pk m σ).getD j 0 = (shKeyInput pk m σ).getD j 0 := by
  rw [keyQ_eq, getD_append_left' (by rw [length_shKeyInput]; exact h)]

theorem keyQ_getD_382 : (keyQ pk m σ).getD 382 0 = 1 := by
  rw [keyQ_eq, getD_append_right' (by rw [length_shKeyInput])]
  simp [length_shKeyInput]

theorem keyQ_getD_pad {j : ℕ} (h1 : 383 ≤ j) (h2 : j < 407) : (keyQ pk m σ).getD j 0 = 0 := by
  rw [keyQ_eq, getD_append_right' (by rw [length_shKeyInput]; omega), length_shKeyInput]
  obtain ⟨i, hi⟩ : ∃ i, j - 382 = i + 1 := ⟨j - 383, by omega⟩
  rw [hi, List.cons_append, List.getD_cons_succ, getD_append_left' (by simp; omega),
    List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

theorem keyQ_getD_407 : (keyQ pk m σ).getD 407 0 = 128 := by
  rw [keyQ_eq, getD_append_right' (by rw [length_shKeyInput]; omega), length_shKeyInput]
  rfl

theorem keyQ_getD_late {j : ℕ} (h : 408 ≤ j) : (keyQ pk m σ).getD j 0 = 0 :=
  getD_of_length_le (by rw [length_keyQ]; exact h)

/-! ## The stream's cells -/

theorem spRootsLast_eq : spRootsLast = 23 := rfl
theorem gridStart_eq : gridStart = 5 := rfl

/-- **A hinted grid cell** holds the stream's bytes `16 (5 + k)` on. -/
theorem rho_rgTm_hint {k : ℕ} (hk : k < 18) :
    (spRgTm k : Tm SphName).eval (sphHonest pk m σ rd bb p) =
      Prover.cellOfBytes ((keyInp pk m σ).drop (16 * (5 + k))) := by
  have hne : k ≠ spRootsLast - gridStart := by rw [spRootsLast_eq, gridStart_eq]; omega
  simp only [spRgTm, hne, ↓reduceIte, Tm.eval]
  show ((Prover.keyStream (shRoots pk m σ)).1).getD k 0 = _
  simp only [Prover.keyStream, length_shRoots, Prover.grid0, keyInp]
  have hlt : k < (42 + 340 - 1) / 16 - 5 := by norm_num; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' hlt]
  simp

/-- **The stream's last cell** holds the edges and the padding's `0x01`. -/
theorem rho_rgTm_edge : (spRgTm 18 : Tm SphName).eval (sphHonest pk m σ rd bb p) =
    eOfNat192 (leNat (edgeLo (shRoots pk m σ)) + 2 ^ 64 * (leNat (edgeHi (shRoots pk m σ)) + 2 ^ 48)) := by
  have h : (18 : ℕ) = spRootsLast - gridStart := by rw [spRootsLast_eq, gridStart_eq]
  have e1 := leNat_edgeHi_roots (pk := pk) (m := m) (σ := σ)
  have e0 : leNat (edgeLo (shRoots pk m σ)) < 2 ^ 64 := by
    have := leNat_lt (edgeLo (shRoots pk m σ))
    rwa [length_edgeLo_roots, show (256 : ℕ) ^ 8 = 2 ^ 64 by norm_num] at this
  simp only [spRgTm, ← h, ↓reduceIte]
  show shEdgeE pk m σ 0 + yW * (shEdgeE pk m σ 1 + word (2 ^ 48) 0) = _
  rw [shEdge0_roots, shEdge1_roots, word_eq0 e0, word_eq0 (by omega), word_eq0 (show 2 ^ 48 < 2 ^ 64 by norm_num),
    ← eOfNat192_xor, xor_pow e1, yW_eq, y_mul_eOfNat192 (by omega), ← eOfNat192_xor,
    xor_lt_mul e0]

/-- **The last cell's bytes**: the edges' bytes, the padding's `0x01`, a zero. -/
theorem cellBytes_rgTm_edge : cellBytes ((spRgTm 18 : Tm SphName).eval (sphHonest pk m σ rd bb p)) =
    edgeLo (shRoots pk m σ) ++ (edgeHi (shRoots pk m σ) ++ [1, 0]) := by
  have e1 := leNat_edgeHi_roots (pk := pk) (m := m) (σ := σ)
  have e0 : leNat (edgeLo (shRoots pk m σ)) < 2 ^ 64 := by
    have := leNat_lt (edgeLo (shRoots pk m σ))
    rwa [length_edgeLo_roots, show (256 : ℕ) ^ 8 = 2 ^ 64 by norm_num] at this
  rw [rho_rgTm_edge, cellBytes_eOfNat192 (by omega)]
  have hN : leNat (edgeLo (shRoots pk m σ)) + 2 ^ 64 * (leNat (edgeHi (shRoots pk m σ)) + 2 ^ 48) < 2 ^ 128 := by
    omega
  have a := leBytes_append (leNat (edgeLo (shRoots pk m σ)) + 2 ^ 64 * (leNat (edgeHi (shRoots pk m σ)) + 2 ^ 48)) 8 8
  rw [show 8 + 8 = 16 from rfl] at a
  rw [← a, pow256, show 8 * 8 = 64 from rfl]
  have b0 : (leNat (edgeLo (shRoots pk m σ)) + 2 ^ 64 * (leNat (edgeHi (shRoots pk m σ)) + 2 ^ 48)) / 2 ^ 64 =
      leNat (edgeHi (shRoots pk m σ)) + 2 ^ 48 := by omega
  rw [b0]
  have b1 : leBytes (leNat (edgeLo (shRoots pk m σ)) + 2 ^ 64 * (leNat (edgeHi (shRoots pk m σ)) + 2 ^ 48)) 8 =
      edgeLo (shRoots pk m σ) := by
    rw [← leBytes_mod _ 8, pow256, show 8 * 8 = 64 from rfl, show leNat (edgeLo (shRoots pk m σ)) +
      2 ^ 64 * (leNat (edgeHi (shRoots pk m σ)) + 2 ^ 48) = leNat (edgeLo (shRoots pk m σ)) +
      2 ^ 64 * (leNat (edgeHi (shRoots pk m σ)) + 2 ^ 48) from rfl, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt e0]
    have := leBytes_leNat (edgeLo (shRoots pk m σ))
    rwa [length_edgeLo_roots] at this
  rw [b1]
  refine congrArg (edgeLo (shRoots pk m σ) ++ ·) ?_
  have c := leBytes_append (leNat (edgeHi (shRoots pk m σ)) + 2 ^ 48) 6 2
  rw [show 6 + 2 = 8 from rfl] at c
  rw [← c]
  have c0 : leBytes (leNat (edgeHi (shRoots pk m σ)) + 2 ^ 48) 6 = edgeHi (shRoots pk m σ) := by
    rw [← leBytes_mod _ 6, pow256, show 8 * 6 = 48 from rfl, Nat.add_mod_right, Nat.mod_eq_of_lt e1]
    have := leBytes_leNat (edgeHi (shRoots pk m σ))
    rwa [length_edgeHi_roots] at this
  have c1 : (leNat (edgeHi (shRoots pk m σ)) + 2 ^ 48) / 256 ^ 6 = 1 := by
    rw [pow256, show 8 * 6 = 48 from rfl, Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt e1]
  rw [c0, c1]
  rfl

theorem edgeLo_eq : edgeLo (shRoots pk m σ) = ((keyInp pk m σ).drop 368).take 8 := by
  simp only [edgeLo, keyInp, length_shRoots]

theorem edgeHi_eq : edgeHi (shRoots pk m σ) = ((keyInp pk m σ).drop 376).take 8 := by
  simp only [edgeHi, keyInp, length_shRoots]

theorem getD_take8 (l : List UInt8) {r : ℕ} (hr : r < 8) : (l.take 8).getD r 0 = l.getD r 0 := by
  simp [List.getD_eq_getElem?_getD, hr]

/-- **Every byte of the stream from `82` is the padded message's.** -/
theorem grid_byte {pos : ℕ} (h1 : 82 ≤ pos) (h2 : pos < 384) :
    (cellBytes ((spRgTm (pos / 16 - 5) : Tm SphName).eval (sphHonest pk m σ rd bb p))).getD (pos % 16) 0 =
      (keyQ pk m σ).getD pos 0 := by
  have hr : pos % 16 < 16 := Nat.mod_lt _ (by norm_num)
  by_cases hp : pos < 368
  · have hk : pos / 16 - 5 < 18 := by omega
    rw [rho_rgTm_hint hk, cellBytes_cellOfBytes (by rw [List.length_drop, length_keyInp]; omega),
      List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hr, ← List.getD_eq_getElem?_getD, getD_drop',
      show 16 * (5 + (pos / 16 - 5)) + pos % 16 = pos by omega, keyInp_getD h1 (by omega),
      keyQ_getD_lt (by omega)]
  · rw [show pos / 16 - 5 = 18 by omega, cellBytes_rgTm_edge, edgeLo_eq, edgeHi_eq]
    have hlk := length_keyInp (pk := pk) (m := m) (σ := σ)
    have hA : (((keyInp pk m σ).drop 368).take 8).length = 8 := by simp [hlk]
    have hB : (((keyInp pk m σ).drop 376).take 8).length = 6 := by simp [hlk]
    by_cases h8 : pos % 16 < 8
    · rw [getD_append_left' (by rw [hA]; omega), getD_take8 _ h8, getD_drop',
        keyInp_getD (j := 368 + pos % 16) (by omega) (by omega), keyQ_getD_lt (j := pos) (by omega),
        show 368 + pos % 16 = pos by omega]
    · by_cases h14 : pos % 16 < 14
      · rw [getD_append_right' (by rw [hA]; omega), hA, getD_append_left' (by rw [hB]; omega),
          getD_take8 _ (show pos % 16 - 8 < 8 by omega), getD_drop',
          keyInp_getD (j := 376 + (pos % 16 - 8)) (by omega) (by omega), keyQ_getD_lt (j := pos) (by omega),
          show 376 + (pos % 16 - 8) = pos by omega]
      · rw [getD_append_right' (by rw [hA]; omega), hA, getD_append_right' (by rw [hB]; omega), hB]
        by_cases h15 : pos % 16 = 14
        · rw [show pos = 382 by omega, keyQ_getD_382]
          rw [show 382 % 16 - 8 - 6 = 0 by norm_num]
          rfl
        · rw [keyQ_getD_pad (by omega) (by omega), show pos % 16 - 8 - 6 = 1 by omega]
          rfl

end Key

end
end LeanVM.Guest.B1.Sig
