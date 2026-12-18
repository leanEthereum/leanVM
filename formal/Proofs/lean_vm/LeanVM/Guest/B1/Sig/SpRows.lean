/-
  LeanVM.Guest.B1.Sig.SpRows

  leanSPHINCS's one-block hashes as one row's output: the tweakable hash, a chain, a tree node, a
  FORS node and the encoding's digits.
-/

module

public import LeanVM.Guest.B1.Sig.ThRow
public import LeanVM.Guest.B1.Sig.SpToNat
public import Common.LeanSphincs.OverPermutation
import LeanVM.Core.Value.KeccakLayout
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# leanSPHINCS's hashes as rows

Every leanSPHINCS hash the check makes in one row is `Th(P, ADRS, x)` of a short `x`: Keccak-256 of
`P ‖ ADRS ‖ x`, one block, whose first 20 bytes are the output value of the padded block's
permutation (`sp_th_kstep`). So a chain is `kWalk` over its steps' prefixes (`sp_chain_kWalk`), a
tree node and a FORS node are one `kstep` (`sp_treeNode_kstep`, `sp_forsNode_kstep`), and the
encoding's digits are the nibbles of the encoding row's output value (`sp_digits_nibbles`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Core.Value.Keccak LeanVM.Guest Sphincs Sphincs.OverPermutation
open HashSig (HashInput valueBytes ofBigEndian bigEndian address)

@[expose] public section

/-- An output's value has `20` bytes. -/
theorem sp_length_outputValue (s : KeccakState) : (outputValue s).length = 20 := by
  rw [outputValue_eq_take, List.length_take, length_digestBytes]
  rfl

@[simp] theorem length_bigEndian (w x : ℕ) : (bigEndian w x).length = w := by simp [bigEndian]

@[simp] theorem length_address (layer tree type keyPair w2 w3 : ℕ) :
    (address layer tree type keyPair w2 w3).length = 22 := by
  simp [address]

/-- **Keccak-256 of a message shorter than a block**, in `Id`: the digest of one permutation of
its padded block. -/
theorem sp_keccak_one (data : HashInput) (h : data.length < 136) :
    Id.run (Sphincs.OverPermutation.keccak (m := Id) keccakF1600 data) =
      digestBytes (digestOf (keccakF1600 (xorRate zeroState (padBlock data)))) := by
  rw [← keccak256_one data h]
  rfl

/-- **`Th(P, ADRS, x)` is one step**: the output value of `P ‖ ADRS ‖ x`'s padded block. -/
theorem sp_th_kstep {P adr x : HashInput} (h : (P ++ adr ++ x).length < 136) :
    Id.run (tweakableHash (m := Id) keccakF1600 P adr x) = kstep (P ++ adr) x := by
  show (Id.run (Sphincs.OverPermutation.keccak (m := Id) keccakF1600 (P ++ adr ++ x))).take valueBytes = _
  rw [sp_keccak_one _ h, kstep, outputValue_eq_take]
  rfl

/-- **A chain is its steps' walk**, from a value of 20 bytes, over `P ‖ ADRS(chain i, step j)`. -/
theorem sp_chain_kWalk {P : HashInput} (hP : P.length = 20) (layer tree leaf i : ℕ) :
    ∀ (n start : ℕ) (x : HashInput), x.length = 20 →
      Id.run (chain (m := Id) keccakF1600 P layer tree leaf i x start (start + n)) =
        kWalk (fun j => P ++ address layer tree AddressType.chain leaf i j) start n x
  | 0, start, x, _ => by simp [chain, kWalk]
  | n + 1, start, x, hx => by
    have e := sp_chain_kWalk hP layer tree leaf i n (start + 1)
      (kstep (P ++ address layer tree AddressType.chain leaf i start) x) (sp_length_outputValue _)
    rw [show start + 1 + n = start + (n + 1) by omega] at e
    rw [kWalk, ← e]
    simp only [chain, show start + (n + 1) - start = n + 1 by omega,
      show start + (n + 1) - (start + 1) = n by omega, List.range'_succ, List.foldlM_cons]
    rw [← sp_th_kstep (by simp [hP, hx])]
    rfl

theorem zipIdx_map_range {α : Type} (n : ℕ) (g : ℕ → α) :
    ((List.range n).map g).zipIdx = (List.range n).map fun i => (g i, i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

/-- A tree node, over two children's 40 bytes. -/
theorem sp_treeNode_kstep {P : HashInput} (hP : P.length = 20) (layer tree z i : ℕ) {x : HashInput}
    (hx : x.length = 40) :
    Id.run (treeNode (m := Id) keccakF1600 P layer tree z i x) =
      kstep (P ++ address layer tree AddressType.tree 0 z i) x :=
  sp_th_kstep (by simp [hP, hx])

/-- A FORS node or leaf, over at most 40 bytes. -/
theorem sp_forsNode_kstep {P : HashInput} (hP : P.length = 20) (tree leaf c z i : ℕ) {x : HashInput}
    (hx : x.length ≤ 40) :
    Id.run (forsNode (m := Id) keccakF1600 P tree leaf c z i x) =
      kstep (P ++ address 0 tree AddressType.forsTree leaf z (c * 2 ^ (forsTreeHeight - z) + i)) x :=
  sp_th_kstep (by simp [hP]; omega)

/-! ## The digits -/

/-- Nibble `i` of a byte string: byte `i / 2`'s high nibble at `i` even, else its low. -/
def nibble (o : HashInput) (i : ℕ) : ℕ :=
  if i % 2 = 0 then (o.getD (i / 2) 0).toNat / 16 else (o.getD (i / 2) 0).toNat % 16

/-- **The digits are the nibbles of the encoding row's output value**. -/
theorem sp_digits_nibbles {P : HashInput} (layer tree leaf : ℕ) {M counter : HashInput}
    (h : (P ++ address layer tree AddressType.encoding leaf ++ M ++ counter).length < 136) :
    Id.run (digits (m := Id) keccakF1600 P layer tree leaf M counter) =
      (List.range chainCount).map (nibble (outputValue (keccakF1600 (xorRate zeroState
        (padBlock (P ++ address layer tree AddressType.encoding leaf ++ M ++ counter)))))) := by
  show (List.range chainCount).map (fun i => ofBigEndian (Id.run (Sphincs.OverPermutation.keccak (m := Id) keccakF1600
    (P ++ address layer tree AddressType.encoding leaf ++ M ++ counter))) / 2 ^ (256 - 4 * (i + 1)) % 16) = _
  rw [sp_keccak_one _ h]
  generalize keccakF1600 (xorRate zeroState _) = o
  refine List.map_congr_left fun i hi => ?_
  have hi : i < 40 := List.mem_range.mp hi
  have hd := length_digestBytes (digestOf o)
  have hk : i / 2 < (digestBytes (digestOf o)).length := by omega
  have hb := toNat_div_mod (digestBytes (digestOf o)) hk
  rw [hd] at hb
  have hv : (outputValue o).getD (i / 2) 0 = (digestBytes (digestOf o))[i / 2] := by
    rw [outputValue_eq_take, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
      List.getElem?_eq_getElem hk, Option.getD_some]
  simp only [nibble, hv, ← hb]
  generalize ofBigEndian (digestBytes (digestOf o)) = h
  have hA : (2 : ℕ) ^ (8 * (32 - 1 - i / 2)) = 256 ^ (32 - 1 - i / 2) := by rw [pow_mul]; norm_num
  split
  · rw [show 256 - 4 * (i + 1) = 8 * (32 - 1 - i / 2) + 4 by omega, pow_add, hA, ← Nat.div_div_eq_div_mul]
    generalize h / 256 ^ (32 - 1 - i / 2) = x
    norm_num
    omega
  · rw [show 256 - 4 * (i + 1) = 8 * (32 - 1 - i / 2) by omega, hA]
    generalize h / 256 ^ (32 - 1 - i / 2) = x
    omega

end
end LeanVM.Guest.B1.Sig
