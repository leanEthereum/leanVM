/-
  LeanVM.Guest.B1.Sig.SpRows

  The address lanes of leanSPHINCS's rows: lane `4` from a node's window cell under a shift and
  from a chain step's immediate, and each row kind's prefix `PK.seed ‖ ADRSc`.
-/

module

public import LeanVM.Guest.B1.Sig.SpAddr
public import LeanVM.Guest.B1.Sig.KBlock
import LeanVM.Parameters.Field
import LeanVM.Parameters.Generator
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.Value.Tower
import Mathlib.Tactic.IntervalCases

/-!
# leanSPHINCS's row prefixes

A node row reads lane `4` under a shift `s` from its window cell's high limb `x^8 w` and its
immediate `x^(8 - s) (z x^32 + y)`: the word `z x^32 + (2^s w + y)` (`lane4_node`), the node's
height `z` and its index. A chain step reads it unshifted from its immediate `i x^24 + j x^56`: the
words `i` and `j` read big endian (`lane4_chain`). With lane `3` the key-pair word read big endian
(`SpAddr.lane3_kp`) and the QP cells (`SpQP`), each row kind's prefix is its address's
(`rowPrefix_spAddr`), and its output's value is the scheme's addressed hash (`sp_value`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Value.Keccak

@[expose] public section

/-! ## Lane `4` -/

theorem two_pow_mul_xor_distrib (s a b : ℕ) : 2 ^ s * (a ^^^ b) = 2 ^ s * a ^^^ 2 ^ s * b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_xor, Nat.testBit_two_pow_mul]
  by_cases h : s ≤ j <;> simp [h]

/-- The word of disjoint fields: the height above bit `32`, the window's word above bit `s`, the
immediate's index below it. -/
theorem node_xor {s w y z : ℕ} (hs : s ≤ 32) (hy : y < 2 ^ s) (hw : w < 2 ^ (32 - s)) :
    2 ^ s * w ^^^ (2 ^ 32 * z + y) = 2 ^ 32 * z + (2 ^ s * w + y) := by
  have e32 : 2 ^ 32 * z = 2 ^ s * (2 ^ (32 - s) * z) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' hs]
  rw [e32, ← LeanVM.Guest.Value.two_pow_mul_xor hy, ← Nat.xor_assoc, ← two_pow_mul_xor_distrib,
    Nat.xor_comm w, LeanVM.Guest.Value.two_pow_mul_xor hw, LeanVM.Guest.Value.two_pow_mul_xor hy,
    Nat.mul_add, Nat.add_assoc]

/-- **Lane `4` under a shift**: the window cell's high limb `x^(8 - s) A` and the immediate
`x^(8 - s) B` give the word `A ⊕ B` read big endian. -/
theorem lane4_shift_xor {f : KeccakFlags} {s : Fin 8} (hsh : f.shift = some s) {cells : Fin 9 → E}
    {imm : K} {A B : ℕ} (hc : (cells 2).limb 1 = K.ofBits (2 ^ (8 - s.val) * A))
    (himm : imm = K.ofBits (2 ^ (8 - s.val) * B)) (hA : 2 ^ (8 - s.val) * A < 2 ^ 64)
    (hB : 2 ^ (8 - s.val) * B < 2 ^ 64) :
    lane4 f cells imm = byteSwap (K.ofBits (A ^^^ B)).lane := by
  have hb : 8 - s.val < 64 := by omega
  have e : K.ofBits (2 ^ (8 - s.val) * A) + K.ofBits (2 ^ (8 - s.val) * B) =
      g ^ (8 - s.val) * K.ofBits (A ^^^ B) := by
    rw [← LeanVM.Guest.Value.ofBits_two_pow_mul hA, ← LeanVM.Guest.Value.ofBits_two_pow_mul hB,
      ← mul_add, ← K.ofBits_xor, LeanVM.Guest.Value.g_pow_eq_ofBits hb]
  simp only [lane4, hsh, hc, himm]
  rw [e, show K.inv (g ^ (8 - s.val)) = (g ^ (8 - s.val))⁻¹ from rfl, mul_comm, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ g_ne_zero), one_mul]

/-- **A node row's lane `4`**: the window cell's high limb `x^8 w` and the immediate
`x^(8 - s) (z x^32 + y)`, `y` below `2^s` and `2^s w` below `2^32`, give the word
`z x^32 + (2^s w + y)` read big endian. -/
theorem lane4_node {f : KeccakFlags} {s : Fin 8} (hsh : f.shift = some s) {cells : Fin 9 → E}
    {imm : K} {w y z : ℕ} (hc : (cells 2).limb 1 = K.ofBits (2 ^ 8 * w))
    (himm : imm = K.ofBits (2 ^ (8 - s.val) * (2 ^ 32 * z + y))) (hy : y < 2 ^ s.val)
    (hw : 2 ^ s.val * w < 2 ^ 32) (hz : z < 2 ^ 24) :
    lane4 f cells imm = byteSwap (UInt64.ofNat (2 ^ 32 * z + (2 ^ s.val * w + y))) := by
  have hsv := s.isLt
  have h8 : 2 ^ 8 * w = 2 ^ (8 - s.val) * (2 ^ s.val * w) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have h32 : 2 ^ s.val * 2 ^ (32 - s.val) = 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega
  have hw' : w < 2 ^ (32 - s.val) :=
    Nat.lt_of_mul_lt_mul_left (a := 2 ^ s.val) (by rw [h32]; exact hw)
  have hy8 : y < 2 ^ 8 := lt_of_lt_of_le hy (Nat.pow_le_pow_right (n := 2) (by norm_num) (by omega))
  have hp : 2 ^ (8 - s.val) ≤ 2 ^ 8 := Nat.pow_le_pow_right (n := 2) (by norm_num) (by omega)
  have hB : 2 ^ (8 - s.val) * (2 ^ 32 * z + y) < 2 ^ 64 :=
    calc 2 ^ (8 - s.val) * (2 ^ 32 * z + y) ≤ 2 ^ 8 * (2 ^ 32 * z + y) := Nat.mul_le_mul_right _ hp
      _ < 2 ^ 8 * 2 ^ 56 := Nat.mul_lt_mul_of_pos_left (by omega) (by norm_num)
      _ = 2 ^ 64 := by norm_num
  have hA : 2 ^ (8 - s.val) * (2 ^ s.val * w) < 2 ^ 64 := by
    have : w < 2 ^ 32 := lt_of_le_of_lt (Nat.le_mul_of_pos_left w (Nat.two_pow_pos _)) hw
    rw [← h8]; omega
  rw [lane4_shift_xor hsh (h8 ▸ hc) himm hA hB, node_xor (by omega) hy hw']
  rfl

/-- **A chain step's lane `4`**: its immediate `i x^24 + j x^56` is the words `i` and `j` read big
endian. -/
theorem lane_chainImm {i j : ℕ} (hi : i < 256) (hj : j < 256) :
    (K.ofBits (i * 2 ^ 24 + j * 2 ^ 56)).lane = byteSwap (UInt64.ofNat (2 ^ 32 * i + j)) := by
  apply eq_of_bytes
  intro k hk
  rw [byteOf_byteSwap _ hk, byteOf_lane_ofBits _ hk, byteOf_ofNat' _ (by omega)]
  apply UInt8.toNat_inj.mp
  have hN : i * 2 ^ 24 + j * 2 ^ 56 < 2 ^ 64 := by omega
  have e1 : i * 2 ^ 24 + j * 2 ^ 56 = 2 ^ 56 * j ^^^ 2 ^ 24 * i := by
    rw [LeanVM.Guest.Value.two_pow_mul_xor (by omega), Nat.mul_comm i, Nat.mul_comm j, Nat.add_comm]
  have e2 : 2 ^ 32 * i + j = 2 ^ 32 * i ^^^ j := (LeanVM.Guest.Value.two_pow_mul_xor (by omega)).symm
  have bi : ∀ t, 8 ≤ t → i.testBit t = false := fun t ht =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hi (Nat.pow_le_pow_right (n := 2) (by norm_num) ht))
  have bj : ∀ t, 8 ≤ t → j.testBit t = false := fun t ht =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hj (Nat.pow_le_pow_right (n := 2) (by norm_num) ht))
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', Nat.mod_mod, Nat.mod_eq_of_lt hN, e1, e2,
    show (256 : ℕ) = 2 ^ 8 from rfl, ← Nat.pow_mul]
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_mul,
    Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul]
  by_cases ht : t < 8
  · interval_cases k <;> interval_cases t <;> simp [bi, bj]
  · simp [ht]

/-! ## A row's prefix -/

/-- **The QP cells of a layer**: `PK.seed`'s 18 bytes in cell `0`'s high limb and cell `1`, the
layer `l` at lane `2`'s byte `2`. -/
structure SpQP (c0 c1 : E) (P : Sphincs.PublicParameter) (l : ℕ) : Prop where
  lane0 : (c0.limb 1).lane = littleEndianLane (HashSig.littleEndianBytes 18 P) 0
  lane1 : (c1.limb 0).lane = littleEndianLane (HashSig.littleEndianBytes 18 P) 1
  lane2 : (c1.limb 1).lane = littleEndianLane (HashSig.littleEndianBytes 18 P) 2 ^^^
    UInt64.ofNat (2 ^ 16 * l)

/-- **A row's prefix is its address's**: the QP cells of layer `l`, the address cell's low limb
`x^40 τ + x^32 type + e` read big endian (`kp`), lane `4` the words `w_2` and `w_3` read big
endian. -/
theorem rowPrefix_make {f : KeccakFlags} (hk : f.kp = true) {cells : Fin 9 → E} {imm : K}
    {P : Sphincs.PublicParameter} {l τ e w2 w3 : ℕ} {t : Sphincs.AddressType} (hl : l < 256)
    (hτ : τ < 2 ^ 24) (he : e < 2 ^ 32) (hw2 : w2 < 2 ^ 32) (hw3 : w3 < 2 ^ 32)
    (hq : SpQP (cells 0) (cells 1) P l)
    (h3 : (cells 2).limb 0 = K.ofBits (2 ^ 40 * τ + 2 ^ 32 * t.word + e))
    (h4 : lane4 f cells imm = byteSwap (UInt64.ofNat (2 ^ 32 * w2 + w3))) :
    RowPrefix f cells imm (spPrefix P (Sphincs.makeAddress l τ t e w2 w3)) := by
  have hτ' : (BitVec.ofNat 64 τ).toNat = τ := by simp; omega
  have hl' : (BitVec.ofNat 8 l).toNat = l := by simp; omega
  have he' : (BitVec.ofNat 32 e).toNat = e := by simp; omega
  have h2' : (BitVec.ofNat 32 w2).toNat = w2 := by simp; omega
  have h3' : (BitVec.ofNat 32 w3).toNat = w3 := by simp; omega
  refine rowPrefix_sp hq.lane0 hq.lane1 ?_ ?_ ?_ ?_
  · simpa [Sphincs.makeAddress, hl'] using hq.lane2
  · simpa [Sphincs.makeAddress, hτ'] using hτ
  · rw [lane3_kp hk h3]; simp [Sphincs.makeAddress, hτ', he']
  · rw [h4]; simp [Sphincs.makeAddress, h2', h3']

/-- **A row's output value is the addressed hash**: the 18 bytes of `Trunc_18(H(PK.seed ‖ ADRS ‖
payload))`. -/
theorem sp_value (P : Sphincs.PublicParameter) (a : Sphincs.Address) {payload : List UInt8}
    (hp : payload.length < 96) :
    outputValue (keccakF1600 (xorRate zeroState (padBlock (spPrefix P a ++ payload)))) =
      HashSig.littleEndianBytes 18
        (Id.run (Sphincs.Verification.addressedHash (m := Id) keccakF1600 P a payload)) := by
  have h := le18_keccakHash_one (Sphincs.addressedHashInput P a payload)
    (by rw [addressedHashInput_eq]; simp; omega)
  rw [addressedHashInput_eq] at h
  exact h.symm.trans rfl

/-! ## Node and start rows -/

/-- The prefix of a row under `kp` and a shift `s`: the QP cells of layer `l`, the window cell's
low limb `x^40 τ + x^32 type + e` and high limb `x^8 w`, the immediate `x^(8 - s) (z x^32 + y)`
give the address `(l, τ, type, e, z, 2^s w + y)`. -/
theorem rowPrefix_shift {f : KeccakFlags} (hk : f.kp = true) {s : Fin 8} (hsh : f.shift = some s)
    {cells : Fin 9 → E} {imm : K} {P : Sphincs.PublicParameter} {l τ e w y z : ℕ}
    {t : Sphincs.AddressType} (hl : l < 256) (hτ : τ < 2 ^ 24) (he : e < 2 ^ 32)
    (hq : SpQP (cells 0) (cells 1) P l)
    (h3 : (cells 2).limb 0 = K.ofBits (2 ^ 40 * τ + 2 ^ 32 * t.word + e))
    (hc : (cells 2).limb 1 = K.ofBits (2 ^ 8 * w))
    (himm : imm = K.ofBits (2 ^ (8 - s.val) * (2 ^ 32 * z + y))) (hy : y < 2 ^ s.val)
    (hw : 2 ^ s.val * w + y < 2 ^ 32) (hz : z < 2 ^ 24) :
    RowPrefix f cells imm (spPrefix P (Sphincs.makeAddress l τ t e z (2 ^ s.val * w + y))) :=
  rowPrefix_make hk hl hτ he (by omega) hw hq h3 (lane4_node hsh hc himm hy (by omega) hz)

/-- **A `nodeL` row's input**: the previous value, then the hinted sibling. -/
theorem spNodeL_input {f : KeccakFlags} (hn : f.nodeL = true) {cells : Fin 9 → E} {imm : K}
    {pre : List UInt8} (hp : RowPrefix f cells imm pre) (ht : OddTail cells 0 (2 ^ 32))
    (prev : KeccakState) {v : List UInt8} (hv : v.length = 18) {input : KeccakState}
    (hin : keccakInput f cells imm prev v = some input) :
    input = xorRate zeroState (padBlock (pre ++ (outputValue prev ++ v))) := by
  rw [keccakInput_nodeL hn hp ht prev hv] at hin
  exact (Option.some.inj hin).symm

/-- **A `nodeR` row's input**: the hinted sibling, then the previous value. -/
theorem spNodeR_input {f : KeccakFlags} (hn : f.nodeR = true) {cells : Fin 9 → E} {imm : K}
    {pre : List UInt8} (hp : RowPrefix f cells imm pre) (ht : OddTail cells 0 (2 ^ 32))
    (prev : KeccakState) {v : List UInt8} (hv : v.length = 18) {input : KeccakState}
    (hin : keccakInput f cells imm prev v = some input) :
    input = xorRate zeroState (padBlock (pre ++ (v ++ outputValue prev))) := by
  rw [keccakInput_nodeR hn hp ht prev hv] at hin
  exact (Option.some.inj hin).symm

/-- **A `start` row's input**: the hinted value. -/
theorem spStart_input {f : KeccakFlags} (hs : f.start = true) {cells : Fin 9 → E} {imm : K}
    {pre : List UInt8} (hp : RowPrefix f cells imm pre) (ht : OddTail cells (2 ^ 16) 0)
    (prev : KeccakState) {v : List UInt8} (hv : v.length = 18) {input : KeccakState}
    (hin : keccakInput f cells imm prev v = some input) :
    input = xorRate zeroState (padBlock (pre ++ v)) := by
  rw [keccakInput_start hs hp ht prev hv] at hin
  exact (Option.some.inj hin).symm

end
end LeanVM.Guest.B1.Sig
