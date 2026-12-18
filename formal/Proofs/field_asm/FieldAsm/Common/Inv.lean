module

public import FieldAsm.Common.Frobenius

/-!
# The `K` inverse's chain and tables, on either architecture

The fragments run `Spec`'s chain as steps on three registers: products, a copy, and powers by a table.

A power by a table is a sum of sixteen words, one per nibble, which `sumUpTo_word` sums.
-/

@[expose] public section

namespace FieldAsm

open LeanVM.Parameters FieldAsm.Statement

/-- The squaring runs of the `K` inverse's tables. -/
def powerRuns : Fin 3 → Nat
  | 0 => 7
  | 1 => 15
  | 2 => 31

/-- Word `16 p + n` of table `j`: `(n x^(4p))^(2^(powerRuns j))`. -/
def power (j : Fin 3) (i : Nat) : K := K.powTwoPow ⟨(i % 16).toUInt64 <<< (4 * (i / 16)).toUInt64⟩ (powerRuns j)

/-- `K`'s inverse, by `Spec`'s chain with its squarings written out, at zero too. -/
theorem inv_eq (a : K) :
    a⁻¹ =
      let u2 := a * a * a
      let u3 := u2 * u2 * a
      let u6 := u3 * u3 * (u3 * u3) * (u3 * u3 * (u3 * u3)) * u3
      let u7 := u6 * u6 * a
      let u14 := K.powTwoPow u7 7 * u7
      let u15 := u14 * u14 * a
      let u30 := K.powTwoPow u15 15 * u15
      let u31 := u30 * u30 * a
      let u62 := K.powTwoPow u31 31 * u31
      let u63 := u62 * u62 * a
      u63 * u63 := by
  show K.inv a = _
  unfold K.inv
  split
  · subst a
    simp only [mul_zero_K]
  · rfl

/-- A step of the inverse's chain, on the registers `(acc, a, t)`. -/
inductive ChainStep
  /-- `acc ← acc * acc`. -/
  | sq
  /-- `acc ← acc * a`. -/
  | mulA
  /-- `acc ← acc * t`. -/
  | mulT
  /-- `t ← acc`. -/
  | keep
  /-- `acc ← acc ^ (2 ^ powerRuns j)`. -/
  | table (j : Fin 3)

/-- A step on `(acc, a, t)`. -/
def ChainStep.run : ChainStep → K × K × K → K × K × K
  | sq, (x, a, t) => (x * x, a, t)
  | mulA, (x, a, t) => (x * a, a, t)
  | mulT, (x, a, t) => (x * t, a, t)
  | keep, (x, a, _) => (x, a, x)
  | table j, (x, a, t) => (K.powTwoPow x (powerRuns j), a, t)

/-- `Spec`'s chain from `u2` on, as the fragments run it. -/
def invChain : List ChainStep :=
  [.sq, .mulA, .sq, .mulA, .keep, .sq, .sq, .sq, .mulT, .sq, .mulA, .keep, .table 0, .mulT, .sq, .mulA, .keep,
    .table 1, .mulT, .sq, .mulA, .keep, .table 2, .mulT, .sq, .mulA, .sq]

/-- The chain computes `a⁻¹`. -/
theorem invChain_run (a t : K) : (invChain.foldl (fun x c => c.run x) (a, a, t)).1 = a⁻¹ := by
  rw [inv_eq]
  rfl

/-- A nibble is below 16. -/
theorem toNat_and_15 (x : BitVec 64) : (x &&& 15).toNat < 16 := by
  rw [BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- A table word, as a load returns it. -/
theorem ofInt_lane (a : K) : BitVec.ofInt 64 (a.lane.toNat : Int) = bits a := by
  rw [BitVec.ofInt_natCast, UInt64.toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

/-- Word `16 q + n` of table `j`, `n` nibble `q` of `v`: the image of that nibble in place. -/
def word (j : Fin 3) (v : BitVec 64) (q : Nat) : K := power j (16 * q + ((v >>> (4 * q)) &&& 15).toNat)

/-- Table `j`'s word for nibble `q` of `u` is the image of that nibble. -/
theorem word_bits (j : Fin 3) (u : K) (q : Nat) (hq : q < 16) :
    word j (bits u) q = K.powTwoPow (nibble u q) (powerRuns j) := by
  have hn := toNat_and_15 (bits u >>> (4 * q))
  rw [word, power, show (16 * q + (bits u >>> (4 * q) &&& 15).toNat) % 16 = (bits u >>> (4 * q) &&& 15).toNat by
    omega, show (16 * q + (bits u >>> (4 * q) &&& 15).toNat) / 16 = q by omega]
  congr 2
  apply UInt64.toBitVec_inj.1
  have h (x : Nat) : x.toUInt64.toBitVec = BitVec.ofNat 64 x := rfl
  simp only [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  congr 2
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat, show BitVec.toNat (64 : BitVec 64) = 64 from rfl]
  omega

/-- The sixteen words of table `j` for `bits u` sum to the power of `u`. -/
theorem sumUpTo_word (j : Fin 3) (u : K) : sumUpTo (word j (bits u)) 16 = K.powTwoPow u (powerRuns j) := by
  rw [sumUpTo_congr 16 fun q hq => word_bits j u q hq, ← powTwoPow_sumUpTo, sumUpTo_nibble]

end FieldAsm
