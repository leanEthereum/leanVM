module

public import Init

/-!
# `gf2_64::frobenius`, as the Rust writes it

`frobenius v flat` follows `frobenius` of `crates/prover/primitives/src/field/gf2_64.rs`: `flat` is
`table.as_flattened()`, the 256 words of a `[[u64; 16]; 16]` table, and the result is the XOR of
one word per nibble of `v`, `flat[16 p + nibble p]`, accumulated into `acc[p & 1]`. The Rust keeps
the lookups' bounds checks, which never fail: the index is below 256.

`frobenius_eq`: the two accumulators written out, the even nibbles' words and the odd ones'.
-/

namespace ProverX64V3Clmul.Calib.Frobenius

@[expose] public section

/-- Nibble `p` of `v`: `(v >> (4 * p)) as usize & 15`. -/
def nibble (v : UInt64) (p : Nat) : Nat := (v.toNat >>> (4 * p)) % 16

/-- `frobenius(v, table)`: for `p` in `0..16`, `acc[p & 1] ^= flat[16 * p + nibble p]`, then
`acc[0] ^ acc[1]`. A lookup out of bounds would panic (`[]!`); none is (`nibble_lt`). -/
def frobenius (v : UInt64) (flat : Vector UInt64 256) : UInt64 :=
  let acc := (List.range 16).foldl (fun (acc : UInt64 × UInt64) p ↦
    let x := flat[16 * p + nibble v p]!
    if p % 2 = 0 then (acc.1 ^^^ x, acc.2) else (acc.1, acc.2 ^^^ x)) (0, 0)
  acc.1 ^^^ acc.2

end

public section

theorem nibble_lt (v : UInt64) (p : Nat) : nibble v p < 16 := Nat.mod_lt _ (by decide)

/-- The loop unrolled: the even nibbles' words into `acc[0]`, the odd ones' into `acc[1]`. -/
theorem frobenius_eq (v : UInt64) (flat : Vector UInt64 256) :
    let w := fun p : Nat ↦ flat[16 * p + nibble v p]!
    frobenius v flat =
      (0 ^^^ w 0 ^^^ w 2 ^^^ w 4 ^^^ w 6 ^^^ w 8 ^^^ w 10 ^^^ w 12 ^^^ w 14) ^^^
        (0 ^^^ w 1 ^^^ w 3 ^^^ w 5 ^^^ w 7 ^^^ w 9 ^^^ w 11 ^^^ w 13 ^^^ w 15) :=
  rfl

end

end ProverX64V3Clmul.Calib.Frobenius
