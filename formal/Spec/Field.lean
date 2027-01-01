module

public import Spec.Keccak

/-!
# The fields

`K = GF(2^64)`, `E = GF(2^192)` and the generator `g` of leanVM (specification §sec:vm,
`doc/leanvm/body/02-vm-specification.tex`), on machine words:

```text
K = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)      a 64-bit lane, bit i the coefficient of x^i
E = K[y]/(y^3 + y + 1)                       three K limbs, limb i the coefficient of y^i
g = x                                        a generator of K^× (order 2^64 - 1)
```

`K` adds by `xor` and multiplies by the carry-less product of the lanes reduced by
`x^64 = x^4 + x^3 + x + 1`; `E` multiplies by `y^3 = y + 1` (characteristic
two). `K` inverts by Fermat, `a⁻¹ = a^(2^64 - 2)`, by Itoh and Tsujii's chain, and `E` by its norm
to `K`; both send `0` to `0`. Negation is the identity and subtraction is addition. Wire words go
through `K.ofBits`. Then the field encodings of Keccak: a lane as a `K` word, a word as bytes and
back, and a digest as two `E` elements.

These are the operations only. That they make fields, and that `y^3 + y + 1` is irreducible
over `K`, is proved outside the statement (`common`), which also gives ring isomorphisms with
CompPoly's `BF64` and its degree-three extension.
-/

@[expose] public section

namespace LeanVM.Parameters

/-! ## Powers by squaring -/

/-- `acc · b^n` by squaring, `n`'s bits from the lowest. `fuel` bounds the steps; `n` steps
suffice. -/
def powBySquaring {α : Type} [Mul α] : (fuel : Nat) → α → Nat → α → α
  | 0, _, _, acc => acc
  | fuel + 1, b, n, acc =>
    if n = 0 then acc
    else powBySquaring fuel (b * b) (n / 2) (if n % 2 = 1 then acc * b else acc)

/-! ## `K` -/

/-- `K = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)`: a 64-bit lane, bit `i` the coefficient of
`x^i`. -/
structure K where
  /-- The `K` word of a 64-bit lane. -/
  ofLane ::
  /-- The 64-bit lane of a `K` word: bit `i` is the coefficient of `x^i`. -/
  lane : UInt64
  deriving DecidableEq, Inhabited

/-- The low word of `h · (x^4 + x^3 + x + 1)`. -/
def K.tailLow (h : UInt64) : UInt64 := h ^^^ (h <<< 1) ^^^ (h <<< 3) ^^^ (h <<< 4)

/-- The high word of `h · (x^4 + x^3 + x + 1)`, below `x^4`. -/
def K.tailHigh (h : UInt64) : UInt64 := (h >>> 63) ^^^ (h >>> 61) ^^^ (h >>> 60)

/-- The 128-bit word `hi·x^64 + lo` modulo `x^64 + x^4 + x^3 + x + 1`: `x^64` folded twice into
`x^4 + x^3 + x + 1`; the first fold leaves at most four high bits, `tailHigh hi`, the second
none. -/
def K.reduce (hi lo : UInt64) : UInt64 := lo ^^^ K.tailLow hi ^^^ K.tailLow (K.tailHigh hi)

/-- The carry-less product: `(hi, lo)` plus `a`'s low `n` bits times the 128-bit word
`(bhi, blo)`. Bit `0` of `a` adds `(bhi, blo)`, masked rather than branched on, then `a` moves
right and `(bhi, blo)` left. -/
def K.clmul : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 × UInt64
  | 0, _, _, _, hi, lo => (hi, lo)
  | n + 1, a, bhi, blo, hi, lo =>
    let mask := 0 - (a &&& 1)
    K.clmul n (a >>> 1) ((bhi <<< 1) ||| (blo >>> 63)) (blo <<< 1) (hi ^^^ (bhi &&& mask))
      (lo ^^^ (blo &&& mask))

/-- The product: the carry-less product of the lanes, reduced. -/
def K.mul (a b : K) : K :=
  let p := K.clmul 64 a.lane 0 b.lane 0 0
  ⟨K.reduce p.1 p.2⟩

instance : Zero K := ⟨⟨0⟩⟩
instance : One K := ⟨⟨1⟩⟩

/-- The sum: the lanes' `xor`. -/
def K.add (a b : K) : K := ⟨a.lane ^^^ b.lane⟩

instance : Add K := ⟨K.add⟩

/-- In characteristic two, `-a = a`. -/
instance : Neg K := ⟨fun a ↦ a⟩

/-- In characteristic two, `a - b = a + b`. -/
instance : Sub K := ⟨fun a b ↦ a + b⟩

instance : Mul K := ⟨K.mul⟩

/-- Powers by squaring, rebuilt from the lane so that unfolding a power stops at the constructor. -/
def K.pow (a : K) (n : Nat) : K := ⟨(powBySquaring n a n 1).lane⟩

instance : Pow K Nat := ⟨K.pow⟩

/-- `a^(2^k)`, by `k` squarings. -/
def K.powTwoPow (a : K) : Nat → K
  | 0 => a
  | k + 1 => K.powTwoPow (a * a) k

/-- The inverse, `a^(2^64 - 2)` (Fermat), and `0` at `0`, computed by Itoh and Tsujii's addition
chain: with `u_n = a^(2^n - 1)`, `u_(m+n) = u_m^(2^n) · u_n` climbs from `u_1 = a` to `u_63`, and
`a^(2^64 - 2) = u_63^2`. -/
def K.inv (a : K) : K :=
  if a = 0 then 0 else
    let u1 := a
    let u2 := K.powTwoPow u1 1 * u1
    let u3 := K.powTwoPow u2 1 * u1
    let u6 := K.powTwoPow u3 3 * u3
    let u7 := K.powTwoPow u6 1 * u1
    let u14 := K.powTwoPow u7 7 * u7
    let u15 := K.powTwoPow u14 1 * u1
    let u30 := K.powTwoPow u15 15 * u15
    let u31 := K.powTwoPow u30 1 * u1
    let u62 := K.powTwoPow u31 31 * u31
    let u63 := K.powTwoPow u62 1 * u1
    u63 * u63

instance : Inv K := ⟨K.inv⟩

/-- Decode a polynomial-basis word, reducing its integer representation modulo `2^64`. -/
def K.ofBits (n : Nat) : K := ⟨UInt64.ofNat n⟩

/-- `g = x`, the word `0x2`. Its order `2^64 - 1` is proved (`orderOf_g`), not assumed. -/
def g : K := K.ofBits 0x2

/-! ## `E` and its limbs -/

/-- `E = K[y]/(y^3 + y + 1)`: the word `c0 + c1·y + c2·y^2`. -/
structure E where
  /-- The word `c0 + c1·y + c2·y^2`. -/
  ofLimbs ::
  /-- The coefficient of `y^0`. -/
  c0 : K
  /-- The coefficient of `y^1`. -/
  c1 : K
  /-- The coefficient of `y^2`. -/
  c2 : K
  deriving DecidableEq, Inhabited

/-- Limb `i` of a word: the coefficient of `y^i`. -/
def E.limb (x : E) (i : Fin 3) : K := if i = 0 then x.c0 else if i = 1 then x.c1 else x.c2

/-! ## `E`'s arithmetic

Named definitions, so that unfolding one never runs a loop on a symbolic word. -/

/-- The embedding `K ↪ E` as the `y^0` limb. -/
def ofK (a : K) : E := ⟨a, 0, 0⟩

/-- `0` of `E`. -/
def E.zero : E := ⟨0, 0, 0⟩

/-- `1` of `E`. -/
def E.one : E := ⟨1, 0, 0⟩

/-- The sum, limb by limb. -/
def E.add (x y : E) : E := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩

/-- The product: the coefficients `d0, ..., d4` of `y^0, ..., y^4`, then `y^3 = y + 1` and
`y^4 = y^2 + y` fold `d3` and `d4` back: `c0 = d0 + d3`, `c1 = d1 + d3 + d4`, `c2 = d2 + d4`. -/
def E.mul (x y : E) : E :=
  let d0 := x.c0 * y.c0
  let d1 := x.c0 * y.c1 + x.c1 * y.c0
  let d2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0
  let d3 := x.c1 * y.c2 + x.c2 * y.c1
  let d4 := x.c2 * y.c2
  ⟨d0 + d3, d1 + d3 + d4, d2 + d4⟩

instance : Zero E := ⟨E.zero⟩
instance : One E := ⟨E.one⟩
instance : Add E := ⟨E.add⟩

/-- In characteristic two, `-x = x`. -/
instance : Neg E := ⟨fun x ↦ x⟩

/-- In characteristic two, `x - y = x + y`. -/
instance : Sub E := ⟨fun x y ↦ x + y⟩

instance : Mul E := ⟨E.mul⟩

/-- Powers by squaring. -/
def E.pow (x : E) (n : Nat) : E := powBySquaring n x n 1

instance : Pow E Nat := ⟨E.pow⟩

/-- The Frobenius `x ↦ x^(2^64)`: it fixes `K` and sends `y` to `y^2`, so
`c0 + c1·y + c2·y^2 ↦ c0 + c2·y + (c1 + c2)·y^2`. -/
def E.frobenius (x : E) : E := ⟨x.c0, x.c2, x.c1 + x.c2⟩

/-- The inverse by the norm to `K`: with `m = σ(x)·σ²(x)` the product of `x`'s two conjugates,
`x·m` lies in `K`, and `x⁻¹ = m · (x·m)⁻¹`; `0⁻¹ = 0`. -/
def E.inv (x : E) : E :=
  let s := E.frobenius x
  let m := s * E.frobenius s
  let n := (x * m).c0⁻¹
  ⟨m.c0 * n, m.c1 * n, m.c2 * n⟩

instance : Inv E := ⟨E.inv⟩

/-- A word lies in `K`: its `y` and `y^2` limbs are zero. -/
def IsInK (x : E) : Prop := x.limb 1 = 0 ∧ x.limb 2 = 0

instance : DecidablePred IsInK :=
  fun x ↦ inferInstanceAs (Decidable (x.limb 1 = 0 ∧ x.limb 2 = 0))

abbrev addressOfIndex (i : Nat) : K := g ^ i

/-- The eight little-endian bytes of a `K` word. -/
def K.toBytes (a : K) : List UInt8 := Protocol.KeccakHash.wordBytes a.lane

/-- The 24 bytes of an `E` word: its three limbs' bytes, `y^0` first. -/
def E.toBytes (x : E) : List UInt8 :=
  K.toBytes (x.limb 0) ++ K.toBytes (x.limb 1) ++ K.toBytes (x.limb 2)

/-- The `E` word whose first bytes are `bytes` and whose others are zero: `E.toBytes`'s inverse on
`24` bytes. Bytes past the first `24` are not read. -/
def E.ofBytes (bytes : List UInt8) : E :=
  let limb := fun i ↦ K.ofLane (Protocol.KeccakHash.littleEndianLane bytes i)
  E.ofLimbs (limb 0) (limb 1) (limb 2)

end LeanVM.Parameters

namespace LeanVM.Protocol.KeccakHash

open LeanVM.Parameters LeanVM.Semantics

/-- A digest as the two field elements a transcript carries it in, its 128-bit halves with a zero
top limb, `E(w0, w1, 0)`, `E(w2, w3, 0)`. -/
def digestHalves (digest : Digest256) : E × E :=
  (E.ofLimbs (K.ofLane digest[0]) (K.ofLane digest[1]) 0,
    E.ofLimbs (K.ofLane digest[2]) (K.ofLane digest[3]) 0)

def digestCells (digest : Digest256) : List E := [(digestHalves digest).1, (digestHalves digest).2]

end LeanVM.Protocol.KeccakHash

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters

def eOfNat (n : Nat) : E := ofK (K.ofBits n)

/-- The generator `x` whose powers index the bytecode and the memory: `g` in limb `0`. -/
def gen : E := eOfNat 2

end LeanVM.Protocol.Verifier

end
