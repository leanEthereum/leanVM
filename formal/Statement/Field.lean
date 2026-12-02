module

public import Statement.Keccak
-- Its `@[csimp]` lemma compiles Keccak-f[1600] scalar wherever the statement's definitions are compiled.
public import Statement.Fast.Keccak

/-!
# The fields

`K = GF(2^64)`, `E = GF(2^128)` and the generator `g` of leanVM (specification §2,
`doc/leanvm/body/02-vm-specification.tex`), on machine words:

```text
K = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)      a 64-bit lane, bit i the coefficient of x^i
E = K[y]/(y^2 + x·y + 1)                     two K limbs, limb i the coefficient of y^i
g = x                                        a generator of K^× (order 2^64 - 1)
```

`K` adds by `xor` and multiplies by the carry-less product of the lanes reduced by
`x^64 = x^4 + x^3 + x + 1`; `E` multiplies by `y^2 = x·y + 1` (characteristic two). Both invert
by Fermat, `a⁻¹ = a^(|F| - 2)`, which sends `0` to `0`, `K` by Itoh and Tsujii's chain.
Negation is the identity and subtraction is addition. Wire words go through `K.ofBits`. Then the
field encodings of Keccak: a lane as a `K` word, a `K` word as bytes, and a digest as two `E`
elements.

These are the operations only. That they make fields, and that `y^2 + x·y + 1` is irreducible
over `K`, is proved outside the statement (`common`), by ring isomorphisms with CompPoly's `BF64`
and its degree-two extension.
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

instance : Zero K := ⟨⟨0⟩⟩
instance : One K := ⟨⟨1⟩⟩

/-- The sum: the lanes' `xor`. -/
def K.add (a b : K) : K := ⟨a.lane ^^^ b.lane⟩

instance : Add K := ⟨K.add⟩

/-- In characteristic two, `-a = a`. -/
instance : Neg K := ⟨fun a ↦ a⟩

/-- In characteristic two, `a - b = a + b`. -/
instance : Sub K := ⟨fun a b ↦ a + b⟩

/-- The product: the carry-less product of the lanes, reduced. -/
def K.mul (a b : K) : K :=
  let p := K.clmul 64 a.lane 0 b.lane 0 0
  ⟨K.reduce p.1 p.2⟩

instance : Mul K := ⟨K.mul⟩

/-- Powers by squaring. The word is rebuilt from its lane, the same element, so that unfolding a
power stops at the constructor rather than running the squarings. -/
def K.pow (a : K) (n : Nat) : K := ⟨(powBySquaring n a n 1).lane⟩

instance : Pow K Nat := ⟨K.pow⟩

/-- `a^(2^k)`, by `k` squarings. -/
def K.powTwoPow (a : K) : Nat → K
  | 0 => a
  | k + 1 => K.powTwoPow (a * a) k

/-- The inverse by Fermat, `a^(2^64 - 2)` (`0⁻¹ = 0`), by Itoh and Tsujii's chain: with
`u_n = a^(2^n - 1)`, `u_(m+n) = u_m^(2^n) · u_n` climbs from `u_1 = a` to `u_63`, and
`a^(2^64 - 2) = u_63^2`. The chain is the definition, not the power, because the extractor's
compiled code runs it (its price, `kInv`). -/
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

/-- `E = K[y]/(y^2 + x·y + 1)`: the word `c0 + c1·y`. -/
structure E where
  /-- The word `c0 + c1·y`. -/
  ofLimbs ::
  /-- The coefficient of `y^0`. -/
  c0 : K
  /-- The coefficient of `y^1`. -/
  c1 : K
  deriving Inhabited

/-- Limb `i` of a word: the coefficient of `y^i`. -/
def E.limb (x : E) (i : Fin 2) : K := if i = 0 then x.c0 else x.c1

end LeanVM.Parameters

end

/-! ## `E`'s arithmetic

Named definitions, each unfolding to a constructor or to a test on its argument, so that
elaboration never runs a loop on a word of `E` it holds symbolically. `Common.FieldBridge`
states their defining equations. -/

@[expose] public section

namespace LeanVM.Parameters

/-- The embedding `K ↪ E` as the `y^0` limb. -/
def ofK (a : K) : E := ⟨a, 0⟩

/-- `0` of `E`. -/
def E.zero : E := ⟨0, 0⟩

/-- `1` of `E`. -/
def E.one : E := ⟨1, 0⟩

/-- The sum, limb by limb. -/
def E.add (x y : E) : E := ⟨x.c0 + y.c0, x.c1 + y.c1⟩

/-- The product, `y^2` reduced to `x·y + 1`:
`(a0 + a1·y)(b0 + b1·y) = a0·b0 + a1·b1 + (a0·b1 + a1·b0 + a1·b1·x)·y`. -/
def E.mul (x y : E) : E :=
  let c := x.c1 * y.c1
  ⟨x.c0 * y.c0 + c, x.c0 * y.c1 + x.c1 * y.c0 + c * g⟩

/-- Powers by squaring. -/
def E.pow (x : E) (n : Nat) : E := @powBySquaring E ⟨E.mul⟩ n x n E.one

/-- The inverse by Fermat, `x^(2^128 - 2)`, and `0⁻¹ = 0`. -/
def E.inv (x : E) : E := if x.c0 = 0 ∧ x.c1 = 0 then E.zero else E.pow x (2 ^ 128 - 2)

/-- Equality of words: of their limbs. -/
def E.decEq : DecidableEq E := fun x y ↦
  if h : x.c0 = y.c0 ∧ x.c1 = y.c1 then
    isTrue (by cases x; cases y; cases h.1; cases h.2; rfl)
  else isFalse (fun e ↦ h (by cases e; exact ⟨rfl, rfl⟩))

end LeanVM.Parameters

end

@[expose] public section

namespace LeanVM.Parameters

instance : DecidableEq E := E.decEq
instance : Zero E := ⟨E.zero⟩
instance : One E := ⟨E.one⟩
instance : Add E := ⟨E.add⟩

/-- In characteristic two, `-x = x`. -/
instance : Neg E := ⟨fun x ↦ x⟩

/-- In characteristic two, `x - y = x + y`. -/
instance : Sub E := ⟨fun x y ↦ x + y⟩

instance : Mul E := ⟨E.mul⟩
instance : Pow E Nat := ⟨E.pow⟩
instance : Inv E := ⟨E.inv⟩

/-- A word lies in `K`: its `y` limb is zero. -/
def IsInK (x : E) : Prop := x.limb 1 = 0

instance : DecidablePred IsInK :=
  fun x ↦ inferInstanceAs (Decidable (x.limb 1 = 0))

/-- Exponent addressing: index `i` is the address `g ^ i`. -/
abbrev addressOfIndex (i : Nat) : K := g ^ i

end LeanVM.Parameters

namespace LeanVM.Protocol.KeccakHash

open LeanVM.Parameters LeanVM.Semantics

/-- The eight little-endian bytes of a `K` word. -/
def _root_.LeanVM.Parameters.K.toBytes (a : K) : List UInt8 := wordBytes a.lane

/-- The 16 bytes of an `E` word: its two limbs' bytes, `y^0` first. -/
def _root_.LeanVM.Parameters.E.toBytes (x : E) : List UInt8 :=
  K.toBytes (x.limb 0) ++ K.toBytes (x.limb 1)

/-- A digest as the two field elements a transcript carries it in, its 128-bit halves
`E(w0, w1)`, `E(w2, w3)`. -/
def digestHalves (digest : Digest256) : E × E :=
  (E.ofLimbs (K.ofLane digest[0]) (K.ofLane digest[1]),
    E.ofLimbs (K.ofLane digest[2]) (K.ofLane digest[3]))

/-- A digest's two cells, `digestHalves`'s. -/
def digestCells (digest : Digest256) : List E := [(digestHalves digest).1, (digestHalves digest).2]

/-- The digest two field elements encode, the inverse of `digestHalves`. -/
def digestFromHalves (halves : E × E) : Digest256 :=
  #v[(halves.1.limb 0).lane, (halves.1.limb 1).lane, (halves.2.limb 0).lane,
    (halves.2.limb 1).lane]

end LeanVM.Protocol.KeccakHash

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters

/-- The 64-bit word `n` in limb `0`. -/
def eOfNat (n : Nat) : E := ofK (K.ofBits n)

/-- The generator `x` whose powers index the bytecode and the memory: `g` in limb `0`. -/
def gen : E := eOfNat 2

end LeanVM.Protocol.Verifier

end
