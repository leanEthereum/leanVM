module

public import LeanVM.Parameters.Field
public import Bridge.NativeVm.Model.Field.ScaledParams

/-!
# The model's field arithmetic

`K` and `E` on machine words, as the native code computes them: a `K` element is its lane
(`K.ofLane`, `K.lane`), an `E` element its three limb lanes (`EW`, `EW.toE`). `kmul` is the
statement's product of the lanes (`K.mul`), which `field.rs` computes by integer multiplication;
`ksquare` is `kmul a a`, which `field.rs` computes by spreading the bits. `mulX` is the product by
`g = x`, `kpow` square-and-multiply, `kinv` the power `2^64 - 2` (`0 ↦ 0`, as `K`'s inverse).
`E`'s sum is the limbs' `xor`. Its product and square fold `y³ = y + 1` and `y⁴ = y² + y`.

`Scaled` is `field.rs`'s product by one fixed `r`: tables of `r·x^(6j)·y^t·n` for every window
value `n`, so that a product is the sum of one entry per six bits of the other operand's limbs
(`Scaled.mul_fill`, `NativeVm.Field.Scaled`). `eqKernelScaled` is `eqKernel` with the products of
its long levels by such tables.

`EW`'s boolean equality is lawful at the model boundary, independently of field equivalence.
-/

@[expose] public section

namespace NativeVm.Model

open LeanVM.Parameters

/-! ## `K` on lanes -/

/-- `t · x` in `K`: shift left, and fold the bit shifted out by `x^64 = x^4 + x^3 + x + 1`
(`times_x`). -/
def mulX (t : UInt64) : UInt64 := (t <<< 1) ^^^ (((0 : UInt64) - (t >>> 63)) &&& 0x1B)

/-- The product in `K` (`kmul`): the statement's product of the lanes. -/
def kmul (a b : UInt64) : UInt64 := (K.ofLane a * K.ofLane b).lane

/-- `ksquare`: `kmul a a`. -/
def ksquare (a : UInt64) : UInt64 := kmul a a

theorem ksquare_eq (a : UInt64) : ksquare a = kmul a a := rfl

theorem kmul_comm (a b : UInt64) : kmul a b = kmul b a := by
  rw [kmul, kmul, mul_comm]

/-- The loop of `kpow`: `acc · base^n`, `fuel` bounding the bits of `n`. -/
def kpowAux : (fuel : Nat) → (base acc : UInt64) → (n : Nat) → UInt64
  | 0, _, acc, _ => acc
  | fuel + 1, base, acc, n =>
    if n = 0 then acc
    else kpowAux fuel (ksquare base) (if n % 2 = 1 then kmul acc base else acc) (n / 2)

/-- `a^n` in `K`, by square-and-multiply from the low bit. -/
def kpow (a : UInt64) (n : Nat) : UInt64 := kpowAux (n.log2 + 1) a 1 n

/-- `a⁻¹` in `K` as `a^(2^64 - 2)`, `0` at `0`. -/
def kinv (a : UInt64) : UInt64 := kpow a (2 ^ 64 - 2)

/-- `g^n` as a lane. -/
def gpowK (n : Nat) : UInt64 := kpow 2 n

/-! ## `E` on triples of lanes -/

/-- An `E` element as its three limb lanes, limb `0` first. -/
structure EW where
  c0 : UInt64
  c1 : UInt64
  c2 : UInt64
  deriving Inhabited, BEq, DecidableEq, Repr

instance : LawfulBEq EW where
  eq_of_beq {a b} h := by
    rcases a with ⟨a0, a1, a2⟩
    rcases b with ⟨b0, b1, b2⟩
    simp_all [BEq.beq, instBEqEW.beq]
  rfl {a} := by
    rcases a with ⟨a0, a1, a2⟩
    simp [BEq.beq, instBEqEW.beq]

namespace EW

/-- The element the lanes encode. -/
def toE (x : EW) : E := E.ofLimbs (K.ofLane x.c0) (K.ofLane x.c1) (K.ofLane x.c2)

/-- The lanes of an element. -/
def ofE (x : E) : EW := ⟨(x.limb 0).lane, (x.limb 1).lane, (x.limb 2).lane⟩

/-- A `K` lane in limb `0`. -/
def ofK (a : UInt64) : EW := ⟨a, 0, 0⟩

/-- The word `n` in limb `0` (`eOfNat`). -/
def ofNat (n : Nat) : EW := ofK n.toUInt64

instance : OfNat EW 0 := ⟨ofK 0⟩
instance : OfNat EW 1 := ⟨ofK 1⟩

/-- The sum: the limbs' `xor`. -/
def add (a b : EW) : EW := ⟨a.c0 ^^^ b.c0, a.c1 ^^^ b.c1, a.c2 ^^^ b.c2⟩

/-- The product: fold the coefficients of `y³` and `y⁴` using `y³ = y + 1`. -/
def mul (a b : EW) : EW :=
  let d0 := kmul a.c0 b.c0
  let d1 := kmul a.c0 b.c1 ^^^ kmul a.c1 b.c0
  let d2 := kmul a.c0 b.c2 ^^^ kmul a.c1 b.c1 ^^^ kmul a.c2 b.c0
  let d3 := kmul a.c1 b.c2 ^^^ kmul a.c2 b.c1
  let d4 := kmul a.c2 b.c2
  ⟨d0 ^^^ d3, d1 ^^^ d3 ^^^ d4, d2 ^^^ d4⟩

instance : Add EW := ⟨add⟩
instance : Mul EW := ⟨mul⟩

/-- The product by a `K` lane, limb by limb. -/
def scale (k : UInt64) (x : EW) : EW := ⟨kmul k x.c0, kmul k x.c1, kmul k x.c2⟩

/-- `EW::square`: square each limb, then fold `y⁴ = y² + y`. -/
def square (x : EW) : EW :=
  let s2 := ksquare x.c2
  ⟨ksquare x.c0, s2, ksquare x.c1 ^^^ s2⟩

/-- **The square is the product by itself.** -/
theorem square_eq (x : EW) : x.square = x * x := by
  have h02 : kmul x.c0 x.c2 ^^^ kmul x.c1 x.c1 ^^^ kmul x.c2 x.c0 = kmul x.c1 x.c1 := by
    rw [kmul_comm x.c2 x.c0, UInt64.xor_comm (kmul x.c0 x.c2) (kmul x.c1 x.c1),
      UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]
  show (⟨_, _, _⟩ : EW) = ⟨_, _, _⟩
  simp only [ksquare_eq, h02, kmul_comm x.c1 x.c0, kmul_comm x.c2 x.c1,
    UInt64.xor_self, UInt64.zero_xor, UInt64.xor_zero]

/-- `x^(2^k)`: `k` squarings. -/
def sqIter : Nat → EW → EW
  | 0, x => x
  | k + 1, x => sqIter k x.square

/-- `times_x` on each limb: the product by `x`. -/
def timesX (p : EW) : EW := ⟨mulX p.c0, mulX p.c1, mulX p.c2⟩

/-- The product by `y`: fold the high limb using `y³ = y + 1`. -/
def timesY (p : EW) : EW := ⟨p.c2, p.c0 ^^^ p.c2, p.c1⟩

end EW

/-- `GEN`, `g` in limb `0`. -/
def gen : EW := EW.ofK 2

/-- `gpow(index)`: `g^index` in limb `0`. -/
def gpow (index : Nat) : EW := EW.ofK (gpowK index)

/-! ## Arrays of `E` (`multilinear.rs`, `field.rs`)

Each is the function of the same name in `Statement/Verifier/Multilinear.lean` on arrays, in its loop
order. -/

/-- `sumE`. -/
def sumE (values : Array EW) : EW := values.foldl (· + ·) 0

/-- `prodE`. -/
def prodE (values : Array EW) : EW := values.foldl (· * ·) 1

/-- `powers`: `1, base, base², …`, `count` terms. -/
def powers (base : EW) (count : Nat) : Array EW :=
  ((List.range count).foldl (fun (acc : Array EW × EW) _ ↦ (acc.1.push acc.2, acc.2 * base))
    (#[], 1)).1

/-- `eqKernel`: the `2^|point|` equality weights, the first coordinate the lowest bit. -/
def eqKernel (point : Array EW) : Array EW :=
  point.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) #[1]

/-! ## The product by one scalar (`Scaled`) -/

/-- `SCALED_LOG`: the log of the products by one scalar from which a table pays. -/
def scaledLog : Nat := 8

/-- `Scaled`: the tables of the products by one `r`, in ascending limb order. -/
structure Scaled where
  tables : Array (Array EW)
  deriving Inhabited

namespace Scaled

/-- One window's table from `power` (`r·y^t·x^(6j)`): entry `n` the sum of `power·x^b` over the set
bits `b` of `n`, each bit doubling the table; and `power·x^6`, the next window's. -/
def window (power : EW) : Array EW × EW :=
  (List.range scaledWindow).foldl
    (fun (acc : Array EW × EW) _ ↦ (acc.1 ++ acc.1.map (· + acc.2), acc.2.timesX)) (#[0], power)

/-- A limb's tables, its windows ascending, from `power`. -/
def limb (power : EW) : Array (Array EW) :=
  ((List.range scaledWindows).foldl (fun (acc : Array (Array EW) × EW) _ ↦
    let (table, power) := window acc.2
    (acc.1.push table, power)) (#[], power)).1

/-- `Scaled::fill`: the tables of `r`. -/
def fill (r : EW) : Scaled := ⟨limb r ++ limb r.timesY ++ limb r.timesY.timesY⟩

/-- The window of `a`'s limb `c` that table `j` of its limb reads. -/
def windowOf (c : UInt64) (j : Nat) : Nat := ((c >>> (scaledWindow * j).toUInt64) % 64).toNat

/-- `Scaled::mul`: one entry per window of `a`'s limbs. -/
def mul (s : Scaled) (a : EW) : EW :=
  (List.range scaledWindows).foldl (fun product j ↦
    product + (s.tables.getD j #[]).getD (windowOf a.c0 j) 0 +
      (s.tables.getD (scaledWindows + j) #[]).getD (windowOf a.c1 j) 0 +
      (s.tables.getD (2 * scaledWindows + j) #[]).getD (windowOf a.c2 j) 0) 0

end Scaled

/-- `eqKernelScaled`: `eqKernel`, the levels past the first `scaledLog` computing their products by
`Scaled.fill` of their coordinate. -/
def eqKernelScaled (point : Array EW) : Array EW :=
  let plain := min point.size scaledLog
  (point.extract plain point.size).foldl (fun out r ↦
    let s := Scaled.fill r
    out.map (fun lo ↦ lo + s.mul lo) ++ out.map s.mul) (eqKernel (point.extract 0 plain))

/-- `foldPairs`: adjacent pairs `(a, b)` become `a·(1 + r) + b·r`. -/
def foldPairs (r : EW) (cur : Array EW) : Array EW :=
  (Array.range (cur.size / 2)).map fun i ↦ cur[2 * i]! * (1 + r) + cur[2 * i + 1]! * r

/-- `multilinearEval`. -/
def multilinearEval (mle point : Array EW) : EW :=
  (point.foldl (fun cur r ↦ foldPairs r cur) mle).getD 0 0

/-- `eqEval`: `Π (1 + x + y)` over the common length. -/
def eqEval (left right : Array EW) : EW :=
  (Array.zipWith (fun x z ↦ 1 + x + z) left right).foldl (· * ·) 1

/-- `dot`: `Σ x·y` over the common length. -/
def dot (left right : Array EW) : EW :=
  (Array.zipWith (· * ·) left right).foldl (· + ·) 0

/-- `paddingWeight`: the multilinear extension of `[z ≥ n]`, from the low bit. -/
def paddingWeight (point : Array EW) (n : Nat) : EW :=
  (1 + EW.ofNat ((n >>> point.size) % 2)) *
    (point.zipIdx.foldl (fun pad (r, k) ↦
      let b := EW.ofNat ((n >>> k) % 2)
      (1 + b) * r + (1 + b + r) * pad) 1)

/-- The loop of `indexMle`. -/
def indexMleFrom (generatorPower : EW) (point : Array EW) : EW :=
  (point.foldl (fun (acc : EW × EW) r ↦ (acc.1 * (1 + r * (1 + acc.2)), acc.2.square))
    (1, generatorPower)).1

/-- `indexMle`: `Π (1 + r_i·(1 + g^(2^i)))`. -/
def indexMle (point : Array EW) : EW := indexMleFrom gen point

/-- `polyEval`: Horner's rule, constant first. -/
def polyEval (coefficients : Array EW) (point : EW) : EW :=
  coefficients.foldr (fun c acc ↦ acc * point + c) 0

/-- `selectorPoint`: the low `length` bits of `selector`, lowest first. -/
def selectorPoint (selector length : Nat) : Array EW :=
  (Array.range length).map fun bit ↦ EW.ofNat ((selector >>> bit) % 2)

end NativeVm.Model
