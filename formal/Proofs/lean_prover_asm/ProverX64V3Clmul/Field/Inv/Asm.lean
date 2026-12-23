module

public import ProverX64V3Clmul.Pool.GPowers.SeedModel

/-!
# `F64::inv`'s operations as the code writes them

rustc inlines `F64::square` and `impl Mul for F64` into `F64::inv` as it does into `g_powers`'s
seed loop (`ProverX64V3Clmul.Pool.GPowers.SeedModel`):

- the square `sqP`: `pdep` of the word's two halves on the even bits (`evenBits`, the mask the code
  loads into R14), then `sqAsm`'s shifts and `xor`s; it is `square64` (`sqP_eq`);
- the product `mulAsm`, one carry-less product, a second of its high word by `27`, and the lookup of
  that one's high word in `.LCPI747_0`; it is `mul64` (`mulAsm_eq`).

`sqPN v n`, `n` squarings, is `sqN v n` (`sqPN_eq`).
-/

namespace ProverX64V3Clmul.Field.Inv

open ProverAsm.FieldE ProverX64V3Clmul.Pool.GPowers

@[expose] public section

/-- `F64::square` as the code writes it. -/
def sqP (x : BitVec 64) : BitVec 64 :=
  sqAsm (BitVec.pdep x evenBits) (BitVec.pdep (x >>> 32) evenBits)

/-- `n` squarings as the code writes them. -/
def sqPN (v : BitVec 64) : Nat → BitVec 64
  | 0 => v
  | n + 1 => sqP (sqPN v n)

end

public section

/-- **The code's square is `F64::square`.** -/
theorem sqP_eq (x : BitVec 64) : sqP x = square64 x := sqAsm_eq x

/-- **The code's `n` squarings are `sq(v, n)`.** -/
theorem sqPN_eq (v : BitVec 64) (n : Nat) : sqPN v n = sqN v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sqPN, ih, sqP_eq, sqN, sqN, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil]

end

end ProverX64V3Clmul.Field.Inv
