module

public import NativeRustcArm.XmssVerify.Codeword.Number

/-!
# The digits as the loop `b7` computes them

`digitSym t` of a byte `b` is `digit`'s `t`-th digit of `b`, its most significant first:
`b >> 6`, `(b >> 4) & 3`, `(b >> 2) & 3`, `b & 3` (`byteOf_digitSym`, checked on the 256 bytes,
`digitOp_byte`). The loop reads the digest's byte `j` at `4744 + j` (`load_digest_byte`).
-/

namespace NativeRustcArm.XmssVerifyProof.Codeword

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym

@[expose] public section

/-- Digit `i` of the digest `d`, as `digits` computes it. -/
def digit (d : List UInt8) (i : Nat) : UInt8 := (d.getD (i / 4) 0 >>> (6 - 2 * (i % 4)).toUInt8) &&& 3

/-- The first `n` digits of `d`. -/
def digitsPre (d : List UInt8) (n : Nat) : List UInt8 := (List.range n).map (digit d)

/-- `digitSym t` on values. -/
def digitOp (t : Nat) (x : BitVec 64) : BitVec 64 :=
  match t with
  | 0 => UnOp.apply (.ubfm 6 31) .W32 x
  | 1 => UnOp.apply (.ubfm 4 5) .W32 x
  | 2 => UnOp.apply (.ubfm 2 3) .W32 x
  | _ => BinOp.apply .and .W32 x (BitVec.ofNat 64 3)

end

public section

theorem length_digitsPre (d : List UInt8) (n : Nat) : (digitsPre d n).length = n := by
  simp [digitsPre]

theorem digitsPre_succ (d : List UInt8) (j : Nat) : digitsPre d (4 * (j + 1)) =
    digitsPre d (4 * j) ++ (List.range 4).map fun t ↦ digit d (4 * j + t) := by
  rw [digitsPre, show 4 * (j + 1) = 4 * j + 4 by ring, List.range_add, List.map_append,
    List.map_map]
  rfl

/-- All the digits. -/
theorem digitsPre_72 (d : List UInt8) : digitsPre d 72 = digits d := rfl

/-- **The four digits of a byte**, checked on the 256 bytes. -/
theorem digitOp_byte : ∀ t < 4, ∀ n < 256,
    byteOf (digitOp t (BitVec.ofNat 64 n)) 0 = (UInt8.ofNat n >>> (6 - 2 * t).toUInt8) &&& 3 := by
  decide +kernel

theorem eval_digitSym [Labels] (env : Env) (t : Nat) (b : Sym) :
    (digitSym t b).eval env = digitOp t (b.eval env) := by
  match t with
  | 0 | 1 | 2 => rfl
  | _ + 3 => rfl

/-- **Digit `t` of the byte `b`** as the loop computes it. -/
theorem byteOf_digitSym [Labels] (env : Env) {L : Sym} {b : UInt8}
    (hL : L.eval env = BitVec.ofNat 64 b.toNat) {t : Nat} (ht : t < 4) :
    byteOf ((digitSym t L).eval env) 0 = (b >>> (6 - 2 * t).toUInt8) &&& 3 := by
  rw [eval_digitSym, hL, digitOp_byte t ht _ b.toNat_lt, UInt8.ofNat_toNat]

/-- **The digest's byte `j`**, as the loop loads it. -/
theorem load_digest_byte (r : Run) {m : MachineData} (h : BytesAt m.dmem (r.off 4744) r.digest)
    {j : Nat} (hj : j < 32) :
    (r.env m).load 0 (4744 + j) 1 = BitVec.ofNat 64 (r.digest.getD j 0).toNat := by
  have hl := length_digest r
  apply BitVec.eq_of_toNat_eq
  rw [toNat_load_digest r h (by omega) (by omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := (r.digest.getD j 0).toNat_lt; omega),
    List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  simp [leNat]

end

end NativeRustcArm.XmssVerifyProof.Codeword
