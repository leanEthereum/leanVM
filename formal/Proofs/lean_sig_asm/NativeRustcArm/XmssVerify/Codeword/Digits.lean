module

public import NativeRustcArm.XmssVerify.Codeword.Exec
public import NativeRustc.Digest

/-!
# The digits as the loop `b6` computes them, and their sum

`digitSym t` of a byte `b` is `digit`'s `t`-th digit of `b`, its most significant first:
`b >> 6`, `(b >> 4) & 3`, `(b >> 2) & 3`, `b & 3` (`byteOf_digitSym`, checked on the 256 bytes,
`digitOp_byte`). The loop reads the digest's byte `j` at `6168 + j` (`load_digest_byte`).

`b7`'s sum is a tree of 64-bit additions of the 80 digits' loads in some order (`leaves`): its
value is the sum of the digits when it does not wrap (`toNat_eval_leaves`), and the 80 digits' sum
is at most `80 * 255` (`eval_sum`).
-/

namespace NativeRustcArm.XmssVerifyProof.Codeword

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss NativeRustcArm.Sym Native.Keccak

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

/-- The sum of the values of the symbolic values `l`. -/
def sumNat [Kraken.Labels] (env : Env) (l : List Sym) : Nat := (l.map fun s ↦ (s.eval env).toNat).sum

end

public section

theorem length_digitsPre (d : List UInt8) (n : Nat) : (digitsPre d n).length = n := by
  simp [digitsPre]

theorem digitsPre_succ (d : List UInt8) (j : Nat) : digitsPre d (4 * (j + 1)) =
    digitsPre d (4 * j) ++ (List.range 4).map fun t ↦ digit d (4 * j + t) := by
  rw [digitsPre, show 4 * (j + 1) = 4 * j + 4 by ring, List.range_add, List.map_append,
    List.map_map]
  rfl

/-- **The four digits of a byte**, checked on the 256 bytes. -/
theorem digitOp_byte : ∀ t < 4, ∀ n < 256,
    byteOf (digitOp t (BitVec.ofNat 64 n)) 0 = (UInt8.ofNat n >>> (6 - 2 * t).toUInt8) &&& 3 := by
  decide +kernel

theorem eval_digitSym [Kraken.Labels] (env : Env) (t : Nat) (b : Sym) :
    (digitSym t b).eval env = digitOp t (b.eval env) := by
  match t with
  | 0 | 1 | 2 => rfl
  | _ + 3 => rfl

/-- **Digit `t` of the byte `b`** as the loop computes it. -/
theorem byteOf_digitSym [Kraken.Labels] (env : Env) {L : Sym} {b : UInt8}
    (hL : L.eval env = BitVec.ofNat 64 b.toNat) {t : Nat} (ht : t < 4) :
    byteOf ((digitSym t L).eval env) 0 = (b >>> (6 - 2 * t).toUInt8) &&& 3 := by
  rw [eval_digitSym, hL, digitOp_byte t ht _ b.toNat_lt, UInt8.ofNat_toNat]

/-- A loaded word's value: the little-endian number of its bytes. -/
theorem toNat_ofInt_ofBytes_le {bs : List UInt8} (hn : bs.length ≤ 8) :
    (BitVec.ofInt 64 (Int.ofBytes bs)).toNat = leNat bs := by
  have := Sym.toNat_ofInt_ofBytes bs hn
  rw [Sym.ofBytes_natCast, natOfBytes_eq_leNat] at this ⊢
  exact_mod_cast this

/-- **A byte of a loaded range**: the load of the one byte `a + j` of the bytes `bs` at `a` is
that byte. -/
theorem load_byte [Kraken.Labels] (env : Env) {a : Nat} {bs : List UInt8}
    (h : BytesAt env.mem0 (env.base 0 + BitVec.ofNat 64 a) bs) {j : Nat} (hj : j < bs.length) :
    (Sym.load 0 (a + j) 1).eval env = BitVec.ofNat 64 (bs.getD j 0).toNat := by
  have hb : BytesAt env.mem0 (env.base 0 + BitVec.ofNat 64 (a + j)) [bs.getD j 0] := by
    intro i hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.ofNat_add,
      ← BitVec.add_assoc]
    have := h j hj
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using this
  show Env.load env 0 (a + j) 1 = _
  rw [Env.load_of_bytesAt (n := 1) rfl hb]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ofInt_ofBytes_le (by simp), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := (bs.getD j 0).toNat_lt; omega)]
  simp [leNat]

/-- A byte's number is below 256, so a sum of bytes is below 255 times their count. -/
theorem sum_toNat_le (ds : List UInt8) : (ds.map UInt8.toNat).sum ≤ 255 * ds.length := by
  induction ds with
  | nil => rfl
  | cons x xs ih =>
    have := x.toNat_lt
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

section
variable [Kraken.Labels]

/-- **A sum of additions is the sum of its leaves** when it does not wrap. -/
theorem toNat_eval_leaves (env : Env) (t : Sym) (h : sumNat env (leaves t) < 2 ^ 64) :
    (t.eval env).toNat = sumNat env (leaves t) := by
  fun_induction leaves t with
  | case1 a b iha ihb =>
    simp only [sumNat, List.map_append, List.sum_append] at h iha ihb ⊢
    rw [Sym.eval]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add]
    rw [iha (by omega), ihb (by omega)]
    exact Nat.mod_eq_of_lt h
  | case2 s hs => simp [sumNat]

/-- **The sum of the 80 digits' loads in some order** is the sum of the digits `ds` at the
buffer. -/
theorem eval_sum (env : Env) {t : Sym} (ht : (leaves t).isPerm digitLoads = true) {ds : List UInt8}
    (h : BytesAt env.mem0 (env.base 0 + BitVec.ofNat 64 digitsAt) ds) (hl : ds.length = 80) :
    (t.eval env).toNat = (ds.map UInt8.toNat).sum := by
  have hperm : (leaves t).Perm digitLoads := List.isPerm_iff.mp ht
  have hs : sumNat env (leaves t) = (ds.map UInt8.toNat).sum := by
    rw [sumNat, hperm.map _ |>.sum_eq, digitLoads, List.map_map]
    have : ∀ i ∈ List.range 80,
        ((fun s : Sym ↦ (s.eval env).toNat) ∘ fun i ↦ Sym.load 0 (digitsAt + i) 1) i =
          (ds.getD i 0).toNat := fun i hi ↦ by
      simp only [Function.comp, load_byte env h (by rw [hl]; exact List.mem_range.mp hi)]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (ds.getD i 0).toNat_lt; omega)]
    rw [List.map_congr_left this]
    have hds : ds = (List.range 80).map fun i ↦ ds.getD i 0 := by
      apply List.ext_getElem (by simp [hl])
      intro i h1 h2
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    conv_rhs => rw [hds]
    rw [List.map_map]
    rfl
  rw [toNat_eval_leaves env t, hs]
  rw [hs]
  have := sum_toNat_le ds
  rw [hl] at this
  omega

end

end

end NativeRustcArm.XmssVerifyProof.Codeword
