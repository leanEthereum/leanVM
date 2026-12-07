module

public import NativeRustcX64.XmssVerify.Blocks
public import NativeRustc.Xmss.Swar
public import NativeRustc.Digest

/-!
# The codeword's test, `b11`

`b11` loads the digest's two words (`lo` at `1776`, `hi` at `1784`: `loW`, `hiW`, whose number is
the digest's, `leNat_words`) and counts, for each, its even bits in `popLowLo`'s form (`popLowS`)
and its odd bits in `popHighLo`'s (`popHighS`, the odd bits masked by `0xaaaa…` on either side);
it compares the 32-bit sum `lowHi + lowLo + 2 (highHi + highLo)` with `133` (`cwCond`). That
condition is `!isCodeword` of the digest's number (`eval_cwCond`).
-/

namespace NativeRustcX64.XmssVerifyProof.Codeword

open NativeRustc NativeRustc.Xmss NativeRustc.Xmss.Swar NativeRustcX64.Sym

@[expose] public section

/-- The end of a popcount from per-byte nibble counts `s` (`fromNibbles`). -/
def nibS (s : Sym) : Sym :=
  .bin .shr .W64 (.bin .mul .W64 (.bin .and .W64 (.bin .add .W64 s (.bin .shr .W64 s (.lit 4)))
    (.lit 0x0f0f0f0f0f0f0f0f)) (.lit 0x0101010101010101)) (.lit 56)

/-- `(x & m) + ((x >> 2) & m)`. -/
def lowS (x : Sym) (m : Nat) : Sym :=
  .bin .add .W64 (.bin .and .W64 x (.lit m)) (.bin .and .W64 (.bin .shr .W64 x (.lit 2)) (.lit m))

/-- `a - (a >> 1)`: the odd bits `a` moved to pair counts. -/
def highS (a : Sym) : Sym := .bin .sub .W64 a (.bin .shr .W64 a (.lit 1))

/-- The count of `x`'s even bits (`popLowLo`). -/
def popLowS (x : Sym) : Sym := nibS (lowS x 0x1111111111111111)

/-- The count of the bits of `a`, a word's odd bits (`popHighLo`). -/
def popHighS (a : Sym) : Sym := nibS (lowS (highS a) 0x3333333333333333)

/-- `b11`'s condition on the digest's words `lo`, `hi`: the 32-bit sum of the counts is not
`133`. -/
def cwCond (lo hi : Sym) : SBool :=
  .not (.cmp .eq .W32 (.un .trunc .W32 (.bin .add .W64
    (.bin .add .W32 (popLowS hi) (popLowS lo))
    (.bin .mul .W64 (.bin .add .W32 (popHighS (.bin .and .W64 (.lit 0xaaaaaaaaaaaaaaaa) hi))
      (popHighS (.bin .and .W64 lo (.lit 0xaaaaaaaaaaaaaaaa)))) (.lit 2)))) (.lit 133))

/-- The digest's low word as loaded. -/
def loW (D : List UInt8) : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes (D.take 8))

/-- The digest's high word as loaded. -/
def hiW (D : List UInt8) : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes ((D.drop 8).take 8))

end

public section

/-! ## The counts -/

section
variable [Labels]

theorem eval_nibS (env : Env) (s : Sym) : (nibS s).eval env = fromNibbles (s.eval env) := by
  simp only [nibS, Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount_lit .W64 4 (by decide),
    shiftCount_lit .W64 56 (by decide)]
  rfl

theorem eval_lowS (env : Env) (x : Sym) (m : Nat) :
    (lowS x m).eval env = (x.eval env &&& BitVec.ofNat 64 m) +
      ((x.eval env >>> 2) &&& BitVec.ofNat 64 m) := by
  simp only [lowS, Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount_lit .W64 2 (by decide)]
  rfl

theorem eval_highS (env : Env) (a : Sym) :
    (highS a).eval env = a.eval env - (a.eval env >>> 1) := by
  simp only [highS, Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount_lit .W64 1 (by decide)]
  rfl

theorem eval_popLowS (env : Env) (x : Sym) : (popLowS x).eval env = popLowLo (x.eval env) := by
  rw [popLowS, eval_nibS, eval_lowS]
  rfl

/-- The odd bits masked as `0xaaaa… & x`. -/
theorem eval_popHighS_left (env : Env) (x : Sym) :
    (popHighS (.bin .and .W64 (.lit 0xaaaaaaaaaaaaaaaa) x)).eval env = popHighLo (x.eval env) := by
  have ha : (Sym.bin .and .W64 (.lit 0xaaaaaaaaaaaaaaaa) x).eval env = x.eval env &&& maa := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [BitVec.and_comm]
    rfl
  rw [popHighS, eval_nibS, eval_lowS, eval_highS, ha]
  rfl

/-- The odd bits masked as `x & 0xaaaa…`. -/
theorem eval_popHighS_right (env : Env) (x : Sym) :
    (popHighS (.bin .and .W64 x (.lit 0xaaaaaaaaaaaaaaaa))).eval env = popHighLo (x.eval env) := by
  have ha : (Sym.bin .and .W64 x (.lit 0xaaaaaaaaaaaaaaaa)).eval env = x.eval env &&& maa := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rfl
  rw [popHighS, eval_nibS, eval_lowS, eval_highS, ha]
  rfl

end

/-- The 32-bit sum `a + b + 2 (c + d)` compared with `133`, for counts up to 64. -/
theorem cw_beq (a b c d : BitVec 64) (ha : a.toNat ≤ 64) (hb : b.toNat ≤ 64) (hc : c.toNat ≤ 64)
    (hd : d.toNat ≤ 64) :
    CmpOp.apply .eq .W32 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64
      (BinOp.apply .add .W32 a b) (BinOp.apply .mul .W64 (BinOp.apply .add .W32 c d)
        (BitVec.ofNat 64 2)))) (BitVec.ofNat 64 133) =
      (a.toNat + b.toNat + 2 * (c.toNat + d.toNat) == 133) := by
  have e : ∀ x y : BitVec 32, (x == y) = (x.toNat == y.toNat) := fun x y ↦ by
    by_cases h : x = y
    · subst h; simp
    · rw [beq_eq_false_iff_ne.mpr h,
        beq_eq_false_iff_ne.mpr (fun h' ↦ h (BitVec.eq_of_toNat_eq h'))]
  simp only [CmpOp.apply, UnOp.apply, BinOp.apply, low_W64, ext_W64, low_ext]
  rw [e]
  congr 1
  simp only [toNat_low, toNat_ext, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Width.bits]
  omega

/-- **`b11`'s condition**: the digest of words `lo`, `hi` is not a codeword. -/
theorem eval_cwCond [Labels] (env : Env) (lo hi : Sym) :
    (cwCond lo hi).eval env = !isCodeword ((hi.eval env).toNat * 2 ^ 64 + (lo.eval env).toNat) := by
  simp only [cwCond, SBool.eval, Sym.eval, eval_popLowS, eval_popHighS_left, eval_popHighS_right]
  have b1 := pop_le ((lo.eval env).toNat &&& 0x5555555555555555) 64
  have b2 := pop_le ((hi.eval env).toNat &&& 0x5555555555555555) 64
  have b3 := pop_le ((lo.eval env).toNat &&& 0xaaaaaaaaaaaaaaaa) 64
  have b4 := pop_le ((hi.eval env).toNat &&& 0xaaaaaaaaaaaaaaaa) 64
  rw [cw_beq _ _ _ _ (by rw [popLowLo_toNat]; exact b2) (by rw [popLowLo_toNat]; exact b1)
    (by rw [popHighLo_toNat]; exact b4) (by rw [popHighLo_toNat]; exact b3),
    show ∀ a b : Nat, a * 2 ^ 64 + b = 2 ^ 64 * a + b from fun a b ↦ by ring, isCodeword_pop,
    popLowLo_toNat, popLowLo_toNat, popHighLo_toNat, popHighLo_toNat]
  rw [show ∀ a b c d : Nat, a + b + 2 * (c + d) = b + a + 2 * (d + c) from fun _ _ _ _ ↦ by omega]

/-! ## The digest's words -/

theorem natOfBytes_eq_leNat : ∀ bs : List UInt8, Nat.ofBytes bs = leNat bs
  | [] => rfl
  | b :: bs => by
    show Nat.ofBytes bs * 256 + b.toNat = b.toNat + 256 * leNat bs
    rw [natOfBytes_eq_leNat bs]
    omega

/-- A loaded word's value: the little-endian number of its bytes. -/
theorem toNat_ofInt_ofBytes_le {bs : List UInt8} (hn : bs.length ≤ 8) :
    (BitVec.ofInt 64 (Int.ofBytes bs)).toNat = leNat bs := by
  have := Sym.toNat_ofInt_ofBytes bs hn
  rw [Sym.ofBytes_natCast, natOfBytes_eq_leNat] at this ⊢
  exact_mod_cast this

/-- **The digest's number** is its words'. -/
theorem leNat_words {D : List UInt8} (hD : D.length = 16) :
    leNat D = (hiW D).toNat * 2 ^ 64 + (loW D).toNat := by
  have h : D = D.take 8 ++ (D.drop 8).take 8 := by
    rw [List.take_of_length_le (l := D.drop 8) (by simp [hD]), List.take_append_drop]
  conv_lhs => rw [h]
  rw [leNat_append, hiW, loW, toNat_ofInt_ofBytes_le (by simp),
    toNat_ofInt_ofBytes_le (by simp), List.length_take, hD]
  norm_num
  ring

end

end NativeRustcX64.XmssVerifyProof.Codeword
