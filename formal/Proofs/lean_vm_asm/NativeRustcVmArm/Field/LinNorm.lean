module

public import NativeRustcVmArm.Field.LinSound

/-!
# Masks pushed into `or`s, before the xor-linear check (AArch64)

`Lin.lin` reads an `orr` as a `xor` only where no bit of both operands can be set (`orOk`). rustc
computes `spread` (`ksquare`) as `(x | x << s) & m`, whose `orr` has overlapping bits that the mask
then clears, and starts it with a bit-field insert of `x` into itself (`bfi x, x, #16, #48`, a
`bfm` with `imms + 1 = immr`), which is `(x & 0xFFFF) | x << 16`. `norm` distributes a mask
(`andD`) over the `orr`s below it and writes such an insert as that `orr` (`bfm_ins`), so that each
`orr` it leaves joins values with disjoint bits; it keeps the value (`eval_norm`). `checkN` is
`Lin.check` after `norm` (`eval_eq_of_checkN`).
-/

namespace NativeRustcVmArm.Field.Lin

open NativeRustcArm NativeRustcArm.Sym

@[expose] public section

/-- `s & n`, the mask pushed into `s`'s `orr`s. -/
def andD (n : Nat) : Sym → Sym
  | .bin .orr .W64 a b => .bin .orr .W64 (andD n a) (andD n b)
  | s => .bin .and .W64 s (.lit n)

/-- Every mask by a literal pushed into the `orr`s below it, and every insert of a word's low bits
at the top of another (`bfm immr (immr - 1)`) written as an `orr`. -/
def norm : Sym → Sym
  | .bin .and .W64 a (.lit n) => andD n (norm a)
  | .bin .and .W64 (.lit n) a => andD n (norm a)
  | .bin (.bfm immr imms) .W64 d s =>
    if imms + 1 = immr ∧ immr < 64 then
      .bin .orr .W64 (andD (2 ^ (64 - immr) - 1) (norm d)) (.un (.shift .LSL (64 - immr)) .W64 (norm s))
    else .bin (.bfm immr imms) .W64 (norm d) (norm s)
  | .bin op w a b => .bin op w (norm a) (norm b)
  | .un op w a => .un op w (norm a)
  | s => s

/-- **The check after `norm`.** -/
def checkN (fuel : Nat) (a b : Sym) : Bool := check fuel (norm a) (norm b)

end

public section

/-- **A bit-field insert at the top** (`bfi d, s, #(64 - immr), #immr`): the low `64 - immr` bits
of `d`, then `s`. -/
theorem bfm_ins (d s : BitVec 64) {immr imms : Nat} (h : imms + 1 = immr) (h64 : immr < 64) :
    BinOp.apply (.bfm immr imms) .W64 d s =
      (d &&& BitVec.ofNat 64 (2 ^ (64 - immr) - 1)) ||| s <<< (64 - immr) := by
  simp only [BinOp.apply, low_W64, ext_W64, evalBFM]
  rw [ite_eq_right (by show ¬(imms % 64 ≥ immr % 64); omega)]
  show (d &&& ~~~(maskOfLen (w := .W64) (imms % 64 + 1) <<< (64 - immr % 64))) |||
      (s &&& maskOfLen (w := .W64) (imms % 64 + 1)) <<< (64 - immr % 64) = _
  rw [Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt (show imms < 64 by omega), h]
  have hm : maskOfLen (w := .W64) immr = BitVec.ofNat 64 (2 ^ immr - 1) := by
    show (if immr ≥ 64 then ~~~(0 : BitVec 64) else ((1 : BitVec 64) <<< immr) - 1) = _
    rw [ite_eq_right (by omega)]
    have hp : 2 ^ immr < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h64
    have h1 := Nat.one_le_two_pow (n := immr)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      show BitVec.toNat (1 : BitVec 64) = 1 from rfl, Nat.one_shiftLeft, Nat.mod_eq_of_lt hp,
      Nat.mod_eq_of_lt (show 2 ^ immr - 1 < 2 ^ 64 by omega)]
    omega
  rw [hm]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and]
  by_cases hlt : i < 64 - immr
  · simp [hlt]
  · rw [decide_eq_true (show i - (64 - immr) < 64 by omega)]
    simp [hlt, show i - (64 - immr) < immr by omega]

variable [Kraken.Labels] (env : Env)

theorem eval_andD (n : Nat) (s : Sym) :
    (andD n s).eval env = s.eval env &&& BitVec.ofNat 64 n := by
  fun_induction andD n s with
  | case1 a b iha ihb =>
    simp only [Sym.eval, orr_apply, iha, ihb, BitVec.and_or_distrib_right]
  | case2 s _ => simp only [Sym.eval, and_apply]

/-- **`norm` keeps the value.** -/
theorem eval_norm (s : Sym) : (norm s).eval env = s.eval env := by
  fun_induction norm s with
  | case1 a n ih => simp only [eval_andD, ih, Sym.eval, and_apply]
  | case2 n a _ ih => simp only [eval_andD, ih, Sym.eval, and_apply, BitVec.and_comm]
  | case3 immr imms d s hc ihd ihs =>
    simp only [Sym.eval, orr_apply, eval_andD, lsl_apply, ihd, ihs, bfm_ins _ _ hc.1 hc.2]
  | case4 immr imms d s _ ihd ihs => simp only [Sym.eval, ihd, ihs]
  | case5 op w a b _ _ _ iha ihb => simp only [Sym.eval, iha, ihb]
  | case6 op w a ih => simp only [Sym.eval, ih]
  | case7 => rfl

/-- **A successful check after `norm`** makes the values equal in every environment. -/
theorem eval_eq_of_checkN {fuel : Nat} {a b : Sym} (h : checkN fuel a b = true) :
    a.eval env = b.eval env := by
  rw [← eval_norm env a, ← eval_norm env b]
  exact eval_eq_of_check h env

end

end NativeRustcVmArm.Field.Lin
