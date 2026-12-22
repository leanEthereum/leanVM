module

public import ProverAsm.Commit.X64.Keep.Cuts
public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# `MerkleBuilder::new`'s arguments at its call

At `new`'s call (directive 3313) the walk from `c0` leaves its arguments as terms of the live-in frame words
`log_inv_rate` (ghost 22), the message's length (24) and `log_n` (25): `num_leaves` `1 << (logS & 63)`, `logS`
the codeword's log `log_n - 6 + log_inv_rate`; `n_lanes` the length shifted right by `log_n - 6` (`lanesS`); and
`row_words` `n_lanes` rounded up to a multiple of 8, at most 64 (`rowS`). Under `CommitPre`'s bounds
(`6 < log_n`, `log_n - 6 + log_inv_rate ≤ 63`, the length `n_lanes · 2^(log_n - 6)`, `n_lanes ≤ 64`) they are
`2^N`, `n_lanes` and `rowWordsOf n_lanes` (`leavesS_eval`, `lanesS_eval`, `rowS_eval`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Statement.Commit.X64

@[expose] public section

/-- `log_n - 6`, the lane blocks' log. -/
def blockS : Sym := .bin .add .W64 (.var 25) (.lit 18446744073709551610)

/-- `log_n - 6 + log_inv_rate`, the codeword's log (RBX from `new`'s call on, ghost 29). -/
def logS : Sym := .bin .add .W64 (.var 22) blockS

/-- The codeword's log, its low six bits (R15, ghost 31). -/
def log63S : Sym := .bin .and .W32 (.un .trunc .W32 logS) (.lit 63)

/-- `num_leaves`, `1 << log63S`. -/
def leavesS : Sym := .bin .shl .W64 (.lit 1) log63S

/-- `n_lanes`, the message's length shifted right by `blockS` (ghost 32). -/
def lanesS : Sym := .bin .shr .W64 (.var 24) blockS

/-- `n_lanes - 1` (R12, ghost 30). -/
def lanes1S : Sym := .bin .add .W64 lanesS (.lit 18446744073709551615)

/-- `x` rounded up to a multiple of 8. -/
def roundOf (x : Sym) : Sym :=
  .ite (.cmp .eq .W8 (.bin .and .W8 x (.lit 7)) (.lit 0)) x
    (.bin .add .W64 (.lit 8) (.bin .and .W32 (.un .trunc .W32 x) (.lit 120)))

/-- `x` rounded up to a multiple of 8, at most 64. -/
def rowOf (x : Sym) : Sym := .ite (.cmp .ult .W64 (roundOf x) (.lit 64)) (roundOf x) (.lit 64)

/-- `row_words`, `n_lanes` rounded up to a multiple of 8, at most 64 (ghost 33). -/
def rowS : Sym := rowOf lanesS

/-- `roundOf`'s value. -/
def roundFn (x : BitVec 64) : BitVec 64 :=
  if CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x (BitVec.ofNat 64 7)) (BitVec.ofNat 64 0) then x
  else BinOp.apply .add .W64 (BitVec.ofNat 64 8)
    (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 120))

/-- `rowOf`'s value. -/
def rowFn (x : BitVec 64) : BitVec 64 :=
  if CmpOp.apply .ult .W64 (roundFn x) (BitVec.ofNat 64 64) then roundFn x else BitVec.ofNat 64 64

/-- `rowFn` of `n ≤ 64` is `rowWordsOf n`, over the 65 values. -/
theorem rowFn_table : ∀ n < 65, (rowFn (BitVec.ofNat 64 n)).toNat = rowWordsOf n := by
  decide +kernel

/-- `x - c` as the code adds `k = 2^64 - c`. -/
theorem add_neg {x : BitVec 64} {L c k : Nat} (hx : x.toNat = L) (hc : c ≤ L) (hk : c + k = 2 ^ 64) :
    x + BitVec.ofNat 64 k = BitVec.ofNat 64 (L - c) := by
  have hx' : x = BitVec.ofNat 64 (L - c) + BitVec.ofNat 64 c := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel hc, ← hx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hx', BitVec.add_assoc, ← BitVec.ofNat_add, hk, show BitVec.ofNat 64 (2 ^ 64) = 0#64 from rfl,
    BitVec.add_zero]

theorem pow_W64 : (2 : Nat) ^ Width.W64.bits = 2 ^ 64 := rfl

section
variable [Kraken.Labels] {env : Env}

theorem blockS_eval {L : Nat} (h25 : (env.vars 25).toNat = L) (hL : 6 ≤ L) :
    blockS.eval env = BitVec.ofNat 64 (L - 6) := by
  simp only [blockS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  exact add_neg h25 hL rfl

theorem logS_eval {L ρ : Nat} (h22 : (env.vars 22).toNat = ρ) (h25 : (env.vars 25).toNat = L) (hL : 6 ≤ L) :
    logS.eval env = BitVec.ofNat 64 (L - 6 + ρ) := by
  simp only [logS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [blockS_eval h25 hL]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, h22, BitVec.toNat_ofNat, BitVec.toNat_ofNat, pow_W64]
  have := (env.vars 22).isLt
  omega

theorem log63S_eval {L ρ : Nat} (h22 : (env.vars 22).toNat = ρ) (h25 : (env.vars 25).toNat = L) (hL : 6 ≤ L)
    (hN : L - 6 + ρ < 64) : log63S.eval env = BitVec.ofNat 64 (L - 6 + ρ) := by
  simp only [log63S, Sym.eval, BinOp.apply, UnOp.apply]
  rw [logS_eval h22 h25 hL]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ext, BitVec.toNat_and, toNat_low, toNat_low, toNat_ext, toNat_low, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  show (L - 6 + ρ) % 2 ^ 64 % 2 ^ 32 % 2 ^ 32 &&& 63 % 2 ^ 64 % 2 ^ 32 = (L - 6 + ρ) % 2 ^ 64
  rw [show 63 % 2 ^ 64 % 2 ^ 32 = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem leavesS_eval {L ρ : Nat} (h22 : (env.vars 22).toNat = ρ) (h25 : (env.vars 25).toNat = L)
    (hL : 6 ≤ L) (hN : L - 6 + ρ < 64) : (leavesS.eval env).toNat = 2 ^ (L - 6 + ρ) := by
  simp only [leavesS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [log63S_eval h22 h25 hL hN, BitVec.toNat_shiftLeft, shiftCount, toNat_low, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  rw [show shiftMask Width.W64 = 2 ^ 6 - 1 from rfl, show (2 : Nat) ^ Width.W8.bits = 2 ^ 8 from rfl,
    Nat.and_two_pow_sub_one_eq_mod,
    show (L - 6 + ρ) % 2 ^ 64 % 2 ^ 8 % 2 ^ 6 = L - 6 + ρ by omega, Nat.one_mod, Nat.one_shiftLeft]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hN)

theorem lanesS_eval {L nl : Nat} (h24 : (env.vars 24).toNat = nl * 2 ^ (L - 6)) (h25 : (env.vars 25).toNat = L)
    (hL : 6 ≤ L) (hB : L - 6 < 64) : (lanesS.eval env).toNat = nl := by
  simp only [lanesS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [blockS_eval h25 hL, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, shiftCount, toNat_low,
    BitVec.toNat_ofNat, h24, show shiftMask Width.W64 = 2 ^ 6 - 1 from rfl,
    show (2 : Nat) ^ Width.W8.bits = 2 ^ 8 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (L - 6) % 2 ^ 64 % 2 ^ 8 % 2 ^ 6 = L - 6 by omega, Nat.shiftRight_eq_div_pow,
    Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

theorem lanes1S_eval {L nl : Nat} (h24 : (env.vars 24).toNat = nl * 2 ^ (L - 6))
    (h25 : (env.vars 25).toNat = L) (hL : 6 ≤ L) (hB : L - 6 < 64) (h1 : 1 ≤ nl) :
    lanes1S.eval env = BitVec.ofNat 64 (nl - 1) := by
  simp only [lanes1S, Sym.eval, BinOp.apply, low_W64, ext_W64]
  exact add_neg (lanesS_eval h24 h25 hL hB) h1 rfl

theorem rowOf_eval (x : Sym) : (rowOf x).eval env = rowFn (x.eval env) := rfl

theorem rowS_eval {L nl : Nat} (h24 : (env.vars 24).toNat = nl * 2 ^ (L - 6)) (h25 : (env.vars 25).toNat = L)
    (hL : 6 ≤ L) (hB : L - 6 < 64) (hnl : nl ≤ 64) : (rowS.eval env).toNat = rowWordsOf nl := by
  have h := lanesS_eval h24 h25 hL hB
  have he : lanesS.eval env = BitVec.ofNat 64 nl := by
    apply BitVec.eq_of_toNat_eq
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [rowS, rowOf_eval, he]
  exact rowFn_table nl (by omega)

end

end

end ProverAsm.Commit.X64.Keep
