module

public import ProverAsm.Runtime.X64.Fmt.NumCode
public import ProverAsm.Runtime.X64.Fmt.Decimal
import ProverAsm.Heavy

/-!
# `<usize as Display>::fmt` and `<u32 as Display>::fmt` write the number's decimal text

The proof of `NumCode`'s cuts, for both functions at once: `Fn.Sem` is what a function's divisions and tests compute,
`num_spec` its contract.
-/

namespace ProverAsm.Runtime.X64.Fmt.Num

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime.X64.Fmt.Disp

set_option Elab.async false

/-! ## The divisions by multiplication -/

/-- `⌈2^75 / 10000⌉`. -/
private theorem div_usize {v : Nat} (h : v < 2 ^ 64) : v * 3777893186295716171 / 2 ^ 64 / 2 ^ 11 = v / 10000 := by
  rw [Nat.div_div_eq_div_mul]
  have e : v = 10000 * (v / 10000) + v % 10000 := by omega
  have hr : v % 10000 < 10000 := Nat.mod_lt _ (by decide)
  generalize v / 10000 = q at e ⊢
  generalize v % 10000 = r at e hr
  subst e
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

/-- `⌈2^45 / 10000⌉`. -/
private theorem div_u32 {v : Nat} (h : v < 2 ^ 32) : v * 3518437209 / 2 ^ 45 = v / 10000 := by
  have e : v = 10000 * (v / 10000) + v % 10000 := by omega
  have hr : v % 10000 < 10000 := Nat.mod_lt _ (by decide)
  generalize v / 10000 = q at e ⊢
  generalize v % 10000 = r at e hr
  subst e
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

/-- `⌈2^19 / 100⌉`. -/
private theorem div_pair {v : Nat} (h : v < 10000) : v * 5243 / 2 ^ 19 = v / 100 := by
  have e : v = 100 * (v / 100) + v % 100 := by omega
  have hr : v % 100 < 100 := Nat.mod_lt _ (by decide)
  generalize v / 100 = q at e ⊢
  generalize v % 100 = r at e hr
  subst e
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

/-- The last pair's division, as the 64-bit function computes it. -/
private theorem div_last' : ∀ v < 1000,
    v % 2 ^ 32 % 2 ^ 32 / 2 ^ 2 % 2 ^ 16 % 2 ^ 32 * 5243 % 2 ^ 32 % 2 ^ 32 / 2 ^ 17 = v / 100 := by decide +kernel

private theorem div_last : ∀ v < 1000, v / 2 ^ 2 * 5243 / 2 ^ 17 = v / 100 := by decide +kernel

private theorem and15 : ∀ v < 10, v &&& 15 = v := by decide +kernel

private theorem pow_ge {v e j : Nat} (h : v < 10 ^ e) (hv : 10 ^ j ≤ v) : j < e := by
  rcases Nat.lt_or_ge j e with h1 | h1
  · exact h1
  · have := Nat.pow_le_pow_right (n := 10) (by decide) h1
    omega

private theorem pow_div {v e j : Nat} (h : v < 10 ^ e) (hj : j ≤ e) : v / 10 ^ j < 10 ^ (e - j) :=
  Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, show j + (e - j) = e by omega]; exact h)

/-- The literal of a 32-bit operation. -/
private theorem lit32 {k : Nat} (h : k < 2 ^ 32) : (BitVec.ofNat 64 k).toNat % 2 ^ 32 = k := by
  rw [BitVec.toNat_ofNat]
  omega

/-! ## The operations as numbers -/

section
variable [Kraken.Labels] {env : Env}

omit [Kraken.Labels] in
private theorem sub32 (x y : BitVec 64) : (BinOp.apply .sub .W32 x y).toNat =
    (2 ^ 32 - y.toNat % 2 ^ 32 + x.toNat % 2 ^ 32) % 2 ^ 32 := by
  show ((x.setWidth 32 - y.setWidth 32).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

omit [Kraken.Labels] in
private theorem mul32 (x y : BitVec 64) : (BinOp.apply .mul .W32 x y).toNat =
    x.toNat % 2 ^ 32 * (y.toNat % 2 ^ 32) % 2 ^ 32 := by
  show ((x.setWidth 32 * y.setWidth 32).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))

omit [Kraken.Labels] in
private theorem shr32 (x : BitVec 64) {k : Nat} (hk : shiftCount .W32 (BitVec.ofNat 64 k) = k) :
    (BinOp.apply .shr .W32 x (BitVec.ofNat 64 k)).toNat = x.toNat % 2 ^ 32 / 2 ^ k := by
  show ((x.setWidth 32 >>> shiftCount .W32 (BitVec.ofNat 64 k)).setWidth 64).toNat = _
  rw [hk, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _)
    (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)))

omit [Kraken.Labels] in
private theorem shr64 (x : BitVec 64) {k : Nat} (hk : shiftCount .W64 (BitVec.ofNat 64 k) = k) :
    (BinOp.apply .shr .W64 x (BitVec.ofNat 64 k)).toNat = x.toNat / 2 ^ k := by
  show ((x.setWidth 64 >>> shiftCount .W64 (BitVec.ofNat 64 k)).setWidth 64).toNat = _
  rw [hk, BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

omit [Kraken.Labels] in
private theorem mul64 (x y : BitVec 64) : (BinOp.apply .mul .W64 x y).toNat = x.toNat * y.toNat % 2 ^ 64 := by
  show ((x.setWidth 64 * y.setWidth 64).setWidth 64).toNat = _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.toNat_mul]

omit [Kraken.Labels] in
private theorem mulhi64 (x y : BitVec 64) :
    BinOp.apply .mulhi .W64 x y = BitVec.ofNat 64 (x.toNat * y.toNat / 2 ^ 64) := by
  simp [BinOp.apply, low, ext]
  simp only [BitVec.unsigned, Int.shiftRight_eq_div_pow]; norm_cast

omit [Kraken.Labels] in
private theorem trunc32 (x : BitVec 64) : (UnOp.apply .trunc .W32 x).toNat = x.toNat % 2 ^ 32 := by
  show ((x.setWidth 32).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

omit [Kraken.Labels] in
private theorem trunc16 (x : BitVec 64) : (UnOp.apply .trunc .W16 x).toNat = x.toNat % 2 ^ 16 := by
  show ((x.setWidth 16).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

omit [Kraken.Labels] in
private theorem trunc8 (x : BitVec 64) : (UnOp.apply .trunc .W8 x).toNat = x.toNat % 2 ^ 8 := by
  show ((x.setWidth 8).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

omit [Kraken.Labels] in
private theorem zext16 (x : BitVec 64) : (UnOp.apply (.zext .W16) .W32 x).toNat = x.toNat % 2 ^ 16 := by
  show (((x.setWidth 16).setWidth 32).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

omit [Kraken.Labels] in
private theorem zext8 (x : BitVec 64) : (UnOp.apply (.zext .W8) .W32 x).toNat = x.toNat % 2 ^ 8 := by
  show (((x.setWidth 8).setWidth 32).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

private theorem ult64 (a b : Sym) : (SBool.cmp .ult .W64 a b).eval env =
    decide ((a.eval env).toNat < (b.eval env).toNat) := by
  show ((a.eval env).setWidth 64).ult ((b.eval env).setWidth 64) = _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq]
  rfl

private theorem eq64 (a b : Sym) : (SBool.cmp .eq .W64 a b).eval env =
    decide ((a.eval env).toNat = (b.eval env).toNat) := by
  show ((a.eval env).setWidth 64 == (b.eval env).setWidth 64) = _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, BitVec.toNat_inj]

private theorem ult32 (a b : Sym) : (SBool.cmp .ult .W32 a b).eval env =
    decide ((a.eval env).toNat % 2 ^ 32 < (b.eval env).toNat % 2 ^ 32) := by
  show ((a.eval env).setWidth 32).ult ((b.eval env).setWidth 32) = _
  unfold BitVec.ult
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]

private theorem eq32 (a b : Sym) : (SBool.cmp .eq .W32 a b).eval env =
    decide ((a.eval env).toNat % 2 ^ 32 = (b.eval env).toNat % 2 ^ 32) := by
  show ((a.eval env).setWidth 32 == (b.eval env).setWidth 32) = _
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth]

private theorem and64 (x : Sym) : ((Sym.bin .and .W64 x x).eval env).toNat = (x.eval env).toNat := by
  show ((((x.eval env).setWidth 64) &&& ((x.eval env).setWidth 64)).setWidth 64).toNat = _
  rw [BitVec.and_self, BitVec.setWidth_eq, BitVec.setWidth_eq]

private theorem and32 (x : Sym) : ((Sym.bin .and .W32 x x).eval env).toNat = (x.eval env).toNat % 2 ^ 32 := by
  show ((((x.eval env).setWidth 32) &&& ((x.eval env).setWidth 32)).setWidth 64).toNat = _
  rw [BitVec.and_self, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

end

/-! ## What a function computes -/

@[expose] public section

/-- The numbers of its argument are below this. -/
def Fn.max (f : Fn) : Nat := 256 ^ f.lo

/-- **What a function's expressions and tests are**, for a rest (ghost 21) in its argument's range. -/
structure Fn.Sem [Kraken.Labels] (f : Fn) : Prop where
  dec : f.max ≤ 10 ^ (20 - f.off)
  le : f.max ≤ 2 ^ 64
  q : ∀ {env : Env}, (env.vars 21).toNat < f.max → (f.qE.eval env).toNat = (env.vars 21).toNat / 10000
  mv : ∀ {env : Env} (x : Sym), (x.eval env).toNat < f.max → (f.mv x).eval env = x.eval env
  u : ∀ {env : Env}, (env.vars 21).toNat < 1000 → (f.uQ.eval env).toNat = (env.vars 21).toNat / 100
  loop : ∀ {env : Env}, (env.vars 21).toNat < f.max → f.loopC.eval env = decide (9999999 < (env.vars 21).toNat)
  t : ∀ {env : Env}, (env.vars 21).toNat < f.max → f.tC.eval env = decide ((env.vars 21).toNat < 10)
  z : ∀ {env : Env} (j : Nat), (env.vars j).toNat < f.max → (isZ f j).eval env = decide ((env.vars j).toNat = 0)
  k : ∀ {env : Env}, (env.load 1 0 f.lo).toNat < f.max →
    (ltK f).eval env = decide ((env.load 1 0 f.lo).toNat < 1000)

end

public section

theorem usize_sem [Kraken.Labels] : fUsize.Sem where
  dec := by decide +kernel
  le := by decide +kernel
  q := fun {env} h ↦ by
    have hx : (env.vars 21).toNat < 2 ^ 64 := (env.vars 21).isLt
    show (BinOp.apply .shr .W64 (BinOp.apply .mulhi .W64 (env.vars 21) (BitVec.ofNat 64 3777893186295716171))
      (BitVec.ofNat 64 11)).toNat = _
    rw [shr64 _ (by decide), mulhi64, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 3777893186295716171 < 2 ^ 64 by decide), Nat.mod_eq_of_lt (by omega), div_usize hx]
  mv := fun _ _ ↦ rfl
  u := fun {env} h ↦ by
    show (BinOp.apply .shr .W32 (BinOp.apply .mul .W32 (UnOp.apply (.zext .W16) .W32
      (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 (env.vars 21)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 5243))
      (BitVec.ofNat 64 17)).toNat = _
    rw [shr32 _ (by decide), mul32, zext16, shr32 _ (by decide), trunc32, lit32 (by decide)]
    exact div_last' _ h
  loop := fun {env} _ ↦ by
    show (!(SBool.cmp .ult .W64 (.var 21) (.lit 9999999)).eval env &&
      !(SBool.cmp .eq .W64 (.var 21) (.lit 9999999)).eval env) = _
    rw [ult64, eq64, show ((Sym.lit 9999999).eval env).toNat = 9999999 from rfl, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    show ¬(env.vars 21).toNat < 9999999 ∧ ¬(env.vars 21).toNat = 9999999 ↔ _
    omega
  t := fun {env} _ ↦ ult64 (env := env) (.var 21) (.lit 10)
  z := fun {env} j _ ↦ by
    show (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval env = _
    rw [eq64, and64]
    rfl
  k := fun {env} _ ↦ ult64 (env := env) (.load 1 0 8) (.lit 1000)

theorem u32_sem [Kraken.Labels] : fU32.Sem where
  dec := by decide +kernel
  le := by decide +kernel
  q := fun {env} h ↦ by
    have hx : (env.vars 21).toNat < 2 ^ 32 := h
    show (BinOp.apply .shr .W64 (BinOp.apply .mul .W64 (UnOp.apply .trunc .W32 (env.vars 21))
      (BitVec.ofNat 64 3518437209)) (BitVec.ofNat 64 45)).toNat = _
    rw [shr64 _ (by decide), mul64, trunc32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt (show 3518437209 < 2 ^ 64 by decide), Nat.mod_eq_of_lt (by omega), div_u32 hx]
  mv := fun {env} x h ↦ by
    have hx : (x.eval env).toNat < 2 ^ 32 := h
    apply BitVec.eq_of_toNat_eq
    show (UnOp.apply .trunc .W32 (x.eval env)).toNat = _
    rw [trunc32, Nat.mod_eq_of_lt hx]
  u := fun {env} h ↦ by
    show (BinOp.apply .shr .W32 (BinOp.apply .mul .W32 (BinOp.apply .shr .W32 (UnOp.apply (.zext .W16) .W32
      (env.vars 21)) (BitVec.ofNat 64 2)) (BitVec.ofNat 64 5243)) (BitVec.ofNat 64 17)).toNat = _
    rw [shr32 _ (by decide), mul32, shr32 _ (by decide), zext16, lit32 (by decide), ← div_last _ h]
    omega
  loop := fun {env} h ↦ by
    have hx : (env.vars 21).toNat < 2 ^ 32 := h
    show (!(SBool.cmp .ult .W32 (.var 21) (.lit 9999999)).eval env &&
      !(SBool.cmp .eq .W32 (.var 21) (.lit 9999999)).eval env) = _
    rw [ult32, eq32, show ((Sym.lit 9999999).eval env).toNat = 9999999 from rfl, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    show ¬(env.vars 21).toNat % 2 ^ 32 < 9999999 % 2 ^ 32 ∧ ¬(env.vars 21).toNat % 2 ^ 32 = 9999999 % 2 ^ 32 ↔ _
    omega
  t := fun {env} h ↦ by
    have hx : (env.vars 21).toNat < 2 ^ 32 := h
    show ((SBool.cmp .ult .W32 (.var 21) (.lit 9)).eval env || (SBool.cmp .eq .W32 (.var 21) (.lit 9)).eval env) = _
    rw [ult32, eq32, show ((Sym.lit 9).eval env).toNat = 9 from rfl, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    show (env.vars 21).toNat % 2 ^ 32 < 9 % 2 ^ 32 ∨ (env.vars 21).toNat % 2 ^ 32 = 9 % 2 ^ 32 ↔ _
    omega
  z := fun {env} j h ↦ by
    have hx : (env.vars j).toNat < 2 ^ 32 := h
    show (SBool.cmp .eq .W32 (.bin .and .W32 (.var j) (.var j)) (.lit 0)).eval env = _
    rw [eq32, and32, show ((Sym.lit 0).eval env).toNat = 0 from rfl]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    show (env.vars j).toNat % 2 ^ 32 % 2 ^ 32 = 0 % 2 ^ 32 ↔ (env.vars j).toNat = 0
    omega
  k := fun {env} h ↦ by
    have hx : (env.load 1 0 4).toNat < 2 ^ 32 := h
    show (SBool.cmp .ult .W32 (.load 1 0 4) (.lit 1000)).eval env = _
    rw [ult32, show ((Sym.lit 1000).eval env).toNat = 1000 from rfl]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    show (env.load 1 0 4).toNat % 2 ^ 32 < 1000 % 2 ^ 32 ↔ (env.load 1 0 4).toNat < 1000
    omega

end

/-! ## The edges' values -/

section
variable [Kraken.Labels] {env : Env} {f : Fn}

private theorem r_eval (hs : f.Sem) (h : (env.vars 21).toNat < f.max) :
    ((rE f).eval env).toNat = (env.vars 21).toNat % 10000 := by
  have hq := hs.q h
  show (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32 (env.vars 21))
    (BinOp.apply .mul .W32 (f.qE.eval env) (BitVec.ofNat 64 10000))).toNat = _
  rw [sub32, trunc32, mul32, hq, lit32 (by decide)]
  omega

private theorem i1_eval (h : (env.vars 23).toNat < 10000) : (i1E.eval env).toNat = (env.vars 23).toNat / 100 := by
  show (BinOp.apply .shr .W32 (BinOp.apply .mul .W32 (env.vars 23) (BitVec.ofNat 64 5243))
    (BitVec.ofNat 64 19)).toNat = _
  rw [shr32 _ (by decide), mul32, lit32 (by decide), ← div_pair h]
  omega

private theorem i2_eval (h : (env.vars 23).toNat < 10000) : (i2E.eval env).toNat = (env.vars 23).toNat % 100 := by
  show (BinOp.apply .sub .W32 (env.vars 23) (BinOp.apply .mul .W32 (i1E.eval env) (BitVec.ofNat 64 100))).toNat = _
  rw [sub32, mul32, i1_eval h, lit32 (by decide)]
  omega

private theorem z16_eval {x : Sym} (h : (x.eval env).toNat < 2 ^ 16) :
    ((z16 x).eval env).toNat = (x.eval env).toNat := by
  show (UnOp.apply (.zext .W16) .W32 (x.eval env)).toNat = _
  rw [zext16, Nat.mod_eq_of_lt h]

private theorem iU_eval (hs : f.Sem) (h : (env.vars 21).toNat < 1000) :
    ((iUE f).eval env).toNat = (env.vars 21).toNat % 100 := by
  show (UnOp.apply (.zext .W16) .W32 (BinOp.apply .sub .W32 (env.vars 21)
    (BinOp.apply .mul .W32 (f.uQ.eval env) (BitVec.ofNat 64 100)))).toNat = _
  rw [zext16, sub32, mul32, hs.u h, lit32 (by decide)]
  omega

private theorem iW_eval (h : (env.vars 21).toNat < 10) : (iWE.eval env).toNat = (env.vars 21).toNat := by
  show (((env.vars 21).setWidth 32 &&& (BitVec.ofNat 64 15).setWidth 32).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show (env.vars 21).toNat < 2 ^ 32 by omega)]
  show ((env.vars 21).toNat &&& 15) % 2 ^ 64 = _
  rw [and15 _ h]
  exact Nat.mod_eq_of_lt (by omega)

/-- A pair's address. -/
private theorem pair_eval {x : Sym} {i : Nat} (h : (x.eval env).toNat = i) :
    (pairAt x).eval env = addrOf fmtDigitsLabel + BitVec.ofNat 64 (2 * i) := by
  show BinOp.apply .add .W64 (addrOf fmtDigitsLabel) (BinOp.apply .mul .W64 (x.eval env) (BitVec.ofNat 64 2)) = _
  have e : BinOp.apply .mul .W64 (x.eval env) (BitVec.ofNat 64 2) = BitVec.ofNat 64 (2 * i) := by
    apply BitVec.eq_of_toNat_eq
    rw [mul64, h, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [e]
  show ((addrOf fmtDigitsLabel).setWidth 64 + (BitVec.ofNat 64 (2 * i)).setWidth 64).setWidth 64 = _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.setWidth_eq]

/-! ## The loaded digits -/

omit [Kraken.Labels] in
/-- **A number the environment loads.** -/
theorem load_wordN {r o n v : Nat} (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) n v) :
    env.load r o n = BitVec.ofNat 64 v := by
  unfold Env.load
  rw [ofBytes_natCast, BitVec.ofInt_natCast, ProverAsm.Runtime.X64.Reserve.natOfBytes_range, ← h.2]
  unfold ProverAsm.Runtime.wordOf
  congr 2
  apply List.map_congr_left
  intro i _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The digits of the pair `i`, where the table has them. -/
private theorem table_at {d : DataMem} (h : BytesAt d (addrOf fmtDigitsLabel) fmtDigits) {i : Nat} (hi : i < 100) :
    d.get? (addrOf fmtDigitsLabel + BitVec.ofNat 64 (2 * i)) = some (UInt8.ofNat (48 + i / 10)) ∧
      d.get? (addrOf fmtDigitsLabel + BitVec.ofNat 64 (2 * i + 1)) = some (UInt8.ofNat (48 + i % 10)) := by
  obtain ⟨h0, h1⟩ := table_pair i hi
  obtain ⟨l0, e0⟩ := List.getElem?_eq_some_iff.mp h0
  obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.mp h1
  exact ⟨(h _ l0).trans (congrArg some e0), (h _ l1).trans (congrArg some e1)⟩

/-- **The bytes of a stored pair.** -/
private theorem pair_bytes {r i : Nat} (hb : env.base r = addrOf fmtDigitsLabel + BitVec.ofNat 64 (2 * i))
    (hi : i < 100) (h : BytesAt env.mem0 (addrOf fmtDigitsLabel) fmtDigits) :
    byteOf ((w2 r).eval env) 0 = UInt8.ofNat (48 + i / 10) ∧
      byteOf ((w2 r).eval env) 1 = UInt8.ofNat (48 + i % 10) := by
  obtain ⟨h0, h1⟩ := table_at h hi
  have b0 : (48 + i / 10) % 2 ^ 8 = 48 + i / 10 := Nat.mod_eq_of_lt (by omega)
  have b1 : (48 + i % 10) % 2 ^ 8 = 48 + i % 10 := Nat.mod_eq_of_lt (by omega)
  have hl : (env.load r 0 2).toNat = 48 + i / 10 + 256 * (48 + i % 10) := by
    unfold Env.load
    rw [show (List.range 2).map (fun j ↦ (env.mem0.get? (env.base r + BitVec.ofNat 64 (0 + j))).getD 0) =
      [UInt8.ofNat (48 + i / 10), UInt8.ofNat (48 + i % 10)] by
        show [(env.mem0.get? (env.base r + BitVec.ofNat 64 0)).getD 0,
          (env.mem0.get? (env.base r + BitVec.ofNat 64 1)).getD 0] = _
        rw [hb, BitVec.add_zero, h0, BitVec.add_assoc, ← BitVec.ofNat_add, h1]
        rfl]
    rw [ofBytes_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    show ((0 * 256 + (UInt8.ofNat (48 + i % 10)).toNat) * 256 + (UInt8.ofNat (48 + i / 10)).toNat) % 2 ^ 64 = _
    rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', b0, b1]
    omega
  have hv : ((w2 r).eval env).toNat = 48 + i / 10 + 256 * (48 + i % 10) := by
    show (UnOp.apply .trunc .W16 (UnOp.apply (.zext .W16) .W32 (env.load r 0 2))).toNat = _
    rw [trunc16, zext16, hl]
    omega
  constructor
  · apply UInt8.toNat_inj.mp
    unfold byteOf
    rw [hv, UInt8.toNat_ofNat', UInt8.toNat_ofNat']
    omega
  · apply UInt8.toNat_inj.mp
    unfold byteOf
    have hq : (48 + i / 10 + 256 * (48 + i % 10)) / 2 ^ (8 * 1) = 48 + i % 10 := by
      show _ / 256 = _
      omega
    rw [hv, hq]

/-- **The byte of a stored digit**: the second of its pair. -/
private theorem digit_byte {i : Nat} (hb : env.base 1 = addrOf fmtDigitsLabel + BitVec.ofNat 64 (2 * i))
    (hi : i < 10) (h : BytesAt env.mem0 (addrOf fmtDigitsLabel) fmtDigits) :
    byteOf (w1.eval env) 0 = UInt8.ofNat (48 + i) := by
  have h1 := (table_at h (show i < 100 by omega)).2
  rw [Nat.mod_eq_of_lt hi] at h1
  have hl : (env.load 1 1 1).toNat = 48 + i := by
    unfold Env.load
    rw [show (List.range 1).map (fun j ↦ (env.mem0.get? (env.base 1 + BitVec.ofNat 64 (1 + j))).getD 0) =
      [UInt8.ofNat (48 + i)] by
        show [(env.mem0.get? (env.base 1 + BitVec.ofNat 64 1)).getD 0] = _
        rw [hb, BitVec.add_assoc, ← BitVec.ofNat_add, h1]
        rfl]
    rw [ofBytes_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    show (0 * 256 + (UInt8.ofNat (48 + i)).toNat) % 2 ^ 64 = _
    rw [UInt8.toNat_ofNat']
    omega
  apply UInt8.toNat_inj.mp
  unfold byteOf
  show (UInt8.ofNat
    ((UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 (env.load 1 1 1))).toNat / 2 ^ (8 * 0))).toNat = _
  rw [trunc8, zext8, hl, UInt8.toNat_ofNat', UInt8.toNat_ofNat']
  omega

end

/-! ## The buffer -/

/-- The buffer longer by the digits `ds` before its text. -/
private theorem buf_ext {d d' : DataMem} {q : BitVec 64} {ds t : List UInt8} {a : Nat} (ht : t.length = 20 - a)
    (hds : ds.length ≤ a) (h : BytesAt d (q + BitVec.ofNat 64 (12 + a)) t)
    (hold : ∀ o, 12 + a ≤ o → o < 32 → d'.get? (q + BitVec.ofNat 64 o) = d.get? (q + BitVec.ofNat 64 o))
    (hnew : ∀ i (hi : i < ds.length), d'.get? (q + BitVec.ofNat 64 (12 + (a - ds.length) + i)) = some ds[i]) :
    BytesAt d' (q + BitVec.ofNat 64 (12 + (a - ds.length))) (ds ++ t) := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rcases Nat.lt_or_ge i ds.length with hlt | hge
  · rw [List.getElem_append_left hlt]
    exact hnew i hlt
  · rw [List.length_append] at hi
    have h' := h (i - ds.length) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      show 12 + a + (i - ds.length) = 12 + (a - ds.length) + i by omega] at h'
    rw [List.getElem_append_right hge, hold _ (by omega) (by omega), h']

@[expose] public section

/-- The buffer from the frame's byte `12 + a` holds the digits after the rest `v` of `n`. -/
def Buf (m0 : MachineData) (n v a : Nat) (d : MachineData) : Prop :=
  ∃ t : List UInt8, t.length = 20 - a ∧
    BytesAt d.dmem (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 (12 + a)) t ∧ dig v ++ t = dig n

/-- What the cuts with a rest `v` know. -/
structure NP [Kraken.Labels] (f : Fn) (rt : Runtime) (σ0 : RtState) (L : List (BitVec 64 × Nat)) (p : BitVec 64)
    (b0 : SBuf) (m0 : MachineData) (n v a : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  run : Run rt σ0 L p b0 m0 σ0 b0 d
  n20 : (g 20).toNat = n
  nlt : n < f.max
  lt : v < f.max
  pow : v < 10 ^ (a - f.off)
  buf : Buf m0 n v a d

/-- The pair's address in ghost `j`. -/
def Pair [Kraken.Labels] (g : Nat → BitVec 64) (j i : Nat) : Prop :=
  g j = addrOf fmtDigitsLabel + BitVec.ofNat 64 (2 * i)

/-- The number's text is written from the frame's byte `12 + a`, but for its first digits `ds`. -/
structure TP [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (L : List (BitVec 64 × Nat)) (p : BitVec 64) (b0 : SBuf)
    (m0 : MachineData) (n a : Nat) (ds : List UInt8) (d : MachineData) : Prop where
  run : Run rt σ0 L p b0 m0 σ0 b0 d
  buf : ∃ t : List UInt8, t.length = 20 - a ∧
    BytesAt d.dmem (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 (12 + a)) t ∧ ds ++ t = text n

/-- **The precondition** for the number `n` at RDI, the `Formatter` at RSI. -/
structure NumPre [Kraken.Labels] [View] (f : Fn) (rt : Runtime) (S : Nat) (σ : RtState) (L : List (BitVec 64 × Nat))
    (p : BitVec 64) (b : SBuf) (n : Nat) (m : MachineData) : Prop where
  c : FCtx rt S σ L p b (reg m .rsi) m
  num : WordAt m.dmem (reg m .rdi) f.lo n
  rd : RdN S σ p b m (reg m .rdi) f.lo

end

/-! ## The walks -/

section

private theorem one_spec {f : Fn} {A : Cut2} {cuts : List Nat} {φ : Leaf → Bool} (h : one f A cuts φ = true) :
    ∃ l, run f.code (jumpTable f.code) cuts A.i A.S = some [l] ∧ φ l = true := by
  unfold one at h
  split at h
  · exact ⟨_, ‹_›, h⟩
  · cases h

private theorem two_spec {f : Fn} {A : Cut2} {cuts : List Nat} {φ ψ : Leaf → Bool} (h : two f A cuts φ ψ = true) :
    ∃ l l', run f.code (jumpTable f.code) cuts A.i A.S = some [l, l'] ∧ φ l = true ∧ ψ l' = true := by
  unfold two at h
  split at h
  · rw [Bool.and_eq_true] at h
    exact ⟨_, _, ‹_›, h⟩
  · cases h

private theorem three_spec {f : Fn} {A : Cut2} {cuts : List Nat} {φ ψ χ : Leaf → Bool}
    (h : three f A cuts φ ψ χ = true) :
    ∃ l l' l'', run f.code (jumpTable f.code) cuts A.i A.S = some [l, l', l''] ∧
      φ l = true ∧ ψ l' = true ∧ χ l'' = true := by
  unfold three at h
  split at h
  · rw [Bool.and_eq_true, Bool.and_eq_true] at h
    exact ⟨_, _, _, ‹_›, h⟩
  · cases h

private theorem edge_spec {cs : List (SBool × Bool)} {A B : Cut2} {σ : List (Nat × Sym)} {lo hi : Nat} {l : Leaf}
    (h : edge cs A B σ lo hi l = true) :
    l.conds = cs ∧ l.stop = .at B.i ∧ edgeOk2 σ A B 1 l.S [(0, 0, 48)] = true ∧
      (A.dirty ++ [(0, 0, 48)]).all (covered σ [] A B) = true ∧ writesWithin l.S [(0, lo, hi)] = true := by
  simp only [edge, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

private theorem edge_writes {A B : Cut2} {σ : List (Nat × Sym)} {S : SState}
    (h : edgeOk2 σ A B 1 S [(0, 0, 48)] = true) : writesWithin S [(0, 0, 48)] = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

private theorem wrote_spec {o n : Nat} {v : Sym} {l : Leaf} (h : wrote o n v l = true) :
    ∀ t < n, findWrite 0 (o + t) l.S.mem = some (v, t) := of_decide_eq_true h

end

section
variable [Host] [View] {k S : Nat} {rt : Runtime} {σ0 : RtState} {L : List (BitVec 64 × Nat)} {p : BitVec 64} {b0 : SBuf}
  {m0 : MachineData} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st st1 : MachineState} {Sy : SState} {f : Fn} {n a : Nat}

omit [View] in
/-- A leaf at a cut. -/
private theorem ret_at {env : Env} {l : Leaf} {i : Nat} (h : l.stop = .at i) : Stop.RetOk env k l.stop := by
  rw [h]
  trivial

omit [View] in
/-- An alias to a region's base. -/
private theorem alias_ok {env : Env} {r s : Nat} {x : Sym} {b : BitVec 64} (h : env.regions[r]? = some (b, s))
    (hx : x.eval env = b) : x.eval env = env.base r + BitVec.ofInt 64 0 := by
  rw [Env.base_eq h, hx]
  exact (BitVec.add_zero _).symm

/-- The frame's bytes that a walk did not write. -/
private theorem frame_old (hA : AtF k m0 48 (Out σ0 S 48 (GX p b0) m0) NoH A P g st (rtRel (Rl σ0 b0.In))) (h0 : A.rs[0]? = some (17, 56))
    (hs : StackOk m0 S) (hF : 48 ≤ S) (hm : Match (A.envAt k g st.data) Sy st1.data) {lo hi : Nat}
    (hw : writesWithin Sy [(0, lo, hi)] = true) {o : Nat} (ho : o < 56) (hn : ¬(lo ≤ o ∧ o < hi)) :
    st1.data.dmem.get? (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 o) =
      st.data.dmem.get? (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 o) := by
  refine hm.sameOutside_within hA.wf hw _ ?_
  rintro ⟨q, hq, q0, s, hb, h1, h2⟩
  rw [List.mem_singleton] at hq
  subst hq
  rw [reg0 hA.toAt2 h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have h5 := hs.1
  have h6 := ProverAsm.Bus.X64.LayoutTables.rsp_sub (x := rspOf m0) (n := 48) (by omega)
  have h7 := frame_toNat hs hF (i := o) ho
  dsimp only at h1 h2
  omega

/-- A byte of the frame that a walk wrote. -/
private theorem frame_new (hA : AtF k m0 48 (Out σ0 S 48 (GX p b0) m0) NoH A P g st (rtRel (Rl σ0 b0.In))) (h0 : A.rs[0]? = some (17, 56))
    (hm : Match (A.envAt k g st.data) Sy st1.data) {o t : Nat} {v : Sym} (ho : o < 56)
    (h : findWrite 0 o Sy.mem = some (v, t)) :
    st1.data.dmem.get? (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 o) =
      some (byteOf (v.eval (A.envAt k g st.data)) t) := by
  rw [hm.mem 0 _ _ (reg0 hA.toAt2 h0) o ho]
  unfold memByte
  rw [h]

/-- The buffer after a walk that did not write into it. -/
private theorem buf_keep (hA : AtF k m0 48 (Out σ0 S 48 (GX p b0) m0) NoH A P g st (rtRel (Rl σ0 b0.In))) (h0 : A.rs[0]? = some (17, 56))
    (hs : StackOk m0 S) (hF : 48 ≤ S) (hm : Match (A.envAt k g st.data) Sy st1.data) {hi : Nat}
    (hw : writesWithin Sy [(0, 0, hi)] = true) (hhi : hi ≤ 12) {t : List UInt8} (ht : t.length = 20 - a)
    (h : BytesAt st.data.dmem (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 (12 + a)) t) :
    BytesAt st1.data.dmem (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 (12 + a)) t := by
  intro i hi
  have h' := h i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h' ⊢
  rw [frame_old hA h0 hs hF hm hw (by omega) (by omega), h']

/-- The table at a cut, where it was at the entry. -/
private theorem table_here (hw : WPre rt S σ0 L p b0 m0) (hF : 48 ≤ S)
    (hrd : RdN S σ0 p b0 m0 (addrOf fmtDigitsLabel) 200) (hc : BytesAt m0.dmem (addrOf fmtDigitsLabel) fmtDigits)
    (hA : AtF k m0 48 (Out σ0 S 48 (GX p b0) m0) NoH A P g st (rtRel (Rl σ0 b0.In))) (h0 : A.rs[0]? = some (17, 56))
    (hd : A.dirty.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 48)) = true) :
    BytesAt st.data.dmem (addrOf fmtDigitsLabel) fmtDigits :=
  bytes_rd (by rw [fmtDigits_length]; exact hrd) (fun _ h ↦ rd_leaf hw hF hA h0 hd hA.m rfl h) hc

/-- The region of the pair `i`. -/
private theorem pair_own (hw : WPre rt S σ0 L p b0 m0) (hF : 48 ≤ S)
    (hrd : RdN S σ0 p b0 m0 (addrOf fmtDigitsLabel) 200) {i : Nat} (hi : i < 100) :
    OwnV σ0 S 48 (GX p b0) m0 (addrOf fmtDigitsLabel + BitVec.ofNat 64 (2 * i), 2) := by
  refine rd_own hw hF (by decide) ⟨?_, fun j hj ↦ ?_⟩
  · have h := hrd.1
    unfold NoWrap at h ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hrd.2 _ (by omega)

/-- What a cut's step needs of the function and its entry. -/
private structure Env0 (f : Fn) (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (L : List (BitVec 64 × Nat))
    (p : BitVec 64) (b0 : SBuf) (m0 : MachineData) : Prop where
  hp : NativeRustcX64.Placed f.code k
  ok : f.Ok
  sem : f.Sem
  w : WPre rt S σ0 L p b0 m0
  F : 48 ≤ S
  rd : RdN S σ0 p b0 m0 (addrOf fmtDigitsLabel) 200
  tab : BytesAt m0.dmem (addrOf fmtDigitsLabel) fmtDigits

/-- A cut of the function reached, `P` there. -/
private abbrev AtC (k : Nat) (m0 : MachineData) (σ0 : RtState) (S : Nat) (p : BitVec 64) (b0 : SBuf) (A : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  AtF k m0 48 (Out σ0 S 48 (GX p b0) m0) NoH A P g st (rtRel (Rl σ0 b0.In))

/-- The loop's division by 10000. -/
private theorem stepL {tr : Steps} [TakesV tr]
    (e : Env0 f k rt S σ0 L p b0 m0) (ha : a < 21) (hl : f.off + 4 ≤ a)
    (hA : AtC k m0 σ0 S p b0 (cL f a) (fun g d ↦ ∃ v, 1000 ≤ v ∧ (g 21).toNat = v ∧
      NP f rt σ0 L p b0 m0 n v a g d) g st) :
    Eventually tr (fun st' ↦ ∃ g', AtC k m0 σ0 S p b0 (cQ f a) (fun g d ↦ ∃ v, 1000 ≤ v ∧
      (g 21).toNat = v ∧ (g 23).toNat = v % 10000 ∧ (g 24).toNat = v / 10000 ∧
        NP f rt σ0 L p b0 m0 n v a g d) g' st') st := by
  obtain ⟨l, hw, hl⟩ := one_spec (e.ok.l a ha hl)
  obtain ⟨-, hst, hok, hcov, hwr⟩ := edge_spec hl
  obtain ⟨v, hv, h21, hn⟩ := hA.p
  have hlt : (((cL f a).envAt k g st.data).vars 21).toNat < f.max := by
    show (g 21).toNat < _
    rw [h21]
    exact hn.lt
  refine walkV e.hp hA hw ⟨ret_at hst, trivial⟩ ⟨?_, trivial⟩
  intro st1 ⟨hm, _, hpc⟩
  rw [hst] at hpc
  obtain ⟨t, ht, hby, hd⟩ := hn.buf
  exact .done _ ⟨_, nextV (B := cQ f a) hA hm hpc hok rfl rfl hcov ⟨v, hv, h21,
    (r_eval e.sem hlt).trans (congrArg (· % 10000) h21), (e.sem.q hlt).trans (congrArg (· / 10000) h21),
    wleaf e.w e.F hA rfl hm (edge_writes hok) hn.run, hn.n20, hn.nlt, hn.lt, hn.pow, t, ht,
    buf_keep hA rfl e.w.rt.1 e.F hm hwr (by decide) ht hby, hd⟩⟩

/-- The split of the four digits into two pairs. -/
private theorem stepQ {tr : Steps} [TakesV tr]
    (e : Env0 f k rt S σ0 L p b0 m0) (ha : a < 21) (hl : f.off + 4 ≤ a)
    (hA : AtC k m0 σ0 S p b0 (cQ f a) (fun g d ↦ ∃ v, 1000 ≤ v ∧
      (g 21).toNat = v ∧ (g 23).toNat = v % 10000 ∧ (g 24).toNat = v / 10000 ∧
        NP f rt σ0 L p b0 m0 n v a g d) g st) :
    Eventually tr (fun st' ↦ ∃ g', AtC k m0 σ0 S p b0 (cM f a) (fun g d ↦ ∃ v, 1000 ≤ v ∧
      (g 21).toNat = v ∧ (g 24).toNat = v / 10000 ∧ Pair g 25 (v % 10000 / 100) ∧ Pair g 26 (v % 10000 % 100) ∧
        NP f rt σ0 L p b0 m0 n v a g d) g' st') st := by
  obtain ⟨l, hw, hl⟩ := one_spec (e.ok.q a ha hl)
  obtain ⟨-, hst, hok, hcov, hwr⟩ := edge_spec hl
  obtain ⟨v, hv, h21, h23, h24, hn⟩ := hA.p
  have hlt : (((cQ f a).envAt k g st.data).vars 23).toNat < 10000 := by
    show (g 23).toNat < _
    omega
  have h1 : (i1E.eval ((cQ f a).envAt k g st.data)).toNat = v % 10000 / 100 :=
    (i1_eval hlt).trans (congrArg (· / 100) h23)
  have h2 : (i2E.eval ((cQ f a).envAt k g st.data)).toNat = v % 10000 % 100 :=
    (i2_eval hlt).trans (congrArg (· % 100) h23)
  have p1 := pair_eval h1
  have p2 := pair_eval ((z16_eval (by omega)).trans h2)
  refine walkV e.hp hA hw ⟨ret_at hst, trivial⟩ ⟨?_, trivial⟩
  intro st1 ⟨hm, _, hpc⟩
  rw [hst] at hpc
  obtain ⟨t, ht, hby, hd⟩ := hn.buf
  refine .done _ ⟨_, nextRdV (B := cM f a) e.w.rt e.F (fun _ ↦ .inr) hA hm hpc (p := 1) (Nat.le_refl 1) hok rfl rfl rfl ?_
    (fun _ h ↦ by cases h) hcov ?_ ⟨v, hv, h21, h24, p1, p2, wleaf e.w e.F hA rfl hm (edge_writes hok) hn.run,
      hn.n20, hn.nlt, hn.lt, hn.pow, t, ht, buf_keep hA rfl e.w.rt.1 e.F hm hwr (by decide) ht hby, hd⟩⟩
  · intro q hq
    have hq' : q ∈ ([(pairAt (.var 22), 1, 0), (pairAt (z16 (.var 23)), 2, 0)] : List (Sym × Nat × Int)) := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl
    · exact alias_ok (r := 1) (s := 2) (b := gOf sM ((cQ f a).envAt k g st.data) 25) rfl rfl
    · exact alias_ok (r := 2) (s := 2) (b := gOf sM ((cQ f a).envAt k g st.data) 26) rfl rfl
  · intro r hr x hx
    rcases r with _ | _ | _ | r
    · omega
    · obtain rfl : ((pairAt i1E).eval ((cQ f a).envAt k g st.data), 2) = x := Option.some.inj hx
      rw [p1]
      exact pair_own e.w e.F e.rd (by omega)
    · obtain rfl : ((pairAt (z16 i2E)).eval ((cQ f a).envAt k g st.data), 2) = x := Option.some.inj hx
      rw [p2]
      exact pair_own e.w e.F e.rd (by omega)
    · cases hx

/-- **The loop's two pairs**: again the loop's head, or after the loop. -/
private theorem stepM {tr : Steps} [TakesV tr]
    (e : Env0 f k rt S σ0 L p b0 m0) (ha : a < 21) (hl : f.off + 4 ≤ a)
    (hA : AtC k m0 σ0 S p b0 (cM f a) (fun g d ↦ ∃ v, 1000 ≤ v ∧
      (g 21).toNat = v ∧ (g 24).toNat = v / 10000 ∧ Pair g 25 (v % 10000 / 100) ∧ Pair g 26 (v % 10000 % 100) ∧
        NP f rt σ0 L p b0 m0 n v a g d) g st) :
    Eventually tr (fun st' ↦
      (∃ g', AtC k m0 σ0 S p b0 (cL f (a - 4)) (fun g d ↦ ∃ v, 1000 ≤ v ∧ (g 21).toNat = v ∧
        NP f rt σ0 L p b0 m0 n v (a - 4) g d) g' st') ∨
      ∃ g', AtC k m0 σ0 S p b0 (cT f (a - 4)) (fun g d ↦ ∃ v, v < 1000 ∧ (g 21).toNat = v ∧
        NP f rt σ0 L p b0 m0 n v (a - 4) g d) g' st') st := by
  obtain ⟨l, l', hw, hl1, hl2⟩ := two_spec (e.ok.m a ha hl)
  rw [Bool.and_eq_true] at hl1 hl2
  obtain ⟨hcs, hst, hok, hcov, hwr⟩ := edge_spec hl1.1
  obtain ⟨hcs', hst', hok', hcov', hwr'⟩ := edge_spec hl2.1
  obtain ⟨v, hv, h21, h24, p1, p2, hn⟩ := hA.p
  have hlt : (((cM f a).envAt k g st.data).vars 21).toNat < f.max := by
    show (g 21).toNat < _
    rw [h21]
    exact hn.lt
  have hlt4 : ((Sym.var 24).eval ((cM f a).envAt k g st.data)).toNat < f.max := by
    show (g 24).toNat < _
    rw [h24]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn.lt
  have hloop := e.sem.loop hlt
  rw [show (((cM f a).envAt k g st.data).vars 21).toNat = v from h21] at hloop
  have htab := table_here e.w e.F e.rd e.tab hA rfl rfl
  have b1 := pair_bytes (env := (cM f a).envAt k g st.data) (r := 1)
    ((Env.base_eq (env := (cM f a).envAt k g st.data) (r := 1) (b := g 25) (n := 2) rfl).trans p1) (by omega) htab
  have b2 := pair_bytes (env := (cM f a).envAt k g st.data) (r := 2)
    ((Env.base_eq (env := (cM f a).envAt k g st.data) (r := 2) (b := g 26) (n := 2) rfl).trans p2) (by omega) htab
  obtain ⟨t, ht, hby, hd⟩ := hn.buf
  -- both leaves write the same
  have key : ∀ (l : Leaf) (st1 : MachineState), pairs a l = true →
      writesWithin l.S [(0, 8 + a, 12 + a)] = true → writesWithin l.S [(0, 0, 48)] = true →
      Match ((cM f a).envAt k g st.data) l.S st1.data → ∀ g', (g' 20).toNat = n →
      NP f rt σ0 L p b0 m0 n (v / 10000) (a - 4) g' st1.data := by
    intro l st1 hpr hwr hw48 hm g' hg'
    rw [pairs, Bool.and_eq_true] at hpr
    have w1 := wrote_spec hpr.1
    have w2 := wrote_spec hpr.2
    refine ⟨wleaf e.w e.F hA rfl hm hw48 hn.run, hg', hn.nlt, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn.lt, ?_,
      ([UInt8.ofNat (48 + v % 10000 / 100 / 10), UInt8.ofNat (48 + v % 10000 / 100 % 10)] ++
        [UInt8.ofNat (48 + v % 10000 % 100 / 10), UInt8.ofNat (48 + v % 10000 % 100 % 10)]) ++ t, ?_, ?_, ?_⟩
    · rw [show a - 4 - f.off = a - f.off - 4 by omega]
      exact pow_div (j := 4) hn.pow (by omega)
    · rw [List.length_append, ht]
      show 4 + (20 - a) = _
      omega
    · refine buf_ext (ds := [UInt8.ofNat (48 + v % 10000 / 100 / 10), UInt8.ofNat (48 + v % 10000 / 100 % 10)] ++
        [UInt8.ofNat (48 + v % 10000 % 100 / 10), UInt8.ofNat (48 + v % 10000 % 100 % 10)]) ht
        (show 4 ≤ a by omega) hby (fun o h1 h2 ↦ frame_old hA rfl e.w.rt.1 e.F hm hwr (by omega) (by omega)) ?_
      have c0 := (frame_new hA rfl hm (by omega) (w1 0 (by decide))).trans (congrArg some b1.1)
      have c1 := (frame_new hA rfl hm (by omega) (w1 1 (by decide))).trans (congrArg some b1.2)
      have c2 := (frame_new hA rfl hm (by omega) (w2 0 (by decide))).trans (congrArg some b2.1)
      have c3 := (frame_new hA rfl hm (by omega) (w2 1 (by decide))).trans (congrArg some b2.2)
      rw [show 8 + a + 0 = 12 + (a - 4) + 0 by omega] at c0
      rw [show 8 + a + 1 = 12 + (a - 4) + 1 by omega] at c1
      rw [show 10 + a + 0 = 12 + (a - 4) + 2 by omega] at c2
      rw [show 10 + a + 1 = 12 + (a - 4) + 3 by omega] at c3
      intro i hi
      have hi4 : i < 4 := hi
      rcases i with _ | _ | _ | _ | i
      · exact c0
      · exact c1
      · exact c2
      · exact c3
      · omega
    · rw [← List.append_assoc, ← dig_four hv, hd]
  refine walkV e.hp hA hw ⟨ret_at hst, ret_at hst', trivial⟩ ⟨?_, ?_, trivial⟩
  · intro st1 ⟨hm, hc, hpc⟩
    rw [hst] at hpc
    rw [hcs] at hc
    have h7 := of_decide_eq_true (hloop.symm.trans hc.1)
    exact .done _ (.inl ⟨_, nextV (B := cL f (a - 4)) hA hm hpc hok rfl rfl hcov ⟨v / 10000, by omega,
      (congrArg BitVec.toNat (e.sem.mv _ hlt4)).trans h24, key l st1 hl1.2 hwr (edge_writes hok) hm _ hn.n20⟩⟩)
  · intro st1 ⟨hm, hc, hpc⟩
    rw [hst'] at hpc
    rw [hcs'] at hc
    have h7 := of_decide_eq_false (hloop.symm.trans hc.1)
    exact .done _ (.inr ⟨_, nextV (B := cT f (a - 4)) hA hm hpc hok' rfl rfl hcov' ⟨v / 10000, by omega, h24,
      key l' st1 hl2.2 hwr' (edge_writes hok') hm _ hn.n20⟩⟩)

/-- **The loop.** -/
private theorem loop {tr : Steps} [TakesV tr]
    (e : Env0 f k rt S σ0 L p b0 m0) (a : Nat) : ∀ {g : Nat → BitVec 64} {st : MachineState},
    a < 21 → AtC k m0 σ0 S p b0 (cL f a) (fun g d ↦ ∃ v, 1000 ≤ v ∧ (g 21).toNat = v ∧
      NP f rt σ0 L p b0 m0 n v a g d) g st →
    Eventually tr (fun st' ↦ ∃ a' g', a' < 21 ∧ f.off ≤ a' ∧
      AtC k m0 σ0 S p b0 (cT f a') (fun g d ↦ ∃ v, v < 1000 ∧ (g 21).toNat = v ∧
        NP f rt σ0 L p b0 m0 n v a' g d) g' st') st := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro g st ha hA
    have hl : f.off + 4 ≤ a := by
      obtain ⟨v, hv, -, hn⟩ := hA.p
      have := pow_ge (j := 3) hn.pow hv
      omega
    refine Eventually.bindR (stepL e ha hl hA) fun _ ⟨_, h⟩ ↦ Eventually.bindR (stepQ e ha hl h) fun _ ⟨_, h⟩ ↦
      Eventually.bindR (stepM e ha hl h) fun _ h ↦ ?_
    rcases h with ⟨g', h⟩ | ⟨g', h⟩
    · exact ih (a - 4) (by omega) (by omega) h
    · exact .done _ ⟨a - 4, g', by omega, by omega, h⟩

/-- After the loop: the test for a last pair. -/
private theorem stepT {tr : Steps} [TakesV tr]
    (e : Env0 f k rt S σ0 L p b0 m0) (ha : a < 21) (hl : f.off ≤ a)
    (hA : AtC k m0 σ0 S p b0 (cT f a) (fun g d ↦ ∃ v, v < 1000 ∧ (g 21).toNat = v ∧
      NP f rt σ0 L p b0 m0 n v a g d) g st) :
    Eventually tr (fun st' ↦
      (∃ g', AtC k m0 σ0 S p b0 (cV f a) (fun g d ↦ ∃ v, v < 10 ∧ (g 21).toNat = v ∧
        NP f rt σ0 L p b0 m0 n v a g d) g' st') ∨
      ∃ g', AtC k m0 σ0 S p b0 (cU f a) (fun g d ↦ ∃ v, 10 ≤ v ∧ v < 1000 ∧ (g 21).toNat = v / 100 ∧
        Pair g 25 (v % 100) ∧ NP f rt σ0 L p b0 m0 n v a g d) g' st') st := by
  obtain ⟨l, l', hw, hl1, hl2⟩ := two_spec (e.ok.t a ha hl)
  obtain ⟨hcs, hst, hok, hcov, hwr⟩ := edge_spec hl1
  obtain ⟨hcs', hst', hok', hcov', hwr'⟩ := edge_spec hl2
  obtain ⟨v, hv, h21, hn⟩ := hA.p
  have h21' : (((cT f a).envAt k g st.data).vars 21).toNat = v := h21
  have ht := e.sem.t (env := (cT f a).envAt k g st.data) (by rw [h21']; exact hn.lt)
  have hlt : (((cT f a).envAt k g st.data).vars 21).toNat < 1000 := by rw [h21']; exact hv
  have p1 := pair_eval ((iU_eval e.sem hlt).trans (congrArg (· % 100) h21'))
  rw [h21'] at ht
  obtain ⟨t, htl, hby, hd⟩ := hn.buf
  refine walkV e.hp hA hw ⟨ret_at hst, ret_at hst', trivial⟩ ⟨?_, ?_, trivial⟩
  · intro st1 ⟨hm, hc, hpc⟩
    rw [hst] at hpc
    rw [hcs] at hc
    exact .done _ (.inl ⟨_, nextV (B := cV f a) hA hm hpc hok rfl rfl hcov ⟨v,
      of_decide_eq_true (ht.symm.trans hc.1), h21, wleaf e.w e.F hA rfl hm (edge_writes hok) hn.run, hn.n20, hn.nlt,
      hn.lt, hn.pow, t, htl, buf_keep hA rfl e.w.rt.1 e.F hm hwr (by decide) htl hby, hd⟩⟩)
  · intro st1 ⟨hm, hc, hpc⟩
    rw [hst'] at hpc
    rw [hcs'] at hc
    have h10 := of_decide_eq_false (ht.symm.trans hc.1)
    refine .done _ (.inr ⟨_, nextRdV (B := cU f a) e.w.rt e.F (fun _ ↦ .inr) hA hm hpc (p := 1) (Nat.le_refl 1) hok' rfl rfl rfl ?_
      (fun _ h ↦ by cases h) hcov' ?_ ⟨v, by omega, hv, (e.sem.u hlt).trans (congrArg (· / 100) h21'), p1,
        wleaf e.w e.F hA rfl hm (edge_writes hok') hn.run, hn.n20, hn.nlt, hn.lt, hn.pow, t, htl,
        buf_keep hA rfl e.w.rt.1 e.F hm hwr' (by decide) htl hby, hd⟩⟩)
    · intro q hq
      obtain rfl : q = (pairAt (.var 22), 1, 0) := List.mem_singleton.mp hq
      exact alias_ok (r := 1) (s := 2) (b := gOf (sU f) ((cT f a).envAt k g st.data) 25) rfl rfl
    · intro r hr x hx
      rcases r with _ | _ | r
      · omega
      · obtain rfl : ((pairAt (iUE f)).eval ((cT f a).envAt k g st.data), 2) = x := Option.some.inj hx
        rw [p1]
        exact pair_own e.w e.F e.rd (by omega)
      · cases hx

/-- The last pair. -/
private theorem stepU {tr : Steps} [TakesV tr]
    (e : Env0 f k rt S σ0 L p b0 m0) (ha : a < 21) (hl : f.off + 2 ≤ a)
    (hA : AtC k m0 σ0 S p b0 (cU f a) (fun g d ↦ ∃ v, 10 ≤ v ∧ v < 1000 ∧ (g 21).toNat = v / 100 ∧
        Pair g 25 (v % 100) ∧ NP f rt σ0 L p b0 m0 n v a g d) g st) :
    Eventually tr (fun st' ↦
      ∃ g', AtC k m0 σ0 S p b0 (cV f (a - 2)) (fun g d ↦ ∃ v, v < 10 ∧ (g 21).toNat = v ∧
        NP f rt σ0 L p b0 m0 n v (a - 2) g d) g' st') st := by
  obtain ⟨l, hw, hl1⟩ := one_spec (e.ok.u a ha hl)
  rw [Bool.and_eq_true] at hl1
  obtain ⟨-, hst, hok, hcov, hwr⟩ := edge_spec hl1.1
  have w1 := wrote_spec hl1.2
  obtain ⟨v, h10, hv, h21, p1, hn⟩ := hA.p
  have hlt : ((Sym.var 21).eval ((cU f a).envAt k g st.data)).toNat < f.max := by
    show (g 21).toNat < _
    rw [h21]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn.lt
  have htab := table_here e.w e.F e.rd e.tab hA rfl rfl
  have b1 := pair_bytes (env := (cU f a).envAt k g st.data) (r := 1)
    ((Env.base_eq (env := (cU f a).envAt k g st.data) (r := 1) (b := g 25) (n := 2) rfl).trans p1) (by omega) htab
  obtain ⟨t, ht, hby, hd⟩ := hn.buf
  refine walkV e.hp hA hw ⟨ret_at hst, trivial⟩ ⟨?_, trivial⟩
  intro st1 ⟨hm, _, hpc⟩
  rw [hst] at hpc
  refine .done _ ⟨_, nextV (B := cV f (a - 2)) hA hm hpc hok rfl rfl hcov ⟨v / 100, by omega,
    (congrArg BitVec.toNat (e.sem.mv _ hlt)).trans h21, wleaf e.w e.F hA rfl hm (edge_writes hok) hn.run, hn.n20,
    hn.nlt, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn.lt, ?_,
    [UInt8.ofNat (48 + v % 100 / 10), UInt8.ofNat (48 + v % 100 % 10)] ++ t, ?_, ?_, ?_⟩⟩
  · rw [show a - 2 - f.off = a - f.off - 2 by omega]
    exact pow_div (j := 2) hn.pow (by omega)
  · rw [List.length_append, ht]
    show 2 + (20 - a) = _
    omega
  · refine buf_ext (ds := [UInt8.ofNat (48 + v % 100 / 10), UInt8.ofNat (48 + v % 100 % 10)]) ht
      (show 2 ≤ a by omega) hby (fun o h1 h2 ↦ frame_old hA rfl e.w.rt.1 e.F hm hwr (by omega) (by omega)) ?_
    have c0 := (frame_new hA rfl hm (by omega) (w1 0 (by decide))).trans (congrArg some b1.1)
    have c1 := (frame_new hA rfl hm (by omega) (w1 1 (by decide))).trans (congrArg some b1.2)
    rw [show 10 + a + 0 = 12 + (a - 2) + 0 by omega] at c0
    rw [show 10 + a + 1 = 12 + (a - 2) + 1 by omega] at c1
    intro i hi
    have hi2 : i < 2 := hi
    rcases i with _ | _ | i
    · exact c0
    · exact c1
    · omega
  · rw [← List.append_assoc, ← dig_two h10, hd]

/-- **The last digit's tests**: a last digit `c`, that `0` has too, or the text is written. -/
private theorem stepV {tr : Steps} [TakesV tr]
    (e : Env0 f k rt S σ0 L p b0 m0) (ha : a < 21) (hl : f.off ≤ a)
    (hA : AtC k m0 σ0 S p b0 (cV f a) (fun g d ↦ ∃ v, v < 10 ∧ (g 21).toNat = v ∧
      NP f rt σ0 L p b0 m0 n v a g d) g st) :
    Eventually tr (fun st' ↦
      (f.off + 1 ≤ a ∧ ∃ g', AtC k m0 σ0 S p b0 (cW f a) (fun g d ↦ ∃ c, c < 10 ∧ Pair g 25 c ∧
        TP rt σ0 L p b0 m0 n a [UInt8.ofNat (48 + c)] d) g' st') ∨
      ∃ g', AtC k m0 σ0 S p b0 (cX f a) (fun _ d ↦ TP rt σ0 L p b0 m0 n a [] d) g' st') st := by
  obtain ⟨l, l', l'', hw, hl1, hl2, hl3⟩ := three_spec (e.ok.v a ha hl)
  obtain ⟨hcs, hst, hok, hcov, hwr⟩ := edge_spec hl1
  obtain ⟨hcs', hst', hok', hcov', hwr'⟩ := edge_spec hl2
  obtain ⟨hcs'', hst'', hok'', hcov'', hwr''⟩ := edge_spec hl3
  obtain ⟨v, hv, h21, hn⟩ := hA.p
  have h21' : (((cV f a).envAt k g st.data).vars 21).toNat = v := h21
  have h20' : (((cV f a).envAt k g st.data).vars 20).toNat = n := hn.n20
  obtain ⟨t, ht, hby, hd⟩ := hn.buf
  have hoff := e.ok.lo.2
  have z1 := e.sem.z (env := (cV f a).envAt k g st.data) 21 (by rw [h21']; exact hn.lt)
  rw [h21'] at z1
  have p1 := pair_eval ((iW_eval (env := (cV f a).envAt k g st.data) (by rw [h21']; exact hv)).trans h21')
  -- the two leaves at `cW`
  have toW : ∀ (l : Leaf) (st1 : MachineState), edgeOk2 sW (cV f a) (cW f a) 1 l.S [(0, 0, 48)] = true →
      ((cV f a).dirty ++ [(0, 0, 48)]).all (covered sW [] (cV f a) (cW f a)) = true →
      writesWithin l.S [(0, 0, 0)] = true → Match ((cV f a).envAt k g st.data) l.S st1.data →
      st1.pc = Host.addrOf (k + (cW f a).i) → [UInt8.ofNat (48 + v)] ++ t = text n →
      ∃ g', AtC k m0 σ0 S p b0 (cW f a) (fun g d ↦ ∃ c, c < 10 ∧ Pair g 25 c ∧
        TP rt σ0 L p b0 m0 n a [UInt8.ofNat (48 + c)] d) g' st1 := by
    intro l st1 hok hcov hwr hm hpc htx
    refine ⟨_, nextRdV (B := cW f a) e.w.rt e.F (fun _ ↦ .inr) hA hm hpc (p := 1) (Nat.le_refl 1) hok rfl rfl rfl ?_
      (fun _ h ↦ by cases h) hcov ?_ ⟨v, hv, p1, wleaf e.w e.F hA rfl hm (edge_writes hok) hn.run, t, ht,
        buf_keep hA rfl e.w.rt.1 e.F hm hwr (by decide) ht hby, htx⟩⟩
    · intro q hq
      obtain rfl : q = (pairAt (.var 22), 1, 0) := List.mem_singleton.mp hq
      exact alias_ok (r := 1) (s := 2) (b := gOf sW ((cV f a).envAt k g st.data) 25) rfl rfl
    · intro r hr x hx
      rcases r with _ | _ | r
      · omega
      · obtain rfl : ((pairAt iWE).eval ((cV f a).envAt k g st.data), 2) = x := Option.some.inj hx
        rw [p1]
        exact pair_own e.w e.F e.rd (by omega)
      · cases hx
  -- the number is `0`, or not
  have z0 := e.sem.z (env := (cV f a).envAt k g st.data) 20 (by rw [h20']; exact hn.nlt)
  rw [h20'] at z0
  by_cases h0 : n = 0
  · -- `0`
    have hnil : dig v ++ t = [] := by rw [hd, h0, dig_zero]
    obtain ⟨hv0, ht0⟩ := List.append_eq_nil_iff.mp hnil
    have ha20 : a = 20 := by
      rw [ht0] at ht
      have : 0 = 20 - a := ht
      omega
    have hvz : v = 0 := by
      rcases Nat.eq_zero_or_pos v with h | h
      · exact h
      · rw [dig_pos h, text_lt hv] at hv0
        cases hv0
    refine walkV e.hp hA hw ⟨ret_at hst, ret_at hst', ret_at hst'', trivial⟩
      ⟨?_, ?_, ?_, trivial⟩
    · intro st1 ⟨hm, _, hpc⟩
      rw [hst] at hpc
      refine .done _ (.inl ⟨by omega, toW l st1 hok hcov hwr hm hpc ?_⟩)
      have h : text n = [UInt8.ofNat (48 + 0)] := by rw [h0]; exact text_lt (by decide)
      rw [h, hvz, ht0, List.append_nil]
    · intro st1 ⟨_, hc, _⟩
      rw [hcs'] at hc
      exact absurd (show true = false from (decide_eq_true h0).symm.trans (z0.symm.trans hc.2.1)) (by decide)
    · intro st1 ⟨_, hc, _⟩
      rw [hcs''] at hc
      exact absurd (show true = false from (decide_eq_true h0).symm.trans (z0.symm.trans hc.2.1)) (by decide)
  · have htx : dig v ++ t = text n := by rw [hd, dig_pos (by omega)]
    refine walkV e.hp hA hw ⟨ret_at hst, ret_at hst', ret_at hst'', trivial⟩
      ⟨?_, ?_, ?_, trivial⟩
    · intro st1 ⟨_, hc, _⟩
      rw [hcs] at hc
      exact absurd (of_decide_eq_true (z0.symm.trans hc.1)) h0
    · intro st1 ⟨hm, hc, hpc⟩
      rw [hst'] at hpc
      rw [hcs'] at hc
      have hvz := of_decide_eq_true (z1.symm.trans hc.1)
      rw [hvz, dig_zero] at htx
      exact .done _ (.inr ⟨_, nextV (B := cX f a) hA hm hpc hok' rfl rfl hcov'
        ⟨wleaf e.w e.F hA rfl hm (edge_writes hok') hn.run, t, ht,
          buf_keep hA rfl e.w.rt.1 e.F hm hwr' (by decide) ht hby, htx⟩⟩)
    · intro st1 ⟨hm, hc, hpc⟩
      rw [hst''] at hpc
      rw [hcs''] at hc
      have hvz := of_decide_eq_false (z1.symm.trans hc.1)
      have := pow_ge (j := 0) hn.pow (by rw [Nat.pow_zero]; omega)
      rw [dig_pos (by omega), text_lt hv] at htx
      exact .done _ (.inl ⟨by omega, toW l'' st1 hok'' hcov'' hwr'' hm hpc htx⟩)

/-- The last digit. -/
private theorem stepW {tr : Steps} [TakesV tr]
    (e : Env0 f k rt S σ0 L p b0 m0) (ha : a < 21) (hl : f.off + 1 ≤ a)
    (hA : AtC k m0 σ0 S p b0 (cW f a) (fun g d ↦ ∃ c, c < 10 ∧ Pair g 25 c ∧
      TP rt σ0 L p b0 m0 n a [UInt8.ofNat (48 + c)] d) g st) :
    Eventually tr (fun st' ↦
      ∃ g', AtC k m0 σ0 S p b0 (cX f (a - 1)) (fun _ d ↦ TP rt σ0 L p b0 m0 n (a - 1) [] d) g' st') st := by
  obtain ⟨l, hw, hl1⟩ := one_spec (e.ok.w a ha hl)
  rw [Bool.and_eq_true] at hl1
  obtain ⟨-, hst, hok, hcov, hwr⟩ := edge_spec hl1.1
  have w1 := wrote_spec hl1.2
  obtain ⟨c, hc, p1, hr, t, ht, hby, htx⟩ := hA.p
  have htab := table_here e.w e.F e.rd e.tab hA rfl rfl
  have b1 := digit_byte (env := (cW f a).envAt k g st.data)
    ((Env.base_eq (env := (cW f a).envAt k g st.data) (r := 1) (b := g 25) (n := 2) rfl).trans p1) hc htab
  refine walkV e.hp hA hw ⟨ret_at hst, trivial⟩ ⟨?_, trivial⟩
  intro st1 ⟨hm, _, hpc⟩
  rw [hst] at hpc
  refine .done _ ⟨_, nextV (B := cX f (a - 1)) hA hm hpc hok rfl rfl hcov
    ⟨wleaf e.w e.F hA rfl hm (edge_writes hok) hr, [UInt8.ofNat (48 + c)] ++ t, ?_, ?_, htx⟩⟩
  · rw [List.length_append, ht]
    show 1 + (20 - a) = _
    omega
  · refine buf_ext (ds := [UInt8.ofNat (48 + c)]) ht (show 1 ≤ a by omega) hby
      (fun o h1 h2 ↦ frame_old hA rfl e.w.rt.1 e.F hm hwr (by omega) (by omega)) ?_
    have c0 := (frame_new hA rfl hm (by omega) (w1 0 (by decide))).trans (congrArg some b1)
    rw [show 11 + a + 0 = 12 + (a - 1) + 0 by omega] at c0
    intro i hi
    have hi1 : i < 1 := hi
    rcases i with _ | i
    · exact c0
    · omega

/-- **The call of `pad_integral` and the return.** -/
private theorem stepX {tr : Steps} [TakesV tr]
    {Sf : Nat} (e : Env0 f k rt S σ0 L p b0 m0) (hS : Sf + 48 ≤ S) (ha : a < 21) (hl : f.off ≤ a)
    (hc : FCtx rt S σ0 L p b0 (reg m0 .rsi) m0)
    (hpad : ∀ σ b, WSpec tr padIntSym rt Sf σ L p b (text n) (PadIntPre rt Sf σ L p b (text n)))
    (hA : AtC k m0 σ0 S p b0 (cX f a) (fun _ d ↦ TP rt σ0 L p b0 m0 n a [] d) g st) :
    Eventually tr (fun st' ↦ (st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      WPost rt S σ0 L p b0 (text n) m0 st'.data ∧ OkRet st'.data) ∨ WStop b0 (b0.text.length + (text n).length) st') st := by
  obtain ⟨l, hw, hl1⟩ := one_spec (e.ok.x a ha hl)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl1
  obtain ⟨-, hst, hok, hcov, hwr, hrsp, hrdi, hrsi, hr8, hr9⟩ := hl1
  obtain ⟨hr, t, ht, hby, htx⟩ := hA.p
  have htx' : t = text n := htx
  subst htx'
  have hw48 : writesWithin l.S [(0, 0, 48)] = true := by
    simp only [callOk2, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.2
  suffices h : Eventually tr (fun st2 ↦ (∃ g', AtC k m0 σ0 S p b0 (cY f)
      (fun g d ↦ ∃ σ b, b.text = b0.text ++ text n ∧ Run rt σ0 L p b0 m0 σ b d ∧ (g 30).setWidth 8 = 0#8 ∧
        CapLe b0 b (b0.text.length + (text n).length)) g' st2) ∨
        WStop b0 (b0.text.length + (text n).length) st2) st by
    refine Eventually.bindR h fun st h ↦ ?_
    rcases h with ⟨g, hA⟩ | h
    swap
    · exact .done _ (.inr h)
    obtain ⟨l, hw, hl1⟩ := one_spec e.ok.y
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hl1
    obtain ⟨-, hst, hok, hax⟩ := hl1
    obtain ⟨σ, b, htx, hr, hal, hcl⟩ := hA.p
    refine walkV e.hp hA hw ⟨by show Stop.RetOk _ _ l.stop; rw [hst]; trivial, trivial⟩ ⟨?_, trivial⟩
    intro st1 ⟨hm, _, hpc⟩
    rw [hst] at hpc
    obtain ⟨h1, h2, h3⟩ := wret e.w e.F hA rfl hm hpc hok rfl hr htx hcl
    refine .done _ (.inl ⟨h1, h2, h3, ?_⟩)
    show (reg st1.data .rax).setWidth 8 = 0#8
    rw [show reg st1.data .rax = _ from hm.regs .rax _ hax]
    exact hal
  refine walkV e.hp hA hw ⟨by show Stop.RetOk _ _ l.stop; rw [hst]; exact rfl, trivial⟩ ⟨?_, trivial⟩
  intro st1 ⟨hm, _, hpc⟩
  rw [hst] at hpc
  have hr1 := wleaf e.w e.F hA rfl hm hw48 hr
  have hd := rsp_leaf hA.toAt2 rfl hm hrsp
  have hdi : reg st1.data .rdi = reg m0 .rsi := (hm.regs .rdi _ hrdi).trans (hA.fixed.regs .rsi)
  have h8 : reg st1.data .r8 = rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 (12 + a) :=
    (hm.regs .r8 _ hr8).trans (ptr0 hA.toAt2 rfl (12 + a))
  have hs := e.w.rt.1
  refine wcall (B := cY f) e.w hS hA rfl rfl hm hw48 hrsp hr hpc (hpad σ0 b0) (Nat.le_refl _) (Nat.le_max_left _ _)
    { c := by
        rw [hdi]
        exact hc.move hr1 hS hd fun q hq ↦ rd_leaf e.w e.F hA rfl rfl hm hw48 hq
      rsi := hm.regs .rsi _ hrsi
      len := by
        rw [show reg st1.data .r9 = _ from hm.regs .r9 _ hr9, ht]
        show (BitVec.ofNat 64 (20 - a)).toNat = _
        rw [BitVec.toNat_ofNat]
        omega
      bytes := by
        rw [h8]
        exact buf_keep hA rfl hs e.F hm hwr (by decide) ht hby
      rd := by
        rw [h8]
        refine ⟨?_, fun i hi ↦ ?_⟩
        · have h1 := frame_toNat hs e.F (i := 12 + a) (by omega)
          have h2 := hs.1
          have h3 := hs.2.1
          unfold NoWrap
          rw [h1]
          omega
        · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact hr1.rd_frame e.w hS hd (by omega) (by omega) } rfl (σs := []) hok rfl rfl hcov
    fun d2 σ' b' ht hc hr hok ↦ ⟨σ', b', ht, hr, hok, hc⟩

/-- **The entry.** -/
private theorem stepE {tr : Steps} [TakesV tr]
    (e : Env0 f k rt S σ0 L p b0 m0) (hn : n < f.max) (hnum : WordAt m0.dmem (reg m0 .rdi) f.lo n)
    (hrd : RdN S σ0 p b0 m0 (reg m0 .rdi) f.lo) :
    Eventually tr (fun st' ↦
      (∃ g', AtC k m0 σ0 S p b0 (cT f 20) (fun g d ↦ ∃ v, v < 1000 ∧ (g 21).toNat = v ∧
        NP f rt σ0 L p b0 m0 n v 20 g d) g' st') ∨
      ∃ g', AtC k m0 σ0 S p b0 (cL f 20) (fun g d ↦ ∃ v, 1000 ≤ v ∧ (g 21).toNat = v ∧
        NP f rt σ0 L p b0 m0 n v 20 g d) g' st') ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨l, l', hw, hl1, hl2⟩ := two_spec e.ok.e
  obtain ⟨hcs, hst, hok, hcov, -⟩ := edge_spec hl1
  obtain ⟨hcs', hst', hok', hcov', -⟩ := edge_spec hl2
  have hA : AtC k m0 σ0 S p b0 (cE f) (fun _ d ↦ d.df = false) (entryG m0 48 []) ⟨m0, Host.addrOf k⟩ :=
    ent_rdi e.w e.F e.ok.lo.1 hrd
  have hb1 : ((cE f).envAt k (entryG m0 48 []) m0).base 1 = reg m0 .rdi := rdi_base 48 f.lo
  have hv : (((cE f).envAt k (entryG m0 48 []) m0).load 1 0 f.lo).toNat = n := by
    rw [load_wordN (n := f.lo) (v := n) (by rw [hb1, BitVec.add_zero]; exact hnum), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn e.sem.le)
  have hk := e.sem.k (env := (cE f).envAt k (entryG m0 48 []) m0) (by rw [hv]; exact hn)
  rw [hv] at hk
  have hnp : ∀ (g' : Nat → BitVec 64) (d : MachineData), (g' 20).toNat = n → Run rt σ0 L p b0 m0 σ0 b0 d →
      NP f rt σ0 L p b0 m0 n n 20 g' d := fun g' d h20 hr ↦
    ⟨hr, h20, hn, hn, Nat.lt_of_lt_of_le hn e.sem.dec, [], rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i),
      List.append_nil _⟩
  refine walkV e.hp hA hw ⟨ret_at hst, ret_at hst', trivial⟩ ⟨?_, ?_, trivial⟩
  · intro st1 ⟨hm, hc, hpc⟩
    rw [hst] at hpc
    rw [hcs] at hc
    exact .done _ (.inl ⟨_, nextV (B := cT f 20) hA hm hpc hok rfl rfl hcov ⟨n, of_decide_eq_true (hk.symm.trans hc.1),
      hv, hnp _ _ hv (wleaf e.w e.F hA rfl hm (edge_writes hok) e.w.run)⟩⟩)
  · intro st1 ⟨hm, hc, hpc⟩
    rw [hst'] at hpc
    rw [hcs'] at hc
    exact .done _ (.inr ⟨_, nextV (B := cL f 20) hA hm hpc hok' rfl rfl hcov' ⟨n,
      Nat.le_of_not_lt (of_decide_eq_false (hk.symm.trans hc.1)), hv,
      hnp _ _ hv (wleaf e.w e.F hA rfl hm (edge_writes hok') e.w.run)⟩⟩)

/-! ## The contract -/

/-- **A number's `Display::fmt` appends its decimal text**, given `pad_integral`'s contract. -/
public theorem num_spec {tr : Steps} [TakesV tr]
    {Sf : Nat} (hp : NativeRustcX64.Placed f.code k) (hl : Kraken.label! f.label = Host.addrOf k) (ok : f.Ok)
    (sem : f.Sem) (hS : Sf + 48 ≤ S)
    (hpad : ∀ σ b, WSpec tr padIntSym rt Sf σ L p b (text n) (PadIntPre rt Sf σ L p b (text n))) :
    WSpec tr f.label rt S σ0 L p b0 (text n) (NumPre f rt S σ0 L p b0 n) := by
  intro m0 hpre
  rw [hl]
  have e : Env0 f k rt S σ0 L p b0 m0 := ⟨hp, ok, sem, hpre.c.w, by omega, hpre.c.drd, hpre.c.cst.1⟩
  have hn : n < f.max := by
    rw [← hpre.num.2]
    exact ProverAsm.Runtime.wordOf_lt_pow _ _ _
  have tail : ∀ {a : Nat} {g : Nat → BitVec 64} {st : MachineState}, a < 21 → f.off ≤ a →
      AtC k m0 σ0 S p b0 (cT f a) (fun g d ↦ ∃ v, v < 1000 ∧ (g 21).toNat = v ∧
        NP f rt σ0 L p b0 m0 n v a g d) g st →
      Eventually tr (fun st' ↦ (st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
        WPost rt S σ0 L p b0 (text n) m0 st'.data ∧ OkRet st'.data) ∨ WStop b0 (b0.text.length + (text n).length) st') st := by
    intro a g st ha hoff hA
    have last : ∀ {a : Nat} {g : Nat → BitVec 64} {st : MachineState}, a < 21 → f.off ≤ a →
        AtC k m0 σ0 S p b0 (cV f a) (fun g d ↦ ∃ v, v < 10 ∧ (g 21).toNat = v ∧
          NP f rt σ0 L p b0 m0 n v a g d) g st →
        Eventually tr (fun st' ↦ (st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
          WPost rt S σ0 L p b0 (text n) m0 st'.data ∧ OkRet st'.data) ∨ WStop b0 (b0.text.length + (text n).length) st') st := by
      intro a g st ha hoff hA
      refine Eventually.bindR (stepV e ha hoff hA) fun _ h ↦ ?_
      rcases h with ⟨h1, _, h⟩ | ⟨_, h⟩
      · exact Eventually.bindR (stepW e ha h1 h) fun _ ⟨_, h⟩ ↦
          stepX e hS (by omega) (by omega) hpre.c hpad h
      · exact stepX e hS ha hoff hpre.c hpad h
    refine Eventually.bindR (stepT e ha hoff hA) fun _ h ↦ ?_
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact last ha hoff h
    · have h2 : f.off + 2 ≤ a := by
        obtain ⟨v, hv, -, -, -, hn⟩ := h.p
        have := pow_ge (j := 1) hn.pow (by omega)
        omega
      exact Eventually.bindR (stepU e ha h2 h) fun _ ⟨_, h⟩ ↦ last (by omega) (by omega) h
  refine Eventually.bindR (stepE e hn hpre.num hpre.rd) fun _ h ↦ ?_
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · exact tail (by decide) (by have := ok.lo.2; omega) h
  · exact Eventually.bindR (loop e 20 (by decide) h) fun _ ⟨_, _, h1, h2, h⟩ ↦ tail h1 h2 h

/-- **`<usize as Display>::fmt`.** -/
public theorem usize_spec {tr : Steps} [TakesV tr]
    {Sf q : Nat} {bs : List UInt8} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtUsize.code k)
    (hS : Sf + 48 ≤ S) (hpad : ∀ σ b, WSpec tr padIntSym rt Sf σ L p b bs (PadIntPre rt Sf σ L p b bs)) :
    WSpec tr fUsize.label rt S σ0 L p b0 bs (DispPre rt S σ0 L p b0 (.usize q) bs) := by
  intro m0 hpre
  obtain ⟨v, hv, rfl⟩ := hpre.txt
  have hdi : reg m0 .rdi = BitVec.ofNat 64 q := hpre.rdi
  exact num_spec (f := fUsize) (n := v) hp (hp.label (j := 0) rfl) usize_ok usize_sem hS hpad m0
    ⟨hpre.c, by rw [hdi]; exact hv, by rw [hdi]; exact hpre.rd (BitVec.ofNat 64 q, 8) List.mem_cons_self⟩

/-- **`<u32 as Display>::fmt`.** -/
public theorem u32_spec {tr : Steps} [TakesV tr]
    {Sf q : Nat} {bs : List UInt8} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtU32.code k)
    (hS : Sf + 48 ≤ S) (hpad : ∀ σ b, WSpec tr padIntSym rt Sf σ L p b bs (PadIntPre rt Sf σ L p b bs)) :
    WSpec tr fU32.label rt S σ0 L p b0 bs (DispPre rt S σ0 L p b0 (.u32 q) bs) := by
  intro m0 hpre
  obtain ⟨v, hv, rfl⟩ := hpre.txt
  have hdi : reg m0 .rdi = BitVec.ofNat 64 q := hpre.rdi
  exact num_spec (f := fU32) (n := v) hp (hp.label (j := 0) rfl) u32_ok u32_sem hS hpad m0
    ⟨hpre.c, by rw [hdi]; exact hv, by rw [hdi]; exact hpre.rd (BitVec.ofNat 64 q, 4) List.mem_cons_self⟩

end

#guard_axioms usize_spec
#guard_axioms u32_spec

end ProverAsm.Runtime.X64.Fmt.Num
