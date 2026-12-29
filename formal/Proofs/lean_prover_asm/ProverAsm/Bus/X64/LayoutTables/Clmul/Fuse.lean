module

public import Elf.X64.Sym.LinSound
public import ProverAsm.Bus.X64.LayoutTables.Clmul.Arith
public import ProverAsm.Bus.X64.LayoutTables.FieldSym
public import ProverAsm.Bus.X64.LayoutTables.EMul.Arith

/-!
# `clmul`'s vector products, fused

`VPMULUDQ` multiplies the low dwords of two qwords, so the code builds each 64-bit product `x * y` of
its vector part from three (`mul_split`): `((hi x * lo y + hi y * lo x) << 32) + lo x * lo y`. That
sum is not xor-linear in the products, so `Lin.check` cannot read it; `fuse` puts the product
`x * y` in its place (`eval_fuse`), and a `VPSHUFD`'s truncation to 32 bits as a mask.

What a copy of `clmul`'s code computes, from `Lin.check`s on its words, whatever the code around it: `low_of_check`,
the low word; `high_of_check`, the high word from the operands reversed (`eval_revL`); `kmul_of_check`, the two
reduced, the product in `K`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clmul

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- A qword's low dword. -/
def lo32 (x : Sym) : Sym := .bin .and .W64 x (.lit 0xffffffff)

/-- A qword's high dword. -/
def hi32 (x : Sym) : Sym := .bin .and .W64 (.bin .shr .W64 x (.lit 32)) (.lit 0xffffffff)

/-- `p` is the product of `u` and `v`, in either order. -/
def isProd (u v p : Sym) : Bool := p == .bin .mul .W64 u v || p == .bin .mul .W64 v u

/-- `a` is the cross products of `x` and `y` shifted up 32, in either order. -/
def isCross (x y a : Sym) : Bool :=
  match a with
  | .bin .shl .W64 (.bin .add .W64 p q) (.lit 32) =>
    (isProd (hi32 x) (lo32 y) p && isProd (hi32 y) (lo32 x) q) ||
      (isProd (hi32 x) (lo32 y) q && isProd (hi32 y) (lo32 x) p)
  | _ => false

/-- **The products fused**: each `cross + lo x * lo y` of `isCross`, in either order, the product `x * y`, each
truncation to 32 bits a mask. -/
def fuse : Sym → Sym
  | .bin .add .W64 a (.bin .mul .W64 (.bin .and .W64 x (.lit 0xffffffff))
      (.bin .and .W64 y (.lit 0xffffffff))) =>
    if isCross x y a then .bin .mul .W64 (fuse x) (fuse y)
    else .bin .add .W64 (fuse a) (.bin .mul .W64 (.bin .and .W64 (fuse x) (.lit 0xffffffff))
      (.bin .and .W64 (fuse y) (.lit 0xffffffff)))
  | .bin .add .W64 (.bin .mul .W64 (.bin .and .W64 x (.lit 0xffffffff))
      (.bin .and .W64 y (.lit 0xffffffff))) a =>
    if isCross x y a then .bin .mul .W64 (fuse x) (fuse y)
    else .bin .add .W64 (.bin .mul .W64 (.bin .and .W64 (fuse x) (.lit 0xffffffff))
      (.bin .and .W64 (fuse y) (.lit 0xffffffff))) (fuse a)
  | .un .trunc .W32 a => .bin .and .W64 (fuse a) (.lit 0xffffffff)
  | .bin op w a b => .bin op w (fuse a) (fuse b)
  | .un op w a => .un op w (fuse a)
  | s => s


section
variable [Kraken.Labels] (env : Env)

omit [Kraken.Labels] in
theorem trunc32_apply (x : BitVec 64) :
    UnOp.apply .trunc .W32 x = x &&& BitVec.ofNat 64 0xffffffff := by
  have hm : ∀ i < 64, (BitVec.ofNat 64 0xffffffff).getLsbD i = decide (i < 32) := by decide +kernel
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, hm i hi]
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.getLsbD_setWidth]
  by_cases h : i < 32 <;> simp [h, hi]

theorem eval_lo32 (x : Sym) : (lo32 x).eval env = x.eval env &&& 0xffffffff#64 := Lin.and_apply _ _

theorem eval_hi32 (x : Sym) : (hi32 x).eval env = (x.eval env >>> 32) &&& 0xffffffff#64 := by
  simp only [hi32, Sym.eval, Lin.and_apply]
  rw [Lin.shr_apply _ (show 32 < 64 by decide)]

theorem eval_isProd {u v p : Sym} (h : isProd u v p = true) :
    p.eval env = u.eval env * v.eval env := by
  simp only [isProd, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl
  · exact Lin.mul_apply _ _
  · exact (Lin.mul_apply _ _).trans (BitVec.mul_comm _ _)

/-- **A product from three of `VPMULUDQ`.** -/
theorem eval_cross {x y a : Sym} (h : isCross x y a = true) :
    (Sym.bin .add .W64 a (.bin .mul .W64 (lo32 x) (lo32 y))).eval env = x.eval env * y.eval env := by
  unfold isCross at h
  split at h
  · rename_i p q
    rw [mul_split]
    simp only [Sym.eval, Lin.add_apply, Lin.mul_apply, eval_lo32]
    rw [Lin.shl_apply _ (show 32 < 64 by decide)]
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hp, hq⟩ | ⟨hq, hp⟩ <;>
      rw [eval_isProd env hp, eval_isProd env hq, eval_hi32, eval_lo32, eval_hi32, eval_lo32]
    all_goals
      generalize Sym.eval env x >>> 32 &&& 4294967295#64 = A
      generalize Sym.eval env y &&& 4294967295#64 = B
      generalize Sym.eval env y >>> 32 &&& 4294967295#64 = C
      generalize Sym.eval env x &&& 4294967295#64 = D
    · rw [BitVec.mul_comm C D]
      exact BitVec.add_comm _ _
    · rw [BitVec.mul_comm C D, BitVec.add_comm (D * C) (A * B)]
      exact BitVec.add_comm _ _
  · cases h

/-- **`fuse` keeps the value.** -/
theorem eval_fuse (s : Sym) : (fuse s).eval env = s.eval env := by
  fun_induction fuse s with
  | case1 a x y hc ihx ihy =>
    rw [show Sym.bin .add .W64 a (.bin .mul .W64 (.bin .and .W64 x (.lit 0xffffffff))
        (.bin .and .W64 y (.lit 0xffffffff))) = .bin .add .W64 a (.bin .mul .W64 (lo32 x) (lo32 y)) from rfl,
      eval_cross env hc]
    simp only [Sym.eval, ihx, ihy, Lin.mul_apply]
  | case2 a x y _ iha ihx ihy => simp only [Sym.eval, iha, ihx, ihy]
  | case3 x y a _ hc ihx ihy =>
    rw [show Sym.bin .add .W64 (.bin .mul .W64 (.bin .and .W64 x (.lit 0xffffffff))
        (.bin .and .W64 y (.lit 0xffffffff))) a = .bin .add .W64 (.bin .mul .W64 (lo32 x) (lo32 y)) a from rfl]
    have h := eval_cross env hc
    simp only [Sym.eval, Lin.add_apply] at h ⊢
    rw [BitVec.add_comm, h]
    simp only [ihx, ihy, Lin.mul_apply]
  | case4 x y a _ _ ihx ihy iha => simp only [Sym.eval, iha, ihx, ihy]
  | case5 a ih => simp only [Sym.eval, ih, Lin.and_apply, trunc32_apply]
  | case6 op w a b _ _ iha ihb => simp only [Sym.eval, iha, ihb]
  | case7 op w a _ ih => simp only [Sym.eval, ih]
  | case8 => rfl

variable {env}

/-- **The low word**: a word `Lin.check` finds `clmul_low(a, b)`. -/
theorem low_of_check {lo a b : Sym} (h : Lin.check 64 lo (Lin.clmulLowS a b) = true) :
    lo.eval env = NativeRustcVm.Field.clmulLow (a.eval env) (b.eval env) :=
  (Lin.eval_eq_of_check h env).trans (Lin.eval_clmulLowS env a b)

/-- `clmul_low` of the reversals `ra`, `rb` of `a`, `b`, reversed and shifted right by one: `clmul`'s high word. -/
theorem eval_highS {a b ra rb : Sym} (ha : ra.eval env = (a.eval env).reverse)
    (hb : rb.eval env = (b.eval env).reverse) :
    (Sym.bin .shr .W64 (Lin.revS (Lin.clmulLowS ra rb)) (.lit 1)).eval env =
      (NativeRustcVm.Field.clmul (a.eval env) (b.eval env)).2 := by
  show BinOp.apply .shr .W64 ((Lin.revS _).eval env) (BitVec.ofNat 64 1) = _
  rw [Lin.shr_apply _ (show 1 < 64 by decide), Lin.eval_revS,
    show (Lin.clmulLowS ra rb).eval env = NativeRustcVm.Field.clmulLow (ra.eval env) (rb.eval env) from
      Lin.eval_clmulLowS env ra rb, ha, hb]
  rfl

/-- **The high word**: a word whose products fused `Lin.check` finds `clmul_low` of the operands reversed, reversed
and shifted right by one. -/
theorem high_of_check {hi a b ra rb : Sym}
    (h : Lin.check 64 (fuse hi) (.bin .shr .W64 (Lin.revS (Lin.clmulLowS ra rb)) (.lit 1)) = true)
    (ha : ra.eval env = (a.eval env).reverse) (hb : rb.eval env = (b.eval env).reverse) :
    hi.eval env = (NativeRustcVm.Field.clmul (a.eval env) (b.eval env)).2 := by
  rw [← eval_fuse env, Lin.eval_eq_of_check h env, eval_highS ha hb]

/-- **The product in `K`**: a word whose products fused `Lin.check` finds the reduction of the low word and the high
word from the operands reversed. -/
theorem kmul_of_check {s a b ra rb : Sym}
    (h : Lin.check 64 (fuse s)
      (Lin.reduceShortS (Lin.clmulLowS a b) (.bin .shr .W64 (Lin.revS (Lin.clmulLowS ra rb)) (.lit 1))) = true)
    (ha : ra.eval env = (a.eval env).reverse) (hb : rb.eval env = (b.eval env).reverse) :
    s.eval env = NativeRustcVm.Field.kmul (a.eval env) (b.eval env) := by
  have hh := eval_highS (env := env) ha hb
  rw [← eval_fuse env, Lin.eval_eq_of_check h env,
    eval_redS env _ _ (by rw [hh]; exact EMul.clmul_high63 _ _), hh,
    show (Lin.clmulLowS a b).eval env = NativeRustcVm.Field.clmulLow (a.eval env) (b.eval env) from
      Lin.eval_clmulLowS env a b]
  rfl

end

end

end ProverAsm.Bus.X64.LayoutTables.Clmul
