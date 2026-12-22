module

public import Elf.X64.Sym.LinSound

/-!
# Masks and shifts pushed into `or`s and `xor`s, before the xor-linear check (x86-64)

`Lin.lin` reads an `or` as a `xor` only where no bit of both operands can be set (`orOk`). rustc
computes `spread` (`ksquare`) as `(x | x << s) & m`, whose `or` has overlapping bits that the mask
then clears, reads the top bits of such an unmasked `or` by a shift, masks a `xor` of such `or`s, and
shifts across two words with `shld`, `shrd`. `norm` reads a double shift by a literal as two shifts and
their `or` (`shld_eq`, `shrd_eq`) and distributes a mask (`andD`) and a shift (`shrD`, `shlD`) over the
`or`s and `xor`s below it, a 16-bit zero extension being a mask (`zext16_apply`), so that each `or` it
leaves joins values with disjoint bits; it keeps the value (`eval_norm`). `checkN` is `Lin.check` after
`norm` (`eval_eq_of_checkN`).
-/

namespace NativeRustcX64.Sym.Lin

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- `s & n`, the mask pushed into `s`'s `or`s. -/
def andD (n : Nat) : Sym → Sym
  | .bin .or .W64 a b => .bin .or .W64 (andD n a) (andD n b)
  | .bin .xor .W64 a b => .bin .xor .W64 (andD n a) (andD n b)
  | s => .bin .and .W64 s (.lit n)

/-- `s >> k`, the shift pushed into `s`'s `or`s. -/
def shrD (k : Nat) : Sym → Sym
  | .bin .or .W64 a b => .bin .or .W64 (shrD k a) (shrD k b)
  | .bin .xor .W64 a b => .bin .xor .W64 (shrD k a) (shrD k b)
  | s => .bin .shr .W64 s (.lit k)

/-- `s << k`, the shift pushed into `s`'s `or`s. -/
def shlD (k : Nat) : Sym → Sym
  | .bin .or .W64 a b => .bin .or .W64 (shlD k a) (shlD k b)
  | .bin .xor .W64 a b => .bin .xor .W64 (shlD k a) (shlD k b)
  | s => .bin .shl .W64 s (.lit k)

/-- Every mask and shift by a literal pushed into the `or`s below it. -/
def norm : Sym → Sym
  | .bin .and .W64 a (.lit n) => andD n (norm a)
  | .bin .and .W64 (.lit n) a => andD n (norm a)
  | .bin .shr .W64 a (.lit k) => if k < 64 then shrD k (norm a) else .bin .shr .W64 (norm a) (.lit k)
  | .bin .shl .W64 a (.lit k) => if k < 64 then shlD k (norm a) else .bin .shl .W64 (norm a) (.lit k)
  | .tern .shld .W64 a b (.lit k) =>
    if 0 < k ∧ k < 64 then .bin .or .W64 (shlD k (norm a)) (shrD (64 - k) (norm b))
    else .tern .shld .W64 (norm a) (norm b) (.lit k)
  | .tern .shrd .W64 a b (.lit k) =>
    if 0 < k ∧ k < 64 then .bin .or .W64 (shrD k (norm a)) (shlD (64 - k) (norm b))
    else .tern .shrd .W64 (norm a) (norm b) (.lit k)
  | .bin op w a b => .bin op w (norm a) (norm b)
  | .un (.zext .W16) .W32 a => andD 0xFFFF (norm a)
  | .un op w a => .un op w (norm a)
  | s => s

/-- **The check after `norm`.** -/
def checkN (fuel : Nat) (a b : Sym) : Bool := check fuel (norm a) (norm b)

end

public section

variable [Kraken.Labels] (env : Env)

theorem eval_andD (n : Nat) (s : Sym) :
    (andD n s).eval env = s.eval env &&& BitVec.ofNat 64 n := by
  fun_induction andD n s with
  | case1 a b iha ihb =>
    simp only [Sym.eval, or_apply, iha, ihb, BitVec.and_or_distrib_right]
  | case2 a b iha ihb =>
    simp only [Sym.eval, xor_apply, iha, ihb]
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_xor]
    cases (a.eval env)[i] <;> cases (b.eval env)[i] <;> simp
  | case3 s _ _ => simp only [Sym.eval, and_apply]

theorem eval_shrD {k : Nat} (hk : k < 64) (s : Sym) : (shrD k s).eval env = s.eval env >>> k := by
  fun_induction shrD k s with
  | case1 a b iha ihb =>
    simp only [Sym.eval, or_apply, iha, ihb, BitVec.ushiftRight_or_distrib]
  | case2 a b iha ihb =>
    simp only [Sym.eval, xor_apply, iha, ihb, BitVec.ushiftRight_xor_distrib]
  | case3 s _ _ => simp only [Sym.eval, shr_apply _ hk]

theorem eval_shlD {k : Nat} (hk : k < 64) (s : Sym) : (shlD k s).eval env = s.eval env <<< k := by
  fun_induction shlD k s with
  | case1 a b iha ihb =>
    simp only [Sym.eval, or_apply, iha, ihb, BitVec.shiftLeft_or_distrib]
  | case2 a b iha ihb =>
    simp only [Sym.eval, xor_apply, iha, ihb, BitVec.shiftLeft_xor_distrib]
  | case3 s _ _ => simp only [Sym.eval, shl_apply _ hk]

omit [Kraken.Labels] in
theorem zext16_apply (x : BitVec 64) :
    UnOp.apply (.zext .W16) .W32 x = x &&& BitVec.ofNat 64 0xFFFF := by
  have hm : ∀ i < 64, (BitVec.ofNat 64 0xFFFF).getLsbD i = decide (i < 16) := by decide +kernel
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, hm i hi]
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.getLsbD_setWidth]
  by_cases h : i < 16 <;> simp [h, hi] <;> omega

/-- **`norm` keeps the value.** -/
theorem eval_norm (s : Sym) : (norm s).eval env = s.eval env := by
  fun_induction norm s with
  | case1 a n ih => simp only [eval_andD, ih, Sym.eval, and_apply]
  | case2 n a _ ih => simp only [eval_andD, ih, Sym.eval, and_apply, BitVec.and_comm]
  | case3 a k hk ih => simp only [eval_shrD env hk, ih, Sym.eval, shr_apply _ hk]
  | case4 a k hk ih => simp only [Sym.eval, ih]
  | case5 a k hk ih => simp only [eval_shlD env hk, ih, Sym.eval, shl_apply _ hk]
  | case6 a k hk ih => simp only [Sym.eval, ih]
  | case7 a b k hk iha ihb =>
    simp only [Sym.eval, or_apply, eval_shlD env hk.2, eval_shrD env (show 64 - k < 64 by omega), iha, ihb,
      shld_eq _ _ _ (shiftCount_lit hk.2) hk.1 hk.2]
  | case8 a b k _ iha ihb => simp only [Sym.eval, iha, ihb]
  | case9 a b k hk iha ihb =>
    simp only [Sym.eval, or_apply, eval_shrD env hk.2, eval_shlD env (show 64 - k < 64 by omega), iha, ihb,
      shrd_eq _ _ _ (shiftCount_lit hk.2) hk.1 hk.2]
  | case10 a b k _ iha ihb => simp only [Sym.eval, iha, ihb]
  | case11 op w a b _ _ _ _ iha ihb => simp only [Sym.eval, iha, ihb]
  | case12 a ih => simp only [eval_andD, ih, Sym.eval, zext16_apply]
  | case13 op w a _ ih => simp only [Sym.eval, ih]
  | case14 => rfl

/-- **A successful check after `norm`** makes the values equal in every environment. -/
theorem eval_eq_of_checkN {fuel : Nat} {a b : Sym} (h : checkN fuel a b = true) :
    a.eval env = b.eval env := by
  rw [← eval_norm env a, ← eval_norm env b]
  exact eval_eq_of_check h env

end

end NativeRustcX64.Sym.Lin
