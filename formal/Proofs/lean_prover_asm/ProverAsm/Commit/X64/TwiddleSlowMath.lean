module

public import ProverAsm.Commit.X64.TwiddleSpec
public import ProverAsm.Commit.X64.TwiddleSlowExec

/-!
# What `twiddle`'s loops compute from `2^24` on

- `mw j`: entry `j` of row `r = dim - layer - 1` of the evaluations past its first, where bit `j` of
  the block is set, else zero; `xs n`, the XOR of the first `n`. The loops keep `xs` of the entries
  they have read in their lanes, and `xs layer` is the twiddle (`xs_layer`).
- `selS_eval`: a lane `vpmaskmovq` loads under the mask `(x >> (c & 63)) << 63` is the load where
  bit `c` of `x` is set, else zero.
- `halves_eval`: what `vpshufd $238` leaves of lane 1 is the lane.
-/

namespace ProverAsm.Commit.X64.TwiddleSlow

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters LeanVM.Prover ProverAsm.Statement.Commit

public section

/-! ## The masked XOR of a row -/

/-- Entry `j` of row `dim - layer - 1` of the evaluations past its first. -/
@[expose] def ewK (dim layer j : Nat) : K := (nttEvals dim).getD (evalStart dim (dim - layer - 1) + 1 + j) 0

/-- Entry `j`'s word where bit `j` of the block is set, else zero. -/
@[expose] def mw (dim layer block j : Nat) : BitVec 64 :=
  if block.testBit j then (ewK dim layer j).lane.toBitVec else 0

/-- The XOR of the first `n` of the `mw`. -/
@[expose] def xs (dim layer block n : Nat) : BitVec 64 :=
  (List.range n).foldl (fun a j => a ^^^ mw dim layer block j) 0

theorem xs_zero (dim layer block : Nat) : xs dim layer block 0 = 0 := rfl

theorem xs_succ (dim layer block n : Nat) :
    xs dim layer block (n + 1) = xs dim layer block n ^^^ mw dim layer block n := by
  simp [xs, List.range_succ, List.foldl_append]

theorem xs_add (dim layer block i : Nat) : ∀ n, xs dim layer block (i + n) =
    (List.range n).foldl (fun a t => a ^^^ mw dim layer block (i + t)) (xs dim layer block i)
  | 0 => rfl
  | n + 1 => by
    rw [← Nat.add_assoc, xs_succ, xs_add dim layer block i n, List.range_succ, List.foldl_append]
    rfl

/-- **The XOR of a row's `layer` masked entries is the twiddle.** -/
theorem xs_layer {dim layer block : Nat} (hdim : dim ≤ 63) (hl : layer < dim) (hb : block < 2 ^ layer) :
    xs dim layer block layer = (twiddleOf dim layer block).lane.toBitVec := by
  rw [← twiddleOf_evals dim layer block hdim hl hb]
  suffices h : ∀ n, xs dim layer block n = ((List.range n).foldl (fun acc j ↦ if block.testBit j then
      acc + (nttEvals dim).getD (evalStart dim (dim - layer - 1) + 1 + j) 0 else acc) 0).lane.toBitVec from
    h layer
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [xs_succ, ih, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, mw, ewK]
    by_cases h : block.testBit n
    · simp only [h, ↓reduceIte]
      exact (UInt64.toBitVec_xor _ _).symm
    · simp [h]

/-! ## Lanes -/

section
variable [Kraken.Labels] (env : Env)

omit [Kraken.Labels] in
theorem and63 {c : BitVec 64} (hc : c.toNat < 64) : c &&& 63#64 = c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (63#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **A lane loaded under its mask**: the load where bit `c` of lane `j` of `x` is set. -/
theorem selS_eval {x m : RegMm} {c ld : Sym} {j : Nat} {X : BitVec 64}
    (hx : lane64 (env.zmms x) j = X) (hc : (c.eval env).toNat < 64) (hm : lane64 (env.zmms m) j = 63#64) :
    (selS x c m j ld).eval env = if X.getLsbD (c.eval env).toNat then ld.eval env else 0 := by
  have h63 : c.eval env &&& 63#64 = c.eval env := and63 hc
  have hlt : (c.eval env).ult 64#64 = true := by
    simp only [BitVec.ult, BitVec.toNat_ofNat]; exact decide_eq_true (by omega)
  have hsc : shiftCount .W64 (c.eval env) = (c.eval env).toNat := by
    simp only [shiftCount, shiftMask, toNat_low]
    show (c.eval env).toNat % 2 ^ 8 &&& 63 = _
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp only [selS, Sym.eval, SBool.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64]
  rw [hx, hm, h63]
  simp only [hlt, ↓reduceIte, hsc]
  rw [show shiftCount Width.W64 63#64 = 63 from rfl]
  simp [BitVec.msb_eq_getLsbD_last, BitVec.ushiftRight_eq]

/-- What `vpshufd $238` leaves of lane 1 is the lane. -/
theorem halves_eval (x : Sym) : (halves x).eval env = x.eval env := by
  simp only [halves, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64]
  generalize x.eval env = y
  show (y.setWidth 32).setWidth 64 ||| BitVec.setWidth 64 (BitVec.setWidth 64 (y >>> shiftCount .W64 32#64) <<<
    shiftCount .W64 32#64) = y
  rw [show shiftCount .W64 32#64 = 32 from rfl]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 32 <;> simp [h, hi]
  rw [show 32 + (i - 32) = i by omega]
  simp [show i - 32 < 64 by omega, BitVec.getLsbD_eq_getElem hi]

end

end

end ProverAsm.Commit.X64.TwiddleSlow
