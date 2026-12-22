module

public import ProverAsm.Bus.X64.ProductsInto.B
public import ProverAsm.FieldE.Equiv
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring

/-!
# `gkr::products_into`: the tail's product (`TailMulEq`)

The tail's body (`wB`) multiplies a row's four inputs as `(a · b) · (c · d)`: the two inner
products side by side in the 128-bit halves of `ymm` registers, the outer one in `xmm` registers,
with the `y^2` coefficient reduced in general registers. `wB`'s three stored words are terms of
the symbolic executor over the row's loads (region 5) and `.LCPI308_0` (ghosts 30 to 33).

`ProductsInto.TailDefs` restates the body's values instruction by instruction (`m001` to `g099`),
and `wB_writes` checks that the stored words are theirs. `tail_simp` evaluates a lane with the executor's
evaluation lemmas, `eval_shufLaneSym_tbl` reads the `pshufb` lookup in `.LCPI308_0` as `gSpillOf`,
and `body1` to `body3` read the three orders of a reduction's `xor`s as `gf2_64::reduce`
(`ProverAsm.Field.reduce`). Each stored word is then the reduction of a sum of carry-less products
whose factors are sums of reductions, which `kOf` takes to `K`'s sums and products
(`kOf_reduce_xor`, `kOf_reduce_clmul`): the limb of `E`'s product in characteristic two
(`tailMulEq`).
-/

namespace ProverAsm.Bus.X64.ProductsInto

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.FieldE

@[expose] public section

namespace TailMul

/-! ## Evaluating lanes -/

theorem vlaneAt_cons_zero (x : Sym) (xs : List Sym) : vlaneAt (x :: xs) 0 = x := rfl
theorem vlaneAt_cons_succ (x : Sym) (xs : List Sym) (j : Nat) : vlaneAt (x :: xs) (j + 1) = vlaneAt xs j := rfl

set_option maxHeartbeats 4000000 in
/-- **The `pshufb` lookup in `.LCPI308_0`**: a mask lane below `16` picks `gSpillOf` of it. -/
theorem eval_shufLaneSym_tbl [Kraken.Labels] (env : Env) (htbl : ∀ i < 4, env.vars (30 + i) = tblConst i)
    (m : List Sym) (j : Nat) (hj : j < 4) (hm : ((vlaneAt m j).eval env).toNat < 16) :
    (shufLaneSym tblL m j).eval env = gSpillOf ((vlaneAt m j).eval env) := by
  have h0 := htbl 0 (by decide); have h1 := htbl 1 (by decide)
  have h2 := htbl 2 (by decide); have h3 := htbl 3 (by decide)
  simp only [Nat.add_zero, Nat.reduceAdd] at h0 h1 h2 h3
  generalize hv : (vlaneAt m j).eval env = v at hm
  obtain ⟨n, hn, rfl⟩ : ∃ n, n < 16 ∧ v = BitVec.ofNat 64 n :=
    ⟨v.toNat, hm, (BitVec.ofNat_toNat 64 v).symm⟩
  interval_cases j <;>
  · simp only [shufLaneSym, assembleLane, shufByteSym, laneByte, List.range_succ, List.range_zero, List.nil_append,
      List.foldl_cons, List.foldl_nil, List.foldl_append, eval_mkBin, eval_mkIte, eval_mkCmp, eval_mkBytes, pickByte,
      Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, hv, tblL, vlaneAt_cons_zero, vlaneAt_cons_succ,
      Sym.eval, h0, h1, h2, h3]
    interval_cases n <;> decide

set_option linter.unusedSimpArgs false in
/-- `vpshufd $238`: lane `j` is the high qword of its 128-bit block. -/
theorem eval_pshufd238 [Kraken.Labels] (env : Env) (a : List Sym) (n j : Nat) (hj : j < n) :
    (vlaneAt (ofDwords n fun i => dword a (4 * (i / 4) + (238 >>> (2 * (i % 4))) % 4)) j).eval env =
      (vlaneAt a (2 * (j / 2) + 1)).eval env := by
  simp only [ofDwords, vlaneAt_mkLanes, hj, ↓reduceIte, eval_join32]
  have e1 : 4 * ((2 * j + 1) / 4) + (238 >>> (2 * ((2 * j + 1) % 4))) % 4 = 4 * (j / 2) + 3 := by
    rcases Nat.mod_two_eq_zero_or_one j with h | h <;>
    · have : (2 * j + 1) % 4 = 2 * (j % 2) + 1 := by omega
      rw [this, h]; simp only [Nat.reduceMul, Nat.reduceShiftRight, Nat.reduceMod]; omega
  have e0 : 4 * ((2 * j) / 4) + (238 >>> (2 * ((2 * j) % 4))) % 4 = 4 * (j / 2) + 2 := by
    rcases Nat.mod_two_eq_zero_or_one j with h | h <;>
    · have : (2 * j) % 4 = 2 * (j % 2) := by omega
      rw [this, h]; simp only [Nat.reduceMul, Nat.reduceShiftRight, Nat.reduceMod]; omega
  rw [e1, e0, dword, dword, show (4 * (j / 2) + 3) / 2 = 2 * (j / 2) + 1 by omega,
    show (4 * (j / 2) + 2) / 2 = 2 * (j / 2) + 1 by omega, show (4 * (j / 2) + 3) % 2 = 1 by omega,
    show (4 * (j / 2) + 2) % 2 = 0 by omega, eval_halfLane1, eval_halfLane0]
  generalize (vlaneAt a (2 * (j / 2) + 1)).eval env = x
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ext, low, BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 32
  · simp [h, hi]
  · simp [h, hi, show 32 + (i - 32) = i by omega, show i - 32 < 32 by omega]

theorem toNat_shr60 (x : BitVec 64) : (x >>> 60).toNat < 16 := by
  have := x.isLt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega


macro "tail_simp" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp +decide only [$ls,*, vlaneAt_mkLanes, zipL, mapL, insLane, clmulLane, unpackLane, eval_mkBin, BinOp.apply,
    low_W64, ext_W64, Sym.eval, ite_true, ite_false, Nat.reduceMul, Nat.reduceDiv, Nat.reduceAdd,
    Nat.reduceMod, Nat.reduceLT, BitVec.getLsbD_ofNat, vlaneAt_cons_zero, vlaneAt_cons_succ, decide_true,
    decide_false, Nat.zero_add, Width.bits, BitVec.toNat_ofNat, Nat.reducePow, eval_shrLane, eval_shlLane,
    eval_pshufd238, eval_mkAdd64, toNat_shr60, Nat.lt_irrefl, Nat.not_lt_zero, BitVec.xor_self, BitVec.zero_xor,
    BitVec.xor_zero])


theorem lo_xor (p q : BitVec 128) : BitVec.setWidth 64 p ^^^ BitVec.setWidth 64 q = BitVec.setWidth 64 (p ^^^ q) :=
  (BitVec.setWidth_xor ..).symm

theorem hi_xor (p q : BitVec 128) :
    BitVec.setWidth 64 (p >>> 64) ^^^ BitVec.setWidth 64 (q >>> 64) = BitVec.setWidth 64 ((p ^^^ q) >>> 64) := by
  rw [BitVec.ushiftRight_xor_distrib, BitVec.setWidth_xor]

theorem shr_xor (p q : BitVec 128) (n : Nat) : p >>> n ^^^ q >>> n = (p ^^^ q) >>> n :=
  (BitVec.ushiftRight_xor_distrib ..).symm

theorem add_self (x : BitVec 64) : x + x = x <<< 1 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem ushiftRight_ushiftRight' (x : BitVec 64) (a b : ℕ) : x >>> a >>> b = x >>> (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_add]

/-- The body of a reduction: `lo ^ G ^ Z << 3 ^ Z`, `Z = h + h ^ h`, `G` the spill of `h`'s top nibble. -/
theorem body1 (p : BitVec 128) :
    ((BitVec.setWidth 64 p ^^^ gSpillOf (BitVec.setWidth 64 (p >>> 64) >>> 60)) ^^^
        (BitVec.setWidth 64 (p >>> 64) + BitVec.setWidth 64 (p >>> 64) ^^^ BitVec.setWidth 64 (p >>> 64)) <<< 3) ^^^
      (BitVec.setWidth 64 (p >>> 64) + BitVec.setWidth 64 (p >>> 64) ^^^ BitVec.setWidth 64 (p >>> 64)) =
    ProverAsm.Field.reduce p := by
  unfold ProverAsm.Field.reduce
  generalize BitVec.setWidth 64 p = l
  generalize BitVec.setWidth 64 (p >>> 64) = h
  simp only [add_self, gSpillOf, ProverAsm.Field.reduceHalves, ushiftRight_ushiftRight', BitVec.shiftLeft_xor_distrib,
    ← BitVec.shiftLeft_add]
  ac_rfl


theorem body2 (p : BitVec 128) :
    ((BitVec.setWidth 64 (p >>> 64) + BitVec.setWidth 64 (p >>> 64) ^^^ BitVec.setWidth 64 (p >>> 64)) <<< 3 ^^^
        (gSpillOf (BitVec.setWidth 64 (p >>> 64) >>> 60) ^^^ BitVec.setWidth 64 p)) ^^^
      (BitVec.setWidth 64 (p >>> 64) + BitVec.setWidth 64 (p >>> 64) ^^^ BitVec.setWidth 64 (p >>> 64)) =
    ProverAsm.Field.reduce p := by
  rw [← body1]; ac_rfl

theorem mul8 (x : BitVec 64) : x * 8#64 = x <<< 3 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul]

theorem body3 (p : BitVec 128) :
    ((BitVec.setWidth 64 p ^^^ gSpillOf (BitVec.setWidth 64 (p >>> 64) >>> 60)) ^^^
        (BitVec.setWidth 64 (p >>> 64) ^^^ (BitVec.setWidth 64 (p >>> 64) + BitVec.setWidth 64 (p >>> 64))) * 8#64) ^^^
      (BitVec.setWidth 64 (p >>> 64) ^^^ (BitVec.setWidth 64 (p >>> 64) + BitVec.setWidth 64 (p >>> 64))) =
    ProverAsm.Field.reduce p := by
  rw [mul8, BitVec.xor_comm (BitVec.setWidth 64 (p >>> 64))]
  exact body1 p

theorem kOf_injective : Function.Injective kOf := by
  intro a b h
  have := congrArg (fun k : LeanVM.Parameters.K => k.lane.toBitVec) h
  simpa [kOf] using this

theorem kOf_limbW (y : LeanVM.Parameters.E) (k : Fin 3) : kOf (limbW y k) = y.limb k := rfl

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 8000000 in
/-- **The body's three stored words** are the limbs of the row's product. -/
theorem tail_vals [Kraken.Labels] (env : Env) (x : Fin 4 → LeanVM.Parameters.E)
    (hload : ∀ (e : Fin 4) (k : Fin 3), env.load 5 (24 * e.1 + 8 * k.1) 8 = limbW (x e) k)
    (htbl : ∀ i < 4, env.vars (30 + i) = tblConst i) :
    (vlaneAt m087 0).eval env = limbW (x 0 * x 1 * (x 2 * x 3)) 0 ∧
      (vlaneAt m087 1).eval env = limbW (x 0 * x 1 * (x 2 * x 3)) 1 ∧
      g099.eval env = limbW (x 0 * x 1 * (x 2 * x 3)) 2 := by
  have l0 : env.load 5 0 8 = limbW (x 0) 0 := hload 0 0
  have l8 : env.load 5 8 8 = limbW (x 0) 1 := hload 0 1
  have l16 : env.load 5 16 8 = limbW (x 0) 2 := hload 0 2
  have l24 : env.load 5 24 8 = limbW (x 1) 0 := hload 1 0
  have l32 : env.load 5 32 8 = limbW (x 1) 1 := hload 1 1
  have l40 : env.load 5 40 8 = limbW (x 1) 2 := hload 1 2
  have l48 : env.load 5 48 8 = limbW (x 2) 0 := hload 2 0
  have l56 : env.load 5 56 8 = limbW (x 2) 1 := hload 2 1
  have l64 : env.load 5 64 8 = limbW (x 2) 2 := hload 2 2
  have l72 : env.load 5 72 8 = limbW (x 3) 0 := hload 3 0
  have l80 : env.load 5 80 8 = limbW (x 3) 1 := hload 3 1
  have l88 : env.load 5 88 8 = limbW (x 3) 2 := hload 3 2
  have := LeanVM.Parameters.instCharPK
  refine ⟨?_, ?_, ?_⟩ <;>
  tail_simp [g099, g098, g097, g096, g095, g094, g093, g092, g091, m090, m089, m088, m087, m086, m085, m084, m083,
    m082, m081, m080, m079, m078, m077, m076, m075, m074, m073, m072, m071, m070, m069, m068, m067, m066, m065,
    m064, m063, m062, m061, m060, m059, m058, m057, m056, m055, m054, m053, m052, m051, m050, m049, m048, m047,
    m046, m045, m044, m043, m042, m041, m040, m039, m038, m037, m036, m035, m034, m033, m032, m031, m030, m029,
    m028, m027, m026, m025, m024, m023, m022, m021, m020, m019, m018, m017, m016, m015, m014, m013, m012, m011,
    m010, m009, m008, m007, m006, m005, m004, m003, m002, m001, eval_shufLaneSym_tbl env htbl, BitVec.mul_one,
    BitVec.add_zero, BitVec.zero_add] <;>
  simp only [lo_xor, shr_xor, body1, body2, body3] <;>
  apply kOf_injective <;>
  simp only [kOf_reduce_xor, kOf_reduce_clmul, kOf_xor, l0, l8, l16, l24, l32, l40, l48, l56, l64, l72, l80, l88,
    kOf_limbW, LeanVM.Parameters.E.limb, LeanVM.Parameters.E.mul_def,
 Fin.isValue, Fin.reduceEq, ite_true, ite_false] <;>
  ring_nf <;> reduce_mod_char!

end TailMul

open TailMul in
/-- **The tail's product**: the body's three stored words are the limbs of `(x 0 · x 1) · (x 2 · x 3)`. -/
theorem tailMulEq [Kraken.Labels] : TailMulEq := by
  intro env x hload htbl k w hw hr ho
  obtain ⟨h0, h1, h2⟩ := tail_vals env x hload htbl
  have hm := wB_mem
  have hv := wB_writes
  generalize wB.S2.mem = ws at hm hv hw
  match ws, hm, hv with
  | [w1, w2, w3], hm, hv =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hm hv
    obtain ⟨⟨-, o1, -⟩, ⟨-, o2, -⟩, ⟨-, o3, -⟩⟩ := hm
    obtain ⟨v1, v2, v3⟩ := hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · obtain rfl : k = 2 := Fin.ext (by omega)
      rw [v1]; exact h2
    · obtain rfl : k = 1 := Fin.ext (by omega)
      rw [v2]; exact h1
    · obtain rfl : k = 0 := Fin.ext (by omega)
      rw [v3]; exact h0
  | [], hm, _ | [_], hm, _ | [_, _], hm, _ | _ :: _ :: _ :: _ :: _, hm, _ => simp at hm

end

end ProverAsm.Bus.X64.ProductsInto
