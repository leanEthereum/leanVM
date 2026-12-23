module

public import Fast.Field
public import Kraken.X64.SIMD
public import Elf.X64.Sym.Lanes
public import ProverAsm.Heavy
public meta import Kraken.X64.SIMD

/-!
# `F192`'s product on 64-bit lanes, as the clmul kernels compute it

The `x86v3clmul` kernels (`whir_lanes::fold_rows`, `vertical::products_into`'s closure, the
recursive prover's drain) multiply elements of `E = K[y]/(y^3 + y + 1)` lane by lane: six carry-less
products of 64-bit limbs (`VPCLMULQDQ`, Kraken's `BitVec.clmul`) in Karatsuba's network with the
fold of `y^3` and `y^4`, then each 128-bit coefficient reduced modulo `x^64 + x^4 + x^3 + x + 1` by
shifts and a byte lookup (`vpshufb`) of the nibble that spills past `x^63`.

- `lane_mul`: the statement's product of two `K` lanes is the reduction `red` of their carry-less
  product, low word `pl` and high word `ph`;
- `red_xor`, `pl_xor_left`, ...: the reduction and the product are linear over XOR;
- `mul_c0`, `mul_c1`, `mul_c2`: the limbs of `r·d` as the reductions of the XOR network of the six
  products;
- `red_asm`: the reduction as the code computes it, `lo ^ z ^ z·x^3 ^ spill(hi >> 60)` with
  `z = hi ^ hi·x`, the last term the table lookup;
- `shuf_spill` (128 bits, the table `tabV`) and `shuf_spill4` (256 bits, `tabV4`): the executor's
  lane of the lookup is `spill` of the nibble; `lane_spill`, the same on vectors;
- `lane_mul_tail`: the product of two `K` lanes as `lo ^ tailLow hi ^ spill (hi >> 60)`, the form
  `run_layers`' closures compute.
-/

namespace ProverAsm.Field.Lanes

open LeanVM.Parameters LeanVM.Fast.Field NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-! ## Kraken's carry-less product as the statement's loop -/

/-- Kraken's `BitVec.clmul` loop from bit `i`, `n` bits left: the statement's `clmulWide`. -/
theorem clmulWide_eq_foldl (x y : BitVec 64) (n i : Nat) (acc : BitVec 128) :
    clmulWide n (y >>> i) (x.setWidth 128 <<< i) acc =
      (List.range' i n).foldl
        (fun acc j => if y.getLsbD j then acc ^^^ (x.setWidth 128 <<< j) else acc) acc := by
  induction n generalizing i acc with
  | zero => rfl
  | succ n ih =>
    rw [clmulWide, ← BitVec.shiftRight_add, ← BitVec.shiftLeft_add, ih (i + 1),
      List.range'_succ, List.foldl_cons, BitVec.getLsbD_ushiftRight, Nat.add_zero]

/-- **Kraken's carry-less product is the statement's loop** over the second factor's bits. -/
theorem clmul_eq (x y : BitVec 64) : BitVec.clmul x y = clmulWide 64 y (x.setWidth 128) 0 := by
  have h := clmulWide_eq_foldl x y 64 0 0
  rw [BitVec.ushiftRight_zero, BitVec.shiftLeft_zero] at h
  rw [h]
  show (List.range 64).foldl _ 0#128 = _
  rw [List.range_eq_range']
  rfl

theorem wide_zero_left (b : UInt64) : wide 0 b = b.toBitVec.setWidth 128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_wide, BitVec.getLsbD_setWidth]
  by_cases h : i < 64
  · simp [h, hi]
  · simp [h, BitVec.getLsbD_of_ge b.toBitVec i (by omega)]

theorem wide_lo (h l : UInt64) : (wide h l).setWidth 64 = l.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, getLsbD_wide]
  simp [hi]

theorem wide_hi (h l : UInt64) : (wide h l >>> 64).setWidth 64 = h.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, getLsbD_wide]
  simp [hi, show ¬64 + i < 64 by omega]

/-! ## Products and the reduction on words -/

/-- The low word of the carry-less product. -/
def pl (a b : BitVec 64) : BitVec 64 := (BitVec.clmul a b).setWidth 64

/-- The high word of the carry-less product. -/
def ph (a b : BitVec 64) : BitVec 64 := (BitVec.clmul a b >>> 64).setWidth 64

/-- The statement's reduction of the 128-bit word `hi·x^64 + lo`, on words. -/
def red (lo hi : BitVec 64) : BitVec 64 :=
  (K.reduce (UInt64.ofBitVec hi) (UInt64.ofBitVec lo)).toBitVec

/-- **The product of two `K` lanes** is the reduction of their carry-less product. -/
theorem lane_mul (a b : BitVec 64) :
    (K.ofLane (UInt64.ofBitVec a) * K.ofLane (UInt64.ofBitVec b)).lane.toBitVec =
      red (pl a b) (ph a b) := by
  show (K.reduce (K.clmul 64 (UInt64.ofBitVec a) 0 (UInt64.ofBitVec b) 0 0).1
    (K.clmul 64 (UInt64.ofBitVec a) 0 (UInt64.ofBitVec b) 0 0).2).toBitVec = _
  have hw := wide_clmul 64 (UInt64.ofBitVec a) 0 (UInt64.ofBitVec b) 0 0
  rw [wide_zero, clmulWide_comm _ _ 64 (BitVec.ushiftRight_eq_zero (by simp)),
    wide_zero_left, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec, ← clmul_eq] at hw
  have h1 := wide_hi (K.clmul 64 (UInt64.ofBitVec a) 0 (UInt64.ofBitVec b) 0 0).1
    (K.clmul 64 (UInt64.ofBitVec a) 0 (UInt64.ofBitVec b) 0 0).2
  have h2 := wide_lo (K.clmul 64 (UInt64.ofBitVec a) 0 (UInt64.ofBitVec b) 0 0).1
    (K.clmul 64 (UInt64.ofBitVec a) 0 (UInt64.ofBitVec b) 0 0).2
  rw [hw] at h1 h2
  unfold red pl ph
  rw [h1, h2, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec]

theorem xor_lc (a b c : BitVec 64) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm a b, BitVec.xor_assoc]

/-- The UInt64 shifts by the constants the reduction uses, as shifts by numbers. -/
theorem shl_u (x : BitVec 64) (k : UInt64) : x <<< (k.toBitVec % 64) = x <<< (k.toNat % 64) := by
  rw [BitVec.shiftLeft_eq']
  congr 1

theorem shr_u (x : BitVec 64) (k : UInt64) : x >>> (k.toBitVec % 64) = x >>> (k.toNat % 64) := by
  rw [BitVec.ushiftRight_eq']
  congr 1

/-- The statement's reduction on words, its shifts by numbers. -/
theorem red_def (lo hi : BitVec 64) : red lo hi =
    lo ^^^ (hi ^^^ hi <<< 1 ^^^ hi <<< 3 ^^^ hi <<< 4) ^^^
      ((hi >>> 63 ^^^ hi >>> 61 ^^^ hi >>> 60) ^^^ (hi >>> 63 ^^^ hi >>> 61 ^^^ hi >>> 60) <<< 1 ^^^
        (hi >>> 63 ^^^ hi >>> 61 ^^^ hi >>> 60) <<< 3 ^^^ (hi >>> 63 ^^^ hi >>> 61 ^^^ hi >>> 60) <<< 4) := by
  simp only [red, K.reduce, K.tailLow, K.tailHigh, UInt64.toBitVec_xor, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_shiftRight, shl_u, shr_u]
  rfl

/-- **The reduction is linear.** -/
theorem red_xor (l h l' h' : BitVec 64) : red (l ^^^ l') (h ^^^ h') = red l h ^^^ red l' h' := by
  simp only [red_def, BitVec.shiftLeft_xor_distrib, BitVec.ushiftRight_xor_distrib]
  ac_rfl

/-! ## Linearity of the carry-less product -/

theorem ite_xor (c : Bool) (a t : BitVec 128) :
    (if c then a ^^^ t else a) = a ^^^ (if c then t else 0) := by
  cases c <;> simp

/-- A fold that adds a term per index is linear in the terms. -/
theorem foldl_xor (l : List Nat) (c c' c'' : Nat → Bool) (t t' t'' : Nat → BitVec 128)
    (h : ∀ j, (if c'' j then t'' j else 0) = (if c j then t j else 0) ^^^ (if c' j then t' j else 0))
    (acc acc' : BitVec 128) :
    l.foldl (fun a j => if c'' j then a ^^^ t'' j else a) (acc ^^^ acc') =
      l.foldl (fun a j => if c j then a ^^^ t j else a) acc ^^^
        l.foldl (fun a j => if c' j then a ^^^ t' j else a) acc' := by
  induction l generalizing acc acc' with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldl_cons]
    rw [ite_xor, ite_xor (c j), ite_xor (c' j), h j,
      show acc ^^^ acc' ^^^ ((if c j then t j else 0) ^^^ (if c' j then t' j else 0)) =
        (acc ^^^ (if c j then t j else 0)) ^^^ (acc' ^^^ (if c' j then t' j else 0)) by ac_rfl]
    exact ih _ _

theorem clmul_xor_left (x x' y : BitVec 64) :
    BitVec.clmul (x ^^^ x') y = BitVec.clmul x y ^^^ BitVec.clmul x' y := by
  show (List.range 64).foldl _ 0#128 = (List.range 64).foldl _ 0#128 ^^^ (List.range 64).foldl _ 0#128
  rw [show (0#128 : BitVec 128) = 0#128 ^^^ 0#128 from rfl]
  refine foldl_xor _ _ _ _ _ _ _ (fun j => ?_) _ _
  rw [BitVec.setWidth_xor, BitVec.shiftLeft_xor_distrib]
  cases y.getLsbD j <;> simp

theorem clmul_xor_right (x y y' : BitVec 64) :
    BitVec.clmul x (y ^^^ y') = BitVec.clmul x y ^^^ BitVec.clmul x y' := by
  show (List.range 64).foldl _ 0#128 = (List.range 64).foldl _ 0#128 ^^^ (List.range 64).foldl _ 0#128
  rw [show (0#128 : BitVec 128) = 0#128 ^^^ 0#128 from rfl]
  refine foldl_xor _ _ _ _ _ _ _ (fun j => ?_) _ _
  rw [BitVec.getLsbD_xor]
  cases y.getLsbD j <;> cases y'.getLsbD j <;> simp

theorem pl_xor_left (a a' b : BitVec 64) : pl (a ^^^ a') b = pl a b ^^^ pl a' b := by
  simp only [pl, clmul_xor_left, BitVec.setWidth_xor]

theorem pl_xor_right (a b b' : BitVec 64) : pl a (b ^^^ b') = pl a b ^^^ pl a b' := by
  simp only [pl, clmul_xor_right, BitVec.setWidth_xor]

theorem ph_xor_left (a a' b : BitVec 64) : ph (a ^^^ a') b = ph a b ^^^ ph a' b := by
  simp only [ph, clmul_xor_left, BitVec.ushiftRight_xor_distrib, BitVec.setWidth_xor]

theorem ph_xor_right (a b b' : BitVec 64) : ph a (b ^^^ b') = ph a b ^^^ ph a b' := by
  simp only [ph, clmul_xor_right, BitVec.ushiftRight_xor_distrib, BitVec.setWidth_xor]

/-! ## `E`'s product -/

/-- The reduction of a product's two words, the statement's product. -/
abbrev rp (a b : BitVec 64) : BitVec 64 := red (pl a b) (ph a b)

theorem xor_cancel_left (x y : BitVec 64) : x ^^^ (x ^^^ y) = y := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

section
variable (r d : E)

/-- The limbs of an element as words. -/
abbrev lw0 (x : E) : BitVec 64 := x.c0.lane.toBitVec
abbrev lw1 (x : E) : BitVec 64 := x.c1.lane.toBitVec
abbrev lw2 (x : E) : BitVec 64 := x.c2.lane.toBitVec

theorem k_mul (a b : K) : (a * b).lane.toBitVec = rp a.lane.toBitVec b.lane.toBitVec := by
  have := lane_mul a.lane.toBitVec b.lane.toBitVec
  rw [UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec] at this
  exact this

theorem k_add (a b : K) : (a + b).lane.toBitVec = a.lane.toBitVec ^^^ b.lane.toBitVec := by
  show (a.lane ^^^ b.lane).toBitVec = _
  rw [UInt64.toBitVec_xor]

set_option linter.unusedSimpArgs false in
/-- **Limb 0 of `r·d`**: `p0 + p1 + p2 + p12`. -/
theorem mul_c0 : lw0 (r * d) =
    red (pl (lw0 r) (lw0 d) ^^^ pl (lw1 r) (lw1 d) ^^^ pl (lw2 r) (lw2 d) ^^^
        pl (lw1 r ^^^ lw2 r) (lw1 d ^^^ lw2 d))
      (ph (lw0 r) (lw0 d) ^^^ ph (lw1 r) (lw1 d) ^^^ ph (lw2 r) (lw2 d) ^^^
        ph (lw1 r ^^^ lw2 r) (lw1 d ^^^ lw2 d)) := by
  show (r.c0 * d.c0 + (r.c1 * d.c2 + r.c2 * d.c1)).lane.toBitVec = _
  simp only [k_add, k_mul, rp, ← red_xor, pl_xor_left, pl_xor_right, ph_xor_left, ph_xor_right]
  congr 1 <;> simp only [lw0, lw1, lw2, BitVec.xor_assoc, BitVec.xor_comm, xor_lc, BitVec.xor_self,
    BitVec.xor_zero, BitVec.zero_xor, xor_cancel_left]

set_option linter.unusedSimpArgs false in
/-- **Limb 1 of `r·d`**: `p0 + p01 + p12`. -/
theorem mul_c1 : lw1 (r * d) =
    red (pl (lw0 r) (lw0 d) ^^^ pl (lw0 r ^^^ lw1 r) (lw0 d ^^^ lw1 d) ^^^
        pl (lw1 r ^^^ lw2 r) (lw1 d ^^^ lw2 d))
      (ph (lw0 r) (lw0 d) ^^^ ph (lw0 r ^^^ lw1 r) (lw0 d ^^^ lw1 d) ^^^
        ph (lw1 r ^^^ lw2 r) (lw1 d ^^^ lw2 d)) := by
  show (r.c0 * d.c1 + r.c1 * d.c0 + (r.c1 * d.c2 + r.c2 * d.c1) + r.c2 * d.c2).lane.toBitVec = _
  simp only [k_add, k_mul, rp, ← red_xor, pl_xor_left, pl_xor_right, ph_xor_left, ph_xor_right]
  congr 1 <;> simp only [lw0, lw1, lw2, BitVec.xor_assoc, BitVec.xor_comm, xor_lc, BitVec.xor_self,
    BitVec.xor_zero, BitVec.zero_xor, xor_cancel_left]

set_option linter.unusedSimpArgs false in
/-- **Limb 2 of `r·d`**: `p0 + p1 + p02`. -/
theorem mul_c2 : lw2 (r * d) =
    red (pl (lw0 r) (lw0 d) ^^^ pl (lw1 r) (lw1 d) ^^^ pl (lw0 r ^^^ lw2 r) (lw0 d ^^^ lw2 d))
      (ph (lw0 r) (lw0 d) ^^^ ph (lw1 r) (lw1 d) ^^^ ph (lw0 r ^^^ lw2 r) (lw0 d ^^^ lw2 d)) := by
  show (r.c0 * d.c2 + r.c1 * d.c1 + r.c2 * d.c0 + r.c2 * d.c2).lane.toBitVec = _
  simp only [k_add, k_mul, rp, ← red_xor, pl_xor_left, pl_xor_right, ph_xor_left, ph_xor_right]
  congr 1 <;> simp only [lw0, lw1, lw2, BitVec.xor_assoc, BitVec.xor_comm, xor_lc, BitVec.xor_self,
    BitVec.xor_zero, BitVec.zero_xor, xor_cancel_left]

end

/-! ## The reduction as the code computes it -/

/-- What the top nibble of the high word spills past `x^63` after one fold, folded again: the
table (`reduceNibbles`) the code looks up by the nibble. -/
def spill (y : BitVec 64) : BitVec 64 :=
  let s := y ^^^ y >>> 1 ^^^ y >>> 3
  s ^^^ s <<< 1 ^^^ s <<< 3 ^^^ s <<< 4

/-- **The reduction as the code computes it**: `lo ^ z ^ z·x^3 ^ spill (hi >> 60)`, `z = hi ^ 2·hi`. -/
theorem red_asm (lo hi : BitVec 64) :
    red lo hi = lo ^^^ (hi ^^^ (hi + hi)) ^^^ (hi ^^^ (hi + hi)) <<< 3 ^^^ spill (hi >>> 60) := by
  have h2 : hi + hi = hi <<< 1 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 1 = 2#64 by decide]
    rw [show hi + hi = hi * 2#64 by bv_omega]
  have s3 : hi >>> 60 >>> 3 = hi >>> 63 := by rw [← BitVec.shiftRight_add]
  have s1 : hi >>> 60 >>> 1 = hi >>> 61 := by rw [← BitVec.shiftRight_add]
  simp only [red_def, spill, h2, s1, s3, BitVec.shiftLeft_xor_distrib, ← BitVec.shiftLeft_add]
  ac_rfl

end

/-! ## The table lookup -/

@[expose] public section

/-- The table's two words, `reduceNibbles` little-endian. -/
def tab0 : Nat := 7815787534036572928
def tab1 : Nat := 14112292170975327407

/-- The table's lanes, 128 bits. -/
def tabV : List Sym := [.lit tab0, .lit tab1]

end

@[expose] public section

/-- The table `.LCPI693_0` as a vector: its words `tab0`, `tab1`. -/
def tabVec : BitVec 128 := BitVec.ofNat 128 (tab0 + tab1 * 2 ^ 64)

/-- The table's bytes: byte `a` is `spill a`, below `2^8`. -/
theorem spill_bits : ∀ a : Fin 16, ∀ i : Fin 64,
    (spill (BitVec.ofNat 64 a.val)).getLsbD i.val = (decide (i.val < 8) && (tabVec.lane 8 a.val).getLsbD i.val) := by
  heavy_decide

theorem tabVec_lane0 : tabVec.lane 8 0 = 0#8 := by decide

theorem tabV_ok [Kraken.Labels] (env : Env) : VecOk env tabV tabVec := by
  intro j hj
  match j, hj with
  | 0, _ => show lane64 tabVec 0 = BitVec.ofNat 64 tab0; decide
  | 1, _ => show lane64 tabVec 1 = BitVec.ofNat 64 tab1; decide
  | n + 2, h => exact absurd h (by omega)

/-- Byte `q` of a vector's 64-bit lane `j`'s bits. -/
theorem lane8_bit {n : Nat} {m : BitVec n} {j q b : Nat} (hb : b < 8) :
    (m.lane 8 (8 * j + q)).getLsbD b = m.getLsbD (64 * j + (8 * q + b)) := by
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
  congr 1; omega

/-- **The table looked up by a nibble** (`vpshufb`): the executor's lane is `spill` of the
nibble. -/
theorem shuf_spill [Kraken.Labels] {env : Env} {lm : List Sym} {m : BitVec 128} (hm : VecOk env lm m)
    {j : Nat} (hj : j < 2) {v : BitVec 64} (hv : lane64 m j = v) (h16 : v.toNat < 16) :
    (shufLaneSym tabV lm j).eval env = spill v := by
  have h := vecOk_shuffleBytesSym (w := .W128) (tabV_ok env) hm j (by simp only [AvxWidth.bits]; omega)
  have hlj : vlaneAt (mkLanes (vlanes .W128) (shufLaneSym tabV lm)) j = shufLaneSym tabV lm j := by
    simp [vlaneAt, mkLanes, vlanes, hj]
  rw [hlj] at h
  rw [← h]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_lane64, decide_eq_true hi, Bool.true_and]
  have hbyte : (tabVec.shuffleBytes m).getLsbD (64 * j + i) =
      ((tabVec.shuffleBytes m).lane 8 (8 * j + i / 8)).getLsbD (i % 8) := by
    rw [lane8_bit (by omega)]; congr 1; omega
  have hl : (tabVec.shuffleBytes m).lane 8 (8 * j + i / 8) =
      if (m.lane 8 (8 * j + i / 8)).msb then 0#8
      else tabVec.lane 8 (16 * ((8 * j + i / 8) / 16) + (m.lane 8 (8 * j + i / 8)).toNat % 16) := by
    rw [BitVec.shuffleBytes, lane_ofLanes .W128 .W8 _ _ _ (by simp only [LaneWidth.bits, AvxWidth.bits]; omega)]
  have hmb : m.lane 8 (8 * j + i / 8) = (v >>> (8 * (i / 8))).setWidth 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    rw [lane8_bit hb, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, decide_eq_true hb,
      Bool.true_and, ← hv, getLsbD_lane64]
    by_cases h64 : 8 * (i / 8) + b < 64
    · simp [h64]
    · simp only [h64, decide_false, Bool.false_and]
      exact BitVec.getLsbD_of_ge m _ (by omega)
  have hv' : v = BitVec.ofNat 64 v.toNat := by simp
  have hp16 : (8 * j + i / 8) / 16 = 0 := by omega
  rw [hbyte, hl, hmb, hp16, Nat.mul_zero, Nat.zero_add]
  have hsb := spill_bits ⟨v.toNat, h16⟩ ⟨i, hi⟩
  simp only at hsb
  rw [← hv'] at hsb
  rw [hsb]
  by_cases hq : i / 8 = 0
  · have hi8 : i < 8 := by omega
    have hmsb : ((v >>> (8 * (i / 8))).setWidth 8).msb = false := by
      have h7 : v.getLsbD 7 = false := by
        rw [← BitVec.testBit_toNat]; exact Nat.testBit_lt_two_pow (by omega)
      rw [hq, Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
      simpa using h7
    have htn : ((v >>> (8 * (i / 8))).setWidth 8).toNat % 16 = v.toNat := by
      rw [hq, Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.toNat_setWidth]; omega
    rw [hmsb, htn, Nat.mod_eq_of_lt hi8]
    simp [hi8]
  · have hz : v >>> (8 * (i / 8)) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      simp only [BitVec.toNat_zero]
      apply Nat.div_eq_of_lt
      calc v.toNat < 2 ^ 4 := h16
        _ ≤ 2 ^ (8 * (i / 8)) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [hz]
    simp [show ¬i < 8 by omega, tabVec_lane0]

end

@[expose] public section

/-- The table's lanes, 256 bits. -/
def tabV4 : List Sym := [.lit tab0, .lit tab1, .lit tab0, .lit tab1]

/-- The table as a vector. -/
def tabVec4 : BitVec 256 := BitVec.ofNat 256 (tab0 + tab1 * 2 ^ 64 + tab0 * 2 ^ 128 + tab1 * 2 ^ 192)

end

public section

theorem tabV4_ok [Kraken.Labels] (env : Env) : VecOk env tabV4 tabVec4 := by
  intro j hj
  match j, hj with
  | 0, _ => show lane64 tabVec4 0 = BitVec.ofNat 64 tab0; decide
  | 1, _ => show lane64 tabVec4 1 = BitVec.ofNat 64 tab1; decide
  | 2, _ => show lane64 tabVec4 2 = BitVec.ofNat 64 tab0; decide
  | 3, _ => show lane64 tabVec4 3 = BitVec.ofNat 64 tab1; decide
  | n + 4, h => exact absurd h (by omega)

/-- The table's bytes: byte `a` of each half is `spill a`, below `2^8`. -/
theorem tab_bits : ∀ q : Fin 2, ∀ a : Fin 16, ∀ i : Fin 8,
    (spill (BitVec.ofNat 64 a.val)).getLsbD i.val = (tabVec4.lane 8 (16 * q.val + a.val)).getLsbD i.val := by
  decide +kernel

theorem spill_hi : ∀ a : Fin 16, ∀ i : Fin 64, 8 ≤ i.val → (spill (BitVec.ofNat 64 a.val)).getLsbD i.val = false := by
  decide +kernel

theorem tabVec4_lane0 : tabVec4.lane 8 0 = 0#8 := by decide
theorem tabVec4_lane16 : tabVec4.lane 8 16 = 0#8 := by decide

/-- **The table looked up by a nibble**, on vectors: lane `j` of `vpshufb` of 256 bits of the table
by a mask whose lane `j` is a nibble `v` is `spill v`. -/
theorem lane_shuf_spill4 {m : BitVec 256} {j : Nat} (hj : j < 4) {v : BitVec 64}
    (hv : lane64 m j = v) (h16 : v.toNat < 16) : lane64 (tabVec4.shuffleBytes m) j = spill v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_lane64, decide_eq_true hi, Bool.true_and]
  have hbyte : (tabVec4.shuffleBytes m).getLsbD (64 * j + i) =
      ((tabVec4.shuffleBytes m).lane 8 (8 * j + i / 8)).getLsbD (i % 8) := by
    rw [lane8_bit (by omega)]; congr 1; omega
  have hl : (tabVec4.shuffleBytes m).lane 8 (8 * j + i / 8) =
      if (m.lane 8 (8 * j + i / 8)).msb then 0#8
      else tabVec4.lane 8 (16 * ((8 * j + i / 8) / 16) + (m.lane 8 (8 * j + i / 8)).toNat % 16) := by
    rw [BitVec.shuffleBytes, lane_ofLanes .W256 .W8 _ _ _ (by simp only [LaneWidth.bits, AvxWidth.bits]; omega)]
  have hmb : m.lane 8 (8 * j + i / 8) = (v >>> (8 * (i / 8))).setWidth 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    rw [lane8_bit hb, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, decide_eq_true hb,
      Bool.true_and, ← hv, getLsbD_lane64]
    by_cases h64 : 8 * (i / 8) + b < 64
    · simp [h64]
    · simp only [h64, decide_false, Bool.false_and]
      exact BitVec.getLsbD_of_ge m _ (by omega)
  have hv' : v = BitVec.ofNat 64 v.toNat := by simp
  have hq : (8 * j + i / 8) / 16 = j / 2 := by omega
  rw [hbyte, hl, hmb, hq]
  by_cases hq0 : i / 8 = 0
  · have hi8 : i < 8 := by omega
    have hmsb : ((v >>> (8 * (i / 8))).setWidth 8).msb = false := by
      have h7 : v.getLsbD 7 = false := by
        rw [← BitVec.testBit_toNat]; exact Nat.testBit_lt_two_pow (by omega)
      rw [hq0, Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
      simpa using h7
    have htn : ((v >>> (8 * (i / 8))).setWidth 8).toNat % 16 = v.toNat := by
      rw [hq0, Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.toNat_setWidth]; omega
    rw [hmsb, htn, Nat.mod_eq_of_lt hi8]
    simp only [Bool.false_eq_true, ite_false]
    have := tab_bits ⟨j / 2, by omega⟩ ⟨v.toNat, h16⟩ ⟨i, hi8⟩
    simp only at this
    rw [← hv'] at this
    exact this.symm
  · have hz : v >>> (8 * (i / 8)) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      simp only [BitVec.toNat_zero]
      apply Nat.div_eq_of_lt
      calc v.toNat < 2 ^ 4 := h16
        _ ≤ 2 ^ (8 * (i / 8)) := Nat.pow_le_pow_right (by decide) (by omega)
    have hs := spill_hi ⟨v.toNat, h16⟩ ⟨i, hi⟩ (by simp only; omega)
    simp only at hs
    rw [← hv'] at hs
    rw [hz, hs]
    have h0 : (0#64).setWidth 8 = 0#8 := rfl
    rw [h0]
    simp only [BitVec.msb_zero, Bool.false_eq_true, ite_false, BitVec.toNat_zero, Nat.zero_mod,
      Nat.add_zero]
    rcases (show j / 2 = 0 ∨ j / 2 = 1 by omega) with h | h <;> rw [h]
    · rw [Nat.mul_zero, tabVec4_lane0]; simp
    · rw [Nat.mul_one, tabVec4_lane16]; simp

/-- **The table looked up by a nibble** (`vpshufb` of 256 bits): the executor's lane is `spill` of
the nibble. -/
theorem shuf_spill4 [Kraken.Labels] {env : Env} {lm : List Sym} {m : BitVec 256} (hm : VecOk env lm m)
    {j : Nat} (hj : j < 4) {v : BitVec 64} (hv : lane64 m j = v) (h16 : v.toNat < 16) :
    (shufLaneSym tabV4 lm j).eval env = spill v := by
  have h := vecOk_shuffleBytesSym (w := .W256) (tabV4_ok env) hm j (by simp only [AvxWidth.bits]; omega)
  have hlj : vlaneAt (mkLanes (vlanes .W256) (shufLaneSym tabV4 lm)) j = shufLaneSym tabV4 lm j := by
    simp [vlaneAt, mkLanes, vlanes, hj]
  rw [hlj] at h
  rw [← h]
  exact lane_shuf_spill4 hj hv h16

/-- The table's words, 256 bits. -/
@[expose] def tabN4 : List Nat := [tab0, tab1, tab0, tab1]

/-- A 256-bit vector whose words are the table's is the table. -/
theorem tabVec4_of_lanes {x : BitVec 256} (hx : ∀ j < 4, lane64 x j = BitVec.ofNat 64 (tabN4.getD j 0)) :
    x = tabVec4 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have ht : ∀ j < 4, lane64 tabVec4 j = BitVec.ofNat 64 (tabN4.getD j 0) := by decide
  have h1 := congrArg (fun y => y.getLsbD (i % 64)) (hx (i / 64) (by omega))
  have h2 := congrArg (fun y => y.getLsbD (i % 64)) (ht (i / 64) (by omega))
  simp only [getLsbD_lane64, decide_eq_true (Nat.mod_lt i (by decide : 64 > 0)), Bool.true_and,
    show 64 * (i / 64) + i % 64 = i by omega] at h1 h2
  rw [h1, h2]

/-- **The shuffle lookup**, on words: lane `j` of `vpshufb` of 256 bits of a vector with the table's
words, by a mask whose lane `j` is below 16, is `spill` of it. -/
theorem lane_spill {x m : BitVec 256} (hx : ∀ j < 4, lane64 x j = BitVec.ofNat 64 (tabN4.getD j 0))
    {j : Nat} (hj : j < 4) (hc : (lane64 m j).toNat < 16) :
    lane64 (x.shuffleBytes m) j = spill (lane64 m j) := by
  rw [tabVec4_of_lanes hx]
  exact lane_shuf_spill4 hj rfl hc

end

/-! ## The reduction as shifts and the lookup, on the product -/

/-- `h · (x^4 + x^3 + x + 1)`'s low word. -/
@[expose] public def tailLow (x : BitVec 64) : BitVec 64 := x ^^^ (x <<< 1) ^^^ (x <<< 3) ^^^ (x <<< 4)

public section

/-- `spill` as the fold of the bits past `x^63`, `(c >> 3) ^ (c >> 1) ^ c`, by `tailLow`. -/
theorem spill_eq_tailLow (c : BitVec 64) : spill c = tailLow ((c >>> 3) ^^^ (c >>> 1) ^^^ c) := by
  unfold spill tailLow
  rw [show c >>> 3 ^^^ c >>> 1 ^^^ c = c ^^^ c >>> 1 ^^^ c >>> 3 by ac_rfl]

/-- **The product of two `K` lanes**, as shifts and the lookup: `lo ^ tailLow hi ^ spill (hi >> 60)`
of the carry-less product. -/
theorem lane_mul_tail (v t : BitVec 64) :
    pl v t ^^^ tailLow (ph v t) ^^^ spill (ph v t >>> 60) =
      (K.ofLane (UInt64.ofBitVec v) * K.ofLane (UInt64.ofBitVec t)).lane.toBitVec := by
  have h2 : ph v t + ph v t = ph v t <<< 1 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 1 = 2#64 by decide]
    rw [show ph v t + ph v t = ph v t * 2#64 by bv_omega]
  rw [lane_mul, red_asm, h2]
  simp only [tailLow, BitVec.shiftLeft_xor_distrib, ← BitVec.shiftLeft_add]
  ac_rfl

end

end ProverAsm.Field.Lanes
