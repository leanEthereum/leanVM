module

public import ProverX64V3Clmul.Pool.Fixups.ExecProbe
public import ProverX64V3Clmul.Pool.Fixups.Mask
public import ProverX64V3Clmul.Pool.Fixups.ProbeModel
public import ProverAsm.Runtime.FixupsTable

/-!
# The probe's symbolic values (x86-64)

The values of the probe's walks' symbolic terms (`ExecProbe`) on numbers: the group's mask of `h2`
bytes (`grpMask_testBit`), its test (`eval_zX`), the lowest set bit (`ctz_spec`), the bucket's
offset (`eval_bucketOff`), the key's comparison (`eval_zK`), and the mask with its lowest bit
cleared (`eval_zB`, `eval_clrLow`).
-/

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool

@[expose] public section

/-- Byte `q` of a vector register. -/
def vbyte (z : BitVec 512) (q : Nat) : Nat := (lane64 z (q / 8)).toNat / 2 ^ (8 * (q % 8)) % 256

/-- XMM's 16 bytes are `h`. -/
def H2At (z : BitVec 512) (h : Nat) : Prop := ∀ q < 16, vbyte z q = h

end

public section

variable [Kraken.Labels] {env : Env}

/-! ## Bytes -/

theorem byteV_h2L {q : Nat} (hq : q < 16) : byteV env h2L q = vbyte (env.zmms .mm1) q := by
  have h8 : q / 8 < 8 := by omega
  simp [byteV, vbyte, h2L, mkLanes, vlaneAt, h8, Sym.eval]

theorem byteV_grpL {q : Nat} (hq : q < 16) :
    byteV env grpL q = ((env.mem0.get? (env.base 1 + BitVec.ofNat 64 q)).getD 0).toNat := by
  have hl : vlaneAt grpL (q / 8) = .load 1 (8 * (q / 8)) 8 := by
    rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;> simp [h, vlaneAt, grpL]
  have hb := byteOf_load (env := env) (r := 1) (off := 8 * (q / 8)) (n := 8) (t := q % 8)
    (Nat.mod_lt _ (by decide)) le_rfl
  rw [show 8 * (q / 8) + q % 8 = q by omega] at hb
  simp only [byteV, hl, Sym.eval]
  rw [← hb, byteOf, UInt8.toNat_ofNat']

/-- **The group's `h2` mask**: bit `j` is set exactly when `j < 16` and byte `j` of the group is
XMM1's. -/
theorem grpMask_testBit (j : Nat) :
    ((grpMask.eval env).toNat).testBit j =
      (decide (j < 16) && decide (byteV env grpL j = byteV env h2L j)) := by
  rw [← BitVec.getLsbD, grpMask, movmsk_cmpeq_getLsbD]

theorem grpMask_lt : (grpMask.eval env).toNat < 2 ^ 16 := movmsk_cmpeq_lt _ _

/-! ## Comparisons on 32 bits of masks of 16 -/

omit [Kraken.Labels] in
theorem low32_eq_zero {x : BitVec 64} (hx : x.toNat < 2 ^ 16) :
    (low .W32 x == 0) = decide (x.toNat = 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, toNat_low]
  simp only [Width.bits]
  rw [show (0 : BitVec 32).toNat = 0 from rfl]
  omega

theorem eval_zX : zX.eval env = decide ((grpMask.eval env).toNat = 0) := by
  have h := grpMask_lt (env := env)
  simp only [zX, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, BitVec.and_self]
  rw [show low .W32 (ext .W32 (low .W32 (grpMask.eval env))) = low .W32 (grpMask.eval env) by
    simp [low, ext], show low .W32 (BitVec.ofNat 64 0) = 0 from rfl, low32_eq_zero h]

/-! ## The lowest bit -/

omit [Kraken.Labels] in
/-- **`tzcnt`'s value**: the lowest set bit of a nonzero mask below `2 ^ 16`. -/
theorem ctz_spec {R : Nat} (hR : R < 2 ^ 16) (h0 : R ≠ 0) :
    let b := (BitVec.ofNat 32 R).ctz.toNat
    R.testBit b = true ∧ (∀ j < b, R.testBit j = false) ∧ b < 16 := by
  intro b
  have hne : BitVec.ofNat 32 R ≠ 0#32 := by
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  have hb := BitVec.getLsbD_true_ctz_of_ne_zero hne
  have hl := fun j (hj : j < b) ↦ BitVec.getLsbD_false_of_lt_ctz (x := BitVec.ofNat 32 R) hj
  simp only [BitVec.getLsbD_ofNat] at hb hl
  refine ⟨(Bool.and_eq_true _ _ ▸ hb).2, fun j hj ↦ ?_, ?_⟩
  · have := hl j hj
    have hj32 : j < 32 := by
      have := (BitVec.ctz_lt_iff_ne_zero (x := BitVec.ofNat 32 R)).mpr hne
      have : b < 32 := by simpa [b, BitVec.lt_def] using this
      omega
    simpa [hj32] using this
  · by_contra hc
    have h1 := (Bool.and_eq_true _ _ ▸ hb).2
    exact absurd h1 (by
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hR (Nat.pow_le_pow_right (by decide)
        (by omega)))]
      decide)

/-! ## The bucket -/

theorem eval_bucketIdx {pos R mask : Nat} (hrdi : env.regs .rdi = BitVec.ofNat 64 pos)
    (hr15 : env.regs .r15 = BitVec.ofNat 64 R) (hr10 : env.regs .r10 = BitVec.ofNat 64 mask)
    (hm : mask < 2 ^ 64) :
    bucketIdx.eval env =
      BitVec.ofNat 64 ((pos + (BitVec.ofNat 32 R).ctz.toNat) &&& mask) := by
  have hlow : low .W32 (BitVec.ofNat 64 R) = BitVec.ofNat 32 R := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_low]
    simp only [BitVec.toNat_ofNat, Width.bits]
    omega
  simp only [bucketIdx, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, hrdi, hr15, hr10,
    hlow]
  apply BitVec.eq_of_toNat_eq
  have hc : (ext .W32 (BitVec.ofNat 32 R).ctz).toNat = (BitVec.ofNat 32 R).ctz.toNat :=
    toNat_ext _ _
  have hlt : (pos + (BitVec.ofNat 32 R).ctz.toNat) &&& mask < 2 ^ 64 :=
    Nat.lt_of_le_of_lt Nat.and_le_right hm
  simp only [BitVec.toNat_and, BitVec.toNat_add, hc, BitVec.toNat_ofNat, Width.bits]
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hm, Nat.mod_add_mod, and_mask_mod hm]

omit [Kraken.Labels] in
theorem ofNat_mul48 (I : Nat) : BitVec.ofNat 64 (48 * I) = 48#64 * BitVec.ofNat 64 I := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_mul]
  omega

omit [Kraken.Labels] in
theorem neg48 (x : BitVec 64) : (-x + -x * BitVec.ofNat 64 2) <<< (4 : Nat) = 0 - 48#64 * x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add, BitVec.toNat_neg,
    BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [show (0 : BitVec 64).toNat = 0 from rfl]
  have := x.isLt
  omega

theorem eval_bucketOff {I : Nat} (h : bucketIdx.eval env = BitVec.ofNat 64 I) :
    bucketOff.eval env = 0 - BitVec.ofNat 64 (48 * I) := by
  simp only [bucketOff, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, h]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl, ofNat_mul48]
  exact neg48 _

omit [Kraken.Labels] in
/-- The bucket's key's region: `RBP + R11 - 48` is `bucketAt`. -/
theorem bucket_alias (ctrl : BitVec 64) (I : Nat) :
    ctrl + (0 - BitVec.ofNat 64 (48 * I)) =
      ProverAsm.Runtime.bucketAt ctrl I + BitVec.ofInt 64 48 := by
  simp only [ProverAsm.Runtime.bucketAt]
  rw [show 48 * (I + 1) = 48 * I + 48 by omega, BitVec.ofNat_add,
    show BitVec.ofInt 64 48 = BitVec.ofNat 64 48 from rfl]
  generalize BitVec.ofNat 64 (48 * I) = x
  bv_omega

omit [Kraken.Labels] in
/-- The bucket's delta's region: `RBP + R11 - 4` is 44 past `bucketAt`. -/
theorem delta_alias (ctrl : BitVec 64) (I : Nat) :
    ctrl + (0 - BitVec.ofNat 64 (48 * I)) =
      ProverAsm.Runtime.bucketAt ctrl I + 44#64 + BitVec.ofInt 64 4 := by
  simp only [ProverAsm.Runtime.bucketAt]
  rw [show 48 * (I + 1) = 48 * I + 48 by omega, BitVec.ofNat_add,
    show BitVec.ofInt 64 4 = BitVec.ofNat 64 4 from rfl]
  generalize BitVec.ofNat 64 (48 * I) = x
  bv_omega

/-! ## The key -/

theorem eval_zK {key kI : Nat} (hrdx : env.regs .rdx = BitVec.ofNat 64 key) (hk : key < 2 ^ 32)
    (hl : env.load 1 0 4 = BitVec.ofNat 64 kI) (hkI : kI < 2 ^ 32) :
    zK.eval env = decide (key = kI) := by
  simp only [zK, SBool.eval, Sym.eval, CmpOp.apply, hrdx]
  rw [hl, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, toNat_low,
    toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

/-! ## Clearing the lowest bit -/

omit [Kraken.Labels] in
theorem replaceLow_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 16) (y : BitVec 16) :
    (x.replaceLow y).toNat = y.toNat := by
  simp only [BitVec.replaceLow, BitVec.drop, BitVec.toNat_setWidth]
  change ((BitVec.extractLsb' 16 (64 - 16) x) ++ y).toNat % 2 ^ 64 = y.toNat
  rw [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.div_eq_of_lt hx, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le y.isLt (by decide))

theorem eval_r15m1 {R : Nat} (hr15 : env.regs .r15 = BitVec.ofNat 64 R) (h1 : 1 ≤ R)
    (hR : R < 2 ^ 16) : r15m1.eval env = BitVec.ofNat 64 (R - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, R = n + 1 := ⟨R - 1, by omega⟩
  -- `R - 1` as `R + (2 ^ 64 - 1)` in BitVec, not by `omega` on the literal (the kernel's check of
  -- that recurses too deep).
  have hadd : BitVec.ofNat 64 (n + 1) + BitVec.ofNat 64 18446744073709551615 =
      BitVec.ofNat 64 n := by
    rw [BitVec.ofNat_add, BitVec.add_assoc,
      show 1#64 + BitVec.ofNat 64 18446744073709551615 = 0#64 from by decide, BitVec.add_zero]
  simp only [r15m1, Sym.eval, UnOp.apply, BinOp.apply, low_W64, ext_W64, hr15, hadd,
    Nat.add_sub_cancel]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ext, toNat_low, BitVec.toNat_ofNat]
  simp only [Width.bits]
  rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega)]

theorem eval_andLow {R : Nat} (hr15 : env.regs .r15 = BitVec.ofNat 64 R) (h1 : 1 ≤ R)
    (hR : R < 2 ^ 16) : andLow.eval env = BitVec.ofNat 64 (R &&& (R - 1)) := by
  rw [show andLow.eval env = BinOp.apply .and .W16 (r15m1.eval env) (env.regs .r15) from rfl,
    eval_r15m1 hr15 h1 hR, hr15]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, toNat_ext, BitVec.toNat_and, toNat_low, BitVec.toNat_ofNat, Width.bits]
  have hand : R &&& (R - 1) < 2 ^ 16 := Nat.lt_of_le_of_lt Nat.and_le_left hR
  rw [Nat.mod_eq_of_lt (show R < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show R - 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show R - 1 < 2 ^ 16 by omega), Nat.mod_eq_of_lt hR, Nat.and_comm,
    Nat.mod_eq_of_lt (by omega)]

theorem eval_zB {R : Nat} (hr15 : env.regs .r15 = BitVec.ofNat 64 R) (h1 : 1 ≤ R)
    (hR : R < 2 ^ 16) : zB.eval env = !decide (R &&& (R - 1) = 0) := by
  have hand : R &&& (R - 1) < 2 ^ 16 := Nat.lt_of_le_of_lt Nat.and_le_left hR
  rw [show zB.eval env = !CmpOp.apply .eq .W16 (andLow.eval env) (BitVec.ofNat 64 0) from rfl,
    eval_andLow hr15 h1 hR]
  congr 1
  simp only [CmpOp.apply]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, toNat_low, toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

theorem eval_clrLow {R : Nat} (hr15 : env.regs .r15 = BitVec.ofNat 64 R) (h1 : 1 ≤ R)
    (hR : R < 2 ^ 16) : clrLow.eval env = BitVec.ofNat 64 (R &&& (R - 1)) := by
  have hand : R &&& (R - 1) < 2 ^ 16 := Nat.lt_of_le_of_lt Nat.and_le_left hR
  rw [show clrLow.eval env = UnOp.apply .trunc .W32
      (BinOp.apply .merge .W16 (r15m1.eval env) (andLow.eval env)) from rfl,
    eval_r15m1 hr15 h1 hR, eval_andLow hr15 h1 hR]
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, BinOp.apply, toNat_ext, toNat_low]
  rw [replaceLow_toNat (by simp only [BitVec.toNat_ofNat]; omega), toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

end

end ProverX64V3Clmul.Pool.Fixups
