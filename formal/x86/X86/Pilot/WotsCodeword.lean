module

public import X86.Sym.ByteChain
public import X86.Code.F.Wots_codeword_4f51722f
public meta import X86.Code.F.Wots_codeword_4f51722f
public meta import X86.Sym

/-!
# Pilot: `lean_xmss::wots::codeword`, digits through the red zone

`codeword(digest)` (`crates/lean_xmss/src/wots.rs`): the digest as a `u128` `d`, little endian; if `d`'s digits past
the 58th are zero and its two-bit digits sum to 106 (`is_codeword`), `Some` of its first 58 digits, else `None`. LTO
passes `d`'s low word in RSI, its high word in RDX, the `Option<[u8; 58]>` at RDI (its tag a byte at 0, the digits from
1). The walk unrolls the 58 turns that write the digits to the red zone below RSP, and two 32-byte copies move them
out; each output byte is then a byte of a little-endian assembly of the red zone's bytes, which `pickByte` reads.
-/

namespace X86.Pilot.WotsCodeword

open X86.Sym X86.Code.F.Wots_codeword_4f51722f

@[expose] public section

/-- The output (region 0), the red zone and the return address (region 1). -/
def S0 : SState := init [59, 66] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 58)]

sym_walk cW := run code jumps [] 0 S0

/-- A byte value: a one-byte field. -/
def isByte : Sym → Bool
  | .un (.bytes 0 1) .W64 _ => true
  | _ => false

/-- The byte values of a little-endian assembly (`chainS`), low first. -/
def unchain : Sym → List Sym
  | .bin .add .W64 b (.bin .shl .W64 r (.lit 8)) => b :: unchain r
  | x => [x]

/-- Byte `k` of an assembly of byte values, as a byte value. -/
def pickByte : Sym → Option Sym
  | .un (.bytes k 1) .W64 x => if k < 8 && (unchain x).all isByte then (unchain x)[k]? else none
  | _ => none

/-- A digit byte: the low two bits of `x`. -/
def byteS (x : Sym) : Sym := .un (.bytes 0 1) .W64 (.un .trunc .W8 (.bin .merge .W8 x (.bin .and .W8 x (.lit 3))))

/-- Digit `i`, as the binary computes it: from `RDX:RSI` shifted by `2 i`. -/
def digitS (i : Nat) : Sym :=
  if 2 * i < 64 then byteS (.tern .shrd .W64 (.reg .rsi) (.reg .rdx) (.lit (2 * i)))
  else byteS (.bin .shr .W64 (.reg .rdx) (.lit (2 * i)))

/-- The tag byte `Some` sets. -/
def tagS : Sym := .un (.bytes 0 1) .W64 (.un .trunc .W8 (.bin .merge .W8 (.ptr 1 58) (.lit 1)))

/-- The digits' weighted sum, as the binary computes it. -/
def sumS : Sym := .un .trunc .W32 (.bin .add .W64
  (.bin .add .W32 (.un .popcnt .W64 (.bin .and .W64 (.lit 6148914691236517205) (.reg .rsi)))
    (.un .popcnt .W64 (.bin .and .W64 (.lit 1501199875790165) (.reg .rdx))))
  (.bin .mul .W64 (.bin .add .W32 (.un .popcnt .W64 (.bin .and .W64 (.lit 12297829382473034410) (.reg .rsi)))
    (.un .popcnt .W64 (.bin .and .W64 (.lit 3002399751580330) (.reg .rdx)))) (.lit 2)))

/-- The high digits' test. -/
def hiC : SBool := (SBool.cmp .eq .W64 (.bin .shr .W64 (.reg .rdx) (.lit 52)) (.lit 0)).not

/-- The sum's test. -/
def sumC : SBool := (SBool.cmp .eq .W32 sumS (.lit 106)).not

theorem c_rsp : ∀ S ∈ [cW.S0, cW.S1, cW.S2], S.reg .rsp = some (.ptr 1 66) := by decide +kernel
theorem c_cs : ∀ S ∈ [cW.S0, cW.S1, cW.S2], csOk S = true := by decide +kernel
theorem c_ww : ∀ S ∈ [cW.S0, cW.S1, cW.S2], writesWithin S [(0, 0, 59), (1, 0, 58)] = true := by decide +kernel
theorem c_reg : ∀ S ∈ [cW.S0, cW.S1, cW.S2], S.regions = [59, 66] := by decide +kernel
theorem c_none : ∀ S ∈ [cW.S0, cW.S1], loadSym S.mem 0 0 1 = .lit 0 := by decide +kernel
theorem c_tag : loadSym cW.S2.mem 0 0 1 = tagS := by decide +kernel
theorem c_digits : ∀ i < 58, pickByte (loadSym cW.S2.mem 0 (i + 1) 1) = some (digitS i) := by decide +kernel

/-- `u128::MAX / 3`, the low bit of every digit. -/
def LOW : BitVec 128 := BitVec.allOnes 128 / BitVec.ofNat 128 3

/-- `is_codeword`: no digit past the 58th, and the digits sum to 106. -/
def isCodeword (d : BitVec 128) : Bool :=
  d >>> 116 == 0 && (d &&& LOW).cpop.toNat + 2 * (d &&& ~~~LOW).cpop.toNat == 106

/-- Digit `i` of `d`. -/
def digit (d : BitVec 128) (i : Nat) : Nat := ((d >>> (2 * i)) &&& BitVec.ofNat 128 3).toNat

theorem low_eq : LOW = BitVec.ofNat 64 0x5555555555555555 ++ BitVec.ofNat 64 0x5555555555555555 := by decide +kernel
theorem not_low : ~~~BitVec.ofNat 64 0x5555555555555555 = BitVec.ofNat 64 0xAAAAAAAAAAAAAAAA := by decide +kernel
theorem sc_ok : ∀ c < 128, shiftCount .W64 (BitVec.ofNat 64 c) = c % 64 := by decide +kernel

theorem toNat_d (hi lo : BitVec 64) : (hi ++ lo).toNat = hi.toNat * 2 ^ 64 + lo.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq]

theorem digit_eq (hi lo : BitVec 64) (i : Nat) :
    digit (hi ++ lo) i = (hi.toNat * 2 ^ 64 + lo.toNat) / 2 ^ (2 * i) % 4 := by
  unfold digit
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, toNat_d, show (BitVec.ofNat 128 3).toNat = 2 ^ 2 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

theorem mask_hi (x : BitVec 64) (M : Nat) (h : x.toNat < 2 ^ 52) :
    x &&& BitVec.ofNat 64 M = x &&& BitVec.ofNat 64 (M % 2 ^ 52) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 52
  · simp only [hi, show i < 64 by omega, decide_true, Bool.true_and]
  · have h2 : x.toNat < 2 ^ i := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow h2, Bool.false_and, Bool.false_and]

/-- The binary's sum. -/
def ones (lo hi : BitVec 64) : Nat :=
  (BitVec.ofNat 64 1501199875790165 &&& hi).cpop.toNat + (BitVec.ofNat 64 6148914691236517205 &&& lo).cpop.toNat +
    2 * ((BitVec.ofNat 64 3002399751580330 &&& hi).cpop.toNat +
      (BitVec.ofNat 64 12297829382473034410 &&& lo).cpop.toNat)

theorem m1 : (0x5555555555555555 : Nat) % 2 ^ 52 = 1501199875790165 := by decide
theorem m2 : (0xAAAAAAAAAAAAAAAA : Nat) % 2 ^ 52 = 3002399751580330 := by decide

theorem hi_eq (hi lo : BitVec 64) : ((hi ++ lo) >>> 116 == 0) = (hi.ushiftRight 52 == 0#64) := by
  have h : ((hi ++ lo) >>> 116).toNat = (hi.ushiftRight 52).toNat := by
    rw [BitVec.toNat_ushiftRight, toNat_d, show hi.ushiftRight 52 = hi >>> 52 from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, show 2 ^ 116 = 2 ^ 64 * 2 ^ 52 from rfl,
      ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 64),
      Nat.div_eq_of_lt lo.isLt, Nat.zero_add]
  by_cases h0 : hi.ushiftRight 52 = 0#64
  · rw [h0, beq_self_eq_true, beq_iff_eq]
    exact BitVec.eq_of_toNat_eq (by rw [h, h0]; rfl)
  · rw [beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne]
    intro h1
    exact h0 (BitVec.eq_of_toNat_eq (by rw [← h, h1]; rfl))

theorem isCodeword_eq {hi lo : BitVec 64} (h : hi.ushiftRight 52 = 0#64) :
    isCodeword (hi ++ lo) = (ones lo hi == 106) := by
  have h52 : hi.toNat < 2 ^ 52 := by
    have := congrArg BitVec.toNat h
    rw [show hi.ushiftRight 52 = hi >>> 52 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
    have h1 : hi.toNat / 2 ^ 52 = 0 := this
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos 52)).mp h1
  unfold isCodeword ones
  rw [hi_eq, h, beq_self_eq_true, Bool.true_and, low_eq, BitVec.and_append, BitVec.not_append, not_low,
    BitVec.and_append, BitVec.toNat_cpop_append, BitVec.toNat_cpop_append, mask_hi hi 0x5555555555555555 h52,
    mask_hi hi 0xAAAAAAAAAAAAAAAA h52, m1, m2, BitVec.and_comm hi, BitVec.and_comm hi, BitVec.and_comm lo,
    BitVec.and_comm lo]

theorem not_isCodeword {hi lo : BitVec 64} (h : hi.ushiftRight 52 ≠ 0#64) : isCodeword (hi ++ lo) = false := by
  unfold isCodeword
  rw [hi_eq, beq_eq_false_iff_ne.mpr h, Bool.false_and]

theorem unchain_ne_nil (x : Sym) : unchain x ≠ [] := by
  fun_induction unchain x <;> simp

theorem chainS_unchain (x : Sym) : chainS (unchain x) = x := by
  fun_induction unchain x with
  | case1 b r ih =>
    obtain ⟨c, cs, hc⟩ : ∃ c cs, unchain r = c :: cs := List.exists_cons_of_ne_nil (unchain_ne_nil r)
    rw [hc] at ih ⊢
    show Sym.bin .add .W64 b (.bin .shl .W64 (chainS (c :: cs)) (.lit 8)) = _
    rw [ih]
  | case2 => rfl

theorem ofBytes_byte : ∀ (bs : List UInt8) (k : Nat) (hk : k < bs.length),
    Nat.ofBytes bs / 2 ^ (8 * k) % 256 = bs[k].toNat
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | b :: bs, 0, _ => by
    rw [show Nat.ofBytes (b :: bs) = Nat.ofBytes bs * 256 + b.toNat from rfl]
    have := b.toNat_lt
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, List.getElem_cons_zero]
    omega
  | b :: bs, k + 1, hk => by
    rw [show Nat.ofBytes (b :: bs) = Nat.ofBytes bs * 256 + b.toNat from rfl, List.getElem_cons_succ,
      ← ofBytes_byte bs k (by simp at hk; omega), show 8 * (k + 1) = 8 + 8 * k by omega, Nat.pow_add,
      ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 8),
      Nat.div_eq_of_lt (show b.toNat < 2 ^ 8 from b.toNat_lt), Nat.zero_add]

theorem bytesOf_ofNat (N k : Nat) (hk : k < 8) :
    Sym.bytesOf (BitVec.ofNat 64 N) k 1 = BitVec.ofNat 64 (N / 2 ^ (8 * k) % 256) := by
  unfold Sym.bytesOf
  rw [BitVec.toNat_ofNat, show 2 ^ 64 = 2 ^ (8 * k) * 2 ^ (64 - 8 * k) by rw [← Nat.pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : 8 ≤ 64 - 8 * k))]

theorem ones_le (lo hi : BitVec 64) : ones lo hi ≤ 384 := by
  unfold ones
  have := BitVec.toNat_cpop_le (BitVec.ofNat 64 6148914691236517205 &&& lo)
  have := BitVec.toNat_cpop_le (BitVec.ofNat 64 1501199875790165 &&& hi)
  have := BitVec.toNat_cpop_le (BitVec.ofNat 64 12297829382473034410 &&& lo)
  have := BitVec.toNat_cpop_le (BitVec.ofNat 64 3002399751580330 &&& hi)
  omega

section
variable [Labels]

theorem isByte_lt (E : Env) {b : Sym} (h : isByte b = true) : (b.eval E).toNat < 256 := by
  unfold isByte at h
  split at h
  · show (Sym.bytesOf _ 0 1).toNat < 256
    simp only [Sym.bytesOf, BitVec.toNat_ofNat]
    omega
  · exact absurd h Bool.false_ne_true

/-- **`pickByte` is sound**: the byte it picks is the field's value. -/
theorem pickByte_eval (E : Env) {s b : Sym} (h : pickByte s = some b) : s.eval E = b.eval E := by
  unfold pickByte at h
  split at h
  · rename_i k x
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      obtain ⟨hk, hall⟩ := hc
      obtain ⟨hlt, hb⟩ := List.getElem?_eq_some_iff.mp h
      have hlt8 : ∀ y ∈ unchain x, (y.eval E).toNat < 256 := fun y hy => isByte_lt E (hall y hy)
      show Sym.bytesOf (x.eval E) k 1 = _
      rw [← chainS_unchain x, eval_chainS E _ hlt8, bytesOf_ofNat _ _ hk, ofBytes_byte _ _ (by simpa using hlt),
        List.getElem_map, hb, toNat_uint8_ofNat _ (hlt8 b (hb ▸ List.getElem_mem hlt)), BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
    · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem byteS_eval (E : Env) (x : Sym) : (byteS x).eval E = BitVec.ofNat 64 ((x.eval E).toNat % 4) := by
  show Sym.bytesOf (UnOp.apply .trunc .W8 (BinOp.apply .merge .W8 (x.eval E) (BinOp.apply .and .W8 (x.eval E)
    (BitVec.ofNat 64 3)))) 0 1 = _
  simp only [UnOp.apply, BinOp.apply, Gf2.low8_replaceLow]
  apply BitVec.eq_of_toNat_eq
  simp only [Sym.bytesOf, low, ext, Width.bits, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_and]
  rw [show (3 : Nat) % 2 ^ 64 % 2 ^ 8 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  omega

theorem digit_eval (E : Env) {i : Nat} (hi : i < 58) :
    (digitS i).eval E = BitVec.ofNat 64 (digit (E.regs .rdx ++ E.regs .rsi) i) := by
  rw [digit_eq]
  unfold digitS
  have hlo := (E.regs .rsi).isLt
  split
  · rename_i hc
    rw [byteS_eval]
    congr 1
    show (TernOp.apply .shrd .W64 (E.regs .rsi) (E.regs .rdx) (BitVec.ofNat 64 (2 * i))).toNat % 4 = _
    simp only [TernOp.apply]
    rw [sc_ok (2 * i) (by omega), Nat.mod_eq_of_lt hc]
    by_cases h0 : 2 * i = 0
    · rw [h0]
      simp only [beq_self_eq_true, ↓reduceIte, low, ext, Width.bits, BitVec.setWidth_eq, Nat.pow_zero, Nat.div_one]
      omega
    · simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte, low, ext, Width.bits,
        BitVec.setWidth_eq, BitVec.take]
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ushiftRight,
        show (E.regs .rdx).append (E.regs .rsi) = E.regs .rdx ++ E.regs .rsi from rfl, toNat_d,
        Nat.shiftRight_eq_div_pow, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64)]
  · rename_i hc
    rw [byteS_eval]
    congr 1
    show (BinOp.apply .shr .W64 (E.regs .rdx) (BitVec.ofNat 64 (2 * i))).toNat % 4 = _
    simp only [BinOp.apply, low_W64, ext_W64, sc_ok _ (show 2 * i < 128 by omega)]
    have hp : 2 ^ (2 * i) = 2 ^ 64 * 2 ^ (2 * i % 64) := by rw [← Nat.pow_add]; congr 1; omega
    rw [show (E.regs .rdx).ushiftRight (2 * i % 64) = E.regs .rdx >>> (2 * i % 64) from rfl,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hp, ← Nat.div_div_eq_div_mul,
      Nat.add_comm ((E.regs .rdx).toNat * 2 ^ 64), Nat.add_mul_div_right _ _ (Nat.two_pow_pos 64),
      Nat.div_eq_of_lt hlo, Nat.zero_add]

omit [Labels] in
theorem popAnd (x : BitVec 64) (c : Nat) :
    UnOp.apply .popcnt .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 c) x) = (BitVec.ofNat 64 c &&& x).cpop := by
  simp only [UnOp.apply, BinOp.apply, low_W64, ext_W64]

theorem sumC_eval (E : Env) : sumC.eval E = !(ones (E.regs .rsi) (E.regs .rdx) == 106) := by
  show (!(low .W32 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (BinOp.apply .add .W32
    (UnOp.apply .popcnt .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 6148914691236517205) (E.regs .rsi)))
    (UnOp.apply .popcnt .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 1501199875790165) (E.regs .rdx))))
    (BinOp.apply .mul .W64 (BinOp.apply .add .W32
      (UnOp.apply .popcnt .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 12297829382473034410) (E.regs .rsi)))
      (UnOp.apply .popcnt .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 3002399751580330) (E.regs .rdx))))
      (BitVec.ofNat 64 2)))) == low .W32 (BitVec.ofNat 64 106))) = _
  rw [popAnd, popAnd, popAnd, popAnd]
  unfold ones
  generalize hA : (BitVec.ofNat 64 6148914691236517205 &&& E.regs .rsi).cpop = a
  generalize hB : (BitVec.ofNat 64 1501199875790165 &&& E.regs .rdx).cpop = b
  generalize hC : (BitVec.ofNat 64 12297829382473034410 &&& E.regs .rsi).cpop = c
  generalize hE : (BitVec.ofNat 64 3002399751580330 &&& E.regs .rdx).cpop = e
  have ha : a.toNat ≤ 64 := hA ▸ BitVec.toNat_cpop_le _
  have hb : b.toNat ≤ 64 := hB ▸ BitVec.toNat_cpop_le _
  have hc : c.toNat ≤ 64 := hC ▸ BitVec.toNat_cpop_le _
  have he : e.toNat ≤ 64 := hE ▸ BitVec.toNat_cpop_le _
  congr 1
  simp only [UnOp.apply, BinOp.apply, low, ext, Width.bits]
  by_cases h : b.toNat + a.toNat + 2 * (e.toNat + c.toNat) = 106
  · rw [h, beq_self_eq_true, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]
    omega
  · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne]
    intro h'
    have := congrArg BitVec.toNat h'
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod] at this
    omega

theorem hiC_eval (E : Env) : hiC.eval E = !((E.regs .rdx).ushiftRight 52 == 0#64) := by
  show (!(low .W64 (BinOp.apply .shr .W64 (E.regs .rdx) (BitVec.ofNat 64 52)) == low .W64 (BitVec.ofNat 64 0))) = _
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 52) = 52 from rfl]

end

def outOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
/-- The red zone the digits pass through, 58 bytes below RSP. -/
def zOf (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 58
/-- The digest. -/
def dOf (m : MachineData) : BitVec 128 := m.regs.get64 .rdx ++ m.regs.get64 .rsi

/-- The precondition: the output and the red zone with the return address data memory, apart, not wrapping. -/
structure Pre (m : MachineData) : Prop where
  oMap : Mapped m.dmem (outOf m) 59
  oNw : NoWrap (outOf m) 59
  sp : 58 ≤ (rspOf m).toNat
  zMap : Mapped m.dmem (zOf m) 66
  zNw : NoWrap (zOf m) 66
  oz : Apart (outOf m) 59 (zOf m) 66

/-- The postcondition: the tag, `Some`'s if the digest is a codeword, and then its 58 digits; every other byte as it
was but the output and the red zone; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  wordN m'.dmem (outOf m) 1 = BitVec.ofNat 64 (if isCodeword (dOf m) then 1 else 0) ∧
    (isCodeword (dOf m) = true → ∀ i < 58,
      wordN m'.dmem (outOf m + BitVec.ofNat 64 (i + 1)) 1 = BitVec.ofNat 64 (digit (dOf m) i)) ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (outOf m) 59 p ∨ InRange (zOf m) 58 p) ∧ Saved m m'

section
variable [XHostV]

/-- The walk's environment. -/
abbrev EW (m : MachineData) : Env := Env.ofMachine m [(outOf m, 59), (zOf m, 66)] (fun _ => 0) 0

omit [XHostV] in
theorem wordN_of_read {d : DataMem} {a v : BitVec 64} (h : Mem.loadInt d a 1 = some (v.toNat : Int)) :
    wordN d a 1 = v := by
  unfold wordN
  rw [h, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A return: the frame, and each output byte the walk's. -/
theorem leaf {m : MachineData} (hpre : Pre m) (hwf : (EW m).WF) {S : SState} (hS : S ∈ [cW.S0, cW.S1, cW.S2])
    {st : MachineState} (hm : Match (EW m) S st.data) (hpc : st.pc = Int64.ofBitVec ((Sym.load 1 58 8).eval (EW m))) :
    st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      SameOutside m.dmem st.data.dmem (fun p => InRange (outOf m) 59 p ∨ InRange (zOf m) 58 p) ∧ Saved m st.data ∧
      wordN st.data.dmem (outOf m) 1 = (loadSym S.mem 0 0 1).eval (EW m) ∧
      ∀ o < 59, wordN st.data.dmem (outOf m + BitVec.ofNat 64 o) 1 = (loadSym S.mem 0 o 1).eval (EW m) := by
  have z0 := hpre.zNw
  have o0 := hpre.oNw
  have hsp := hpre.sp
  unfold NoWrap at z0 o0
  have hZ : zOf m + BitVec.ofNat 64 58 = rspOf m := BitVec.sub_add_cancel _ _
  have hreg := c_reg S hS
  have hw : ∀ o < 59, wordN st.data.dmem (outOf m + BitVec.ofNat 64 o) 1 = (loadSym S.mem 0 o 1).eval (EW m) := by
    intro o ho
    have h := hm.read hwf (r := 0) (o := o) (n := 1) (sz := 59) (by rw [hreg]; rfl) (by omega) (by decide)
    rw [Env.base_eq (b := outOf m) (n := 59) rfl] at h
    exact wordN_of_read h
  have hw0 := hw 0 (by decide)
  rw [BitVec.add_zero] at hw0
  refine ⟨?_, ?_, ?_, ⟨hm.calleeSaved (c_cs S hS), hm.kept hwf, hm.df⟩, hw0, hw⟩
  · have hl : (Sym.load 1 58 8).eval (EW m) = word m.dmem (rspOf m) := by
      rw [← hZ]
      exact load_eq (r := 1) rfl hpre.zMap (by decide)
    rw [hpc, hl]
    rfl
  · exact (hm.regs .rsp _ (c_rsp S hS)).trans ((eval_ptr rfl 66).trans (by rw [← hZ, ← add_ofNat_add]))
  · exact (hm.sameOutside_within hwf (c_ww S hS)).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simp only [EW, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        dsimp only at h1 h2
        exact .inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
      · simp only [EW, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        dsimp only at h1 h2
        exact .inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)

/-- **The contract**: placed anywhere, `codeword` writes `None`, or `Some` and the digest's first 58 digits. -/
theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hZ : zOf m + BitVec.ofNat 64 58 = rspOf m := BitVec.sub_add_cancel _ _
  have hwf : (EW m).WF := Env.wf_of ⟨⟨hpre.oMap, hpre.oNw⟩, ⟨hpre.zMap, hpre.zNw⟩, trivial⟩ (by simp [hpre.oz])
  have hm : Match (EW m) S0 m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      hZ.symm.trans (eval_ptr rfl 58).symm, trivial⟩ trivial trivial trivial
  have hd : dOf m = (EW m).regs .rdx ++ (EW m).regs .rsi := rfl
  refine walk_then hp cW hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_, fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_, trivial⟩
  · have hh : hiC.eval (EW m) = true := hc.1
    rw [hiC_eval, Bool.not_eq_true', beq_eq_false_iff_ne] at hh
    have hn : isCodeword (dOf m) = false := hd ▸ not_isCodeword hh
    obtain ⟨hpcR, hspR, hf, hsv, hw0, hw⟩ := leaf hpre hwf (by simp) hm' hpc'
    refine ⟨hpcR, hspR, ?_, fun h => absurd h (by simp [hn]),
      hf, hsv⟩
    rw [hw0, c_none _ (by simp), hn]
    rfl
  · have hh : hiC.eval (EW m) = false := hc.2.1
    have hs : sumC.eval (EW m) = true := hc.1
    rw [hiC_eval, Bool.not_eq_false', beq_iff_eq] at hh
    rw [sumC_eval, Bool.not_eq_true', beq_eq_false_iff_ne] at hs
    have hn : isCodeword (dOf m) = false := by
      rw [hd, isCodeword_eq hh, beq_eq_false_iff_ne]
      exact hs
    obtain ⟨hpcR, hspR, hf, hsv, hw0, hw⟩ := leaf hpre hwf (by simp) hm' hpc'
    refine ⟨hpcR, hspR, ?_, fun h => absurd h (by simp [hn]),
      hf, hsv⟩
    rw [hw0, c_none _ (by simp), hn]
    rfl
  · have hh : hiC.eval (EW m) = false := hc.2.1
    have hs : sumC.eval (EW m) = false := hc.1
    rw [hiC_eval, Bool.not_eq_false', beq_iff_eq] at hh
    rw [sumC_eval, Bool.not_eq_false', beq_iff_eq] at hs
    have hy : isCodeword (dOf m) = true := by
      rw [hd, isCodeword_eq hh, hs]
      rfl
    obtain ⟨hpcR, hspR, hf, hsv, hw0, hw⟩ := leaf hpre hwf (by simp) hm' hpc'
    refine ⟨hpcR, hspR, ?_, fun _ i hi => ?_, hf, hsv⟩
    · rw [hw0, c_tag, hy]
      show Sym.bytesOf (UnOp.apply .trunc .W8 (BinOp.apply .merge .W8 ((Sym.ptr 1 58).eval (EW m))
        (BitVec.ofNat 64 1))) 0 1 = _
      simp only [UnOp.apply, BinOp.apply, Gf2.low8_replaceLow]
      rfl
    · rw [hw (i + 1) (by omega), pickByte_eval _ (c_digits i hi), digit_eval _ hi, hd]

end

end

end X86.Pilot.WotsCodeword
