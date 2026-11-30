module

public import X86.Pilot.NewCall0SKit14

/-!
# `__aggregate_with`'s witness task (`New_call`): a layer's key from the index

`be64_bswap`, `be64_swap`: a 64-bit `bswap` or `movbe` store's bytes are `be64` of the register. `shr_nat`,
`bzhi32`: the shifts and the low bits by small counts. `key_tr`, `key_lf`: layer `l`'s tree and leaf from the index as
the code computes them (`shrx` by the heights below, `bzhi` by the layer's height).
-/

namespace X86.Pilot.NewCall0SKit20

open X86 X86.Sym X86.Model X86.Pilot.NewCall0XModel X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SBytes
  X86.Pilot.NewCall0SKit14

@[expose] public section

theorem bswap64_byte (x : BitVec 64) {t : Nat} (ht : t < 8) :
    byteOf (UnOp.apply .bswap .W64 x) t = byteOf x (7 - t) := by
  rw [byteOf_eq, byteOf_eq]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [UnOp.apply, bswapW, bswap64, ext, low, Width.bits, BitVec.take, BitVec.drop,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp

theorem swap64_byte (x : BitVec 64) {t : Nat} (ht : t < 8) :
    byteOf (UnOp.apply .byteSwap .W64 x) t = byteOf x (7 - t) := by
  rw [byteOf_eq, byteOf_eq]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [UnOp.apply, ext, low, Width.bits, BitVec.byteSwap, BitVec.ofLanes, BitVec.lane, List.range_succ]

theorem be64_of (x : BitVec 64) (f : Nat → UInt8) (hf : ∀ t < 8, f t = byteOf x (7 - t)) :
    (List.range 8).map f = be64 x.toNat := by
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.map_cons, List.map_nil, hf 0 (by decide), hf 1 (by decide), hf 2 (by decide), hf 3 (by decide),
    hf 4 (by decide), hf 5 (by decide), hf 6 (by decide), hf 7 (by decide), be64, be32, List.cons_append,
    List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (unfold byteOf; apply u8; simp only [Nat.div_div_eq_div_mul, Nat.reducePow, Nat.reduceMul, Nat.reduceSub,
      Nat.div_one] <;> omega)

theorem shr_nat {a s : Nat} (ha : a < 2 ^ 64) (hs : shiftCount .W64 (BitVec.ofNat 64 s) = s) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 s) = BitVec.ofNat 64 (a / 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  show (BitVec.ofNat 64 a >>> s).toNat = (BitVec.ofNat 64 (a / 2 ^ s)).toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem bzhi32 {a h : Nat} (ha : a < 2 ^ 32) (hh : (low .W8 (BitVec.ofNat 64 h)).toNat = h) (h32 : h < 32) :
    BinOp.apply .bzhi .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 h) = BitVec.ofNat 64 (a % 2 ^ h) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, hh, Width.bits, h32, ite_true]
  rw [toNat_ext]
  show ((BitVec.ofNat 64 a).setWidth 32 &&& ((1 : BitVec 32) <<< h - 1)).toNat = _
  rw [BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_shiftLeft, show BitVec.toNat (1 : BitVec 32) = 1 from rfl,
    Nat.shiftLeft_eq, Nat.one_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hp : 2 ^ h < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) h32
  have hp1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have ha' : a % 2 ^ 64 % 2 ^ 32 = a := by omega
  have hah : a % 2 ^ h < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hp, show (2 ^ 32 - 1 + 2 ^ h) % 2 ^ 32 = 2 ^ h - 1 by omega, ha', Nat.mod_eq_of_lt hah]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem be64_bswap (x : BitVec 64) : lo8 (UnOp.apply .bswap .W64 x) = be64 x.toNat :=
  be64_of x _ fun _ ht => bswap64_byte x ht

theorem be64_swap (x : BitVec 64) : lo8 (UnOp.apply .byteSwap .W64 x) = be64 x.toNat :=
  be64_of x _ fun _ ht => swap64_byte x ht

theorem idxS_lt26 (d : DataMem) (T : BitVec 64) : idxS d T < 2 ^ 26 := by
  have h1 := UInt8.toNat_lt ((hmsgB d T).getD 33 0)
  have h2 := Nat.mod_lt (((hmsgB d T).getD 30 0).toNat * 65536 + ((hmsgB d T).getD 31 0).toNat * 256 +
    ((hmsgB d T).getD 32 0).toNat) (show 0 < 2 ^ 18 by decide)
  simp only [idxS]
  omega

theorem sc_sL : ∀ l < 3, shiftCount .W64 (BitVec.ofNat 64 (sL l)) = sL l := by decide
theorem sc_hL : ∀ l < 3, shiftCount .W64 (BitVec.ofNat 64 (hL l)) = hL l := by decide
theorem low_hL : ∀ l < 3, (low .W8 (BitVec.ofNat 64 (hL l))).toNat = hL l := by decide
theorem and_hL : ∀ l < 3, BinOp.apply .and .W32 (BitVec.ofNat 64 (hL l)) (BitVec.ofNat 64 63) =
    BitVec.ofNat 64 (hL l) := by decide
theorem hL_lt : ∀ l < 3, hL l < 32 := by decide

/-- **Layer `l`'s tree**: the index shifted by the heights below and the layer's. -/
theorem key_tr {a l : Nat} (ha : a < 2 ^ 32) (hl : l < 3) :
    BinOp.apply .shr .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 (sL l)))
      (BitVec.ofNat 64 (hL l)) = BitVec.ofNat 64 (a / 2 ^ sL l / 2 ^ hL l) := by
  have ha' : a < 2 ^ 64 := by omega
  have hb : a / 2 ^ sL l < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha'
  rw [shr_nat ha' (sc_sL l hl), shr_nat hb (sc_hL l hl)]

/-- **Layer `l`'s leaf**: the index shifted by the heights below, its low `hL l` bits. -/
theorem key_lf {a l : Nat} (ha : a < 2 ^ 32) (hl : l < 3) :
    BinOp.apply .bzhi .W32 (BinOp.apply .shr .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 (sL l)))
      (BinOp.apply .and .W32 (BitVec.ofNat 64 (hL l)) (BitVec.ofNat 64 63)) =
      BitVec.ofNat 64 (a / 2 ^ sL l % 2 ^ hL l) := by
  have ha' : a < 2 ^ 64 := by omega
  have hb : a / 2 ^ sL l < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
  rw [shr_nat ha' (sc_sL l hl), and_hL l hl, bzhi32 hb (low_hL l hl) (hL_lt l hl)]

theorem trunc_small : ∀ l < 3, (UnOp.apply .trunc .W32 (BitVec.ofNat 64 l)).toNat = l := by decide

end

end X86.Pilot.NewCall0SKit20
