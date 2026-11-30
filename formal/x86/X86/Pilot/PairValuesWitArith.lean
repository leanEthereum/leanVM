module

public import X86.Pilot.PairValuesEntryDefs
public import X86.Spec.Bytes
public import X86.Sym.Gf2

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): `Witness`'s block arithmetic

The binary's `n_blocks = (1 << log) >> 9`, `segment = p >> (log - 9)` (the count's low byte set by `ADD`), `g = p &
(n_blocks - 1)` (`nbS`, `segS`, `gS`, the layer's header region 3) as the model's `nb`, `seg`, `gI`.
-/

namespace X86.Pilot.PairValuesWitArith

open X86.Sym X86.Pilot.PairValuesModel X86.Pilot.PairValuesWalks

@[expose] public section

section
variable [Labels] (E : Env)

theorem lg_eval : (lgS.eval E).toNat = (E.load 3 24 8).toNat % 64 := by
  show (BinOp.apply .and .W32 (E.load 3 24 8) (BitVec.ofNat 64 63)).toNat = _
  simp only [BinOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits,
    Nat.reducePow, Nat.reduceMod]
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem lg_count {L : Nat} (h : (E.load 3 24 8).toNat % 64 = L) : shiftCount .W64 (lgS.eval E) = L := by
  have hl := lg_eval E
  unfold shiftCount
  simp only [low, shiftMask, BitVec.toNat_setWidth, Width.bits]
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hl]
  omega

theorem nb_eval {L : Nat} (h : (E.load 3 24 8).toNat % 64 = L) : nbS.eval E = BitVec.ofNat 64 (2 ^ L / 2 ^ 9) := by
  have hc := lg_count E h
  have hL : 2 ^ L < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  show BinOp.apply .shr .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (lgS.eval E)) (BitVec.ofNat 64 9) = _
  simp only [BinOp.apply, low_W64, ext_W64, hc, show shiftCount .W64 (BitVec.ofNat 64 9) = 9 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [show ∀ y : BitVec 64, y.ushiftRight 9 = y >>> 9 from fun _ => rfl, BitVec.toNat_ushiftRight,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    show 1 % 2 ^ 64 = 1 from rfl, Nat.one_mul, Nat.mod_eq_of_lt hL,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hL)]

theorem seg_count {L : Nat} (h : (E.load 3 24 8).toNat % 64 = L) (h9 : 9 ≤ L) :
    shiftCount .W64 (BinOp.apply .merge .W8 (lgS.eval E) (BinOp.apply .add .W8 (BitVec.ofNat 64 18446744073709551607)
      (lgS.eval E))) = L - 9 := by
  have hl := lg_eval E
  unfold shiftCount
  simp only [BinOp.apply]
  rw [Gf2.low8_replaceLow]
  simp only [ext, low, shiftMask, BitVec.toNat_setWidth, BitVec.toNat_add, Width.bits]
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hl]
  have hc : (BitVec.ofNat 64 18446744073709551607).toNat = 18446744073709551607 := rfl
  omega

theorem seg_eval {L : Nat} (h : (E.load 3 24 8).toNat % 64 = L) (h9 : 9 ≤ L) :
    segS.eval E = BitVec.ofNat 64 ((E.regs .rcx).toNat / 2 ^ (L - 9)) := by
  have hc := seg_count E h h9
  show BinOp.apply .shr .W64 (E.regs .rcx) (BinOp.apply .merge .W8 (lgS.eval E)
    (BinOp.apply .add .W8 (BitVec.ofNat 64 18446744073709551607) (lgS.eval E))) = _
  rw [show BinOp.apply .shr .W64 (E.regs .rcx) (BinOp.apply .merge .W8 (lgS.eval E)
    (BinOp.apply .add .W8 (BitVec.ofNat 64 18446744073709551607) (lgS.eval E))) =
      ext .W64 ((low .W64 (E.regs .rcx)).ushiftRight (L - 9)) by rw [← hc]; rfl]
  simp only [low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [show ∀ y : BitVec 64, y.ushiftRight (L - 9) = y >>> (L - 9) from fun _ => rfl, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (E.regs .rcx).isLt)]

theorem g_eval {L : Nat} (h : (E.load 3 24 8).toNat % 64 = L) (h9 : 9 ≤ L) :
    gS.eval E = BitVec.ofNat 64 ((E.regs .rcx).toNat % 2 ^ (L - 9)) := by
  have hn := nb_eval E h
  have hp : 2 ^ L / 2 ^ 9 = 2 ^ (L - 9) := Nat.pow_div h9 (by decide)
  have hL : 2 ^ (L - 9) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have h1 : 1 ≤ 2 ^ (L - 9) := Nat.one_le_two_pow
  show BinOp.apply .and .W64 (BinOp.apply .sub .W64 (nbS.eval E) (BitVec.ofNat 64 1)) (E.regs .rcx) = _
  rw [hn, hp]
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL]; omega)),
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL, show 1 % 2 ^ 64 = 1 from rfl, Nat.and_comm,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.le_of_lt hL))]

end

/-! ## The model's block numbers -/

/-- The layer's log as the header's word at 24. -/
theorem lg_word {m : MachineData} (hm : Mapped m.dmem (l0 m + BitVec.ofNat 64 24) 8) :
    (lw m 24).toNat % 64 = lg m := by
  have h := byteOf_word hm rfl (i := 0) (by decide)
  rw [BitVec.add_zero] at h
  unfold lg
  rw [h, UInt8.toNat_ofNat']
  unfold lw
  omega

theorem lg_ge {m : MachineData} (h : nb m ≠ 0) : 9 ≤ lg m := by
  refine Classical.byContradiction fun hc => h ?_
  unfold nb
  exact Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem nb_pow {m : MachineData} (h : nb m ≠ 0) : nb m = 2 ^ (lg m - 9) := Nat.pow_div (lg_ge h) (by decide)

end

end X86.Pilot.PairValuesWitArith
