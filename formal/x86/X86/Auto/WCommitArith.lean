module

public import X86.Auto.WCommitPre
public import X86.Auto.EvArith

/-!
# `commit`: the values its prologue computes

`n_lanes = len >> (log_n - 6)` (`shrx` by the count `-6 + log_n`), the asserts' shifts, `log_domain = log_rows +
log_inv_rate`, and a pushed `1` read back as the `lane_major` byte. The first two are `BitVec` facts for the
registers at the entry (`shr_nl`, `shl_nl`); `byte_of_word_one` is generic (meant for X86/Auto).
-/

namespace X86.Auto.WCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V

@[expose] public section

/-- `shrx`/`shr` by a register count. -/
theorem ap_shr_cnt (x c : BitVec 64) : BinOp.apply .shr .W64 x c = x >>> (c.toNat % 64) := by
  simp only [BinOp.apply, ext_W64, shiftCount, low]
  congr 1
  simp only [Width.bits, shiftMask, BitVec.toNat_setWidth]
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- `shl` by a register count. -/
theorem ap_shl_cnt (x c : BitVec 64) : BinOp.apply .shl .W64 x c = x <<< (c.toNat % 64) := by
  simp only [BinOp.apply, ext_W64, shiftCount, low]
  congr 1
  simp only [Width.bits, shiftMask, BitVec.toNat_setWidth]
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- A pushed `1`'s low byte. -/
theorem byte_of_word_one [XHostV] {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) (h : word d a = 1#64) :
    d.get? a = some 1 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hm 0 (by omega))
  have hva : d.get? a = some v := by rw [BitVec.add_zero] at hv; exact hv
  rw [word_eq hm] at h
  have hlt := natOfBytes_lt ((List.range 8).map fun t => (d.get? (a + BitVec.ofNat 64 t)).getD 0)
  simp only [List.length_map, List.length_range] at hlt
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
  have h2 : Nat.ofBytes ((List.range 8).map fun t => (d.get? (a + BitVec.ofNat 64 t)).getD 0) =
      Nat.ofBytes (((List.range 8).map fun t => (d.get? (a + BitVec.ofNat 64 t)).getD 0).tail) * 256 +
        ((d.get? (a + BitVec.ofNat 64 0)).getD 0).toNat := rfl
  rw [hv] at h2
  have h3 := v.toNat_lt
  have : v.toNat = 1 := by simp only [BitVec.toNat_ofNat, Option.getD_some] at h1 h2; omega
  rw [hva]
  exact congrArg some (UInt8.toNat_inj.mp this)

section
variable [XHostV] [AllocModel] {SX : Nat} {m : MachineData}

theorem PreV.cnt (h : PreV SX m) :
    (18446744073709551610#64 + reg m .rcx).toNat % 64 = lnOf m - 6 := by
  have h1 := h.e51
  have h2 := h.lir1
  have h3 := h.ln7
  have h4 : (reg m .rcx).toNat < 2 ^ 64 := (reg m .rcx).isLt
  unfold lnOf at *
  rw [BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  omega

/-- `len >> (log_n - 6)` is `n_lanes`. -/
theorem PreV.shr_nl (h : PreV SX m) :
    BinOp.apply .shr .W64 (reg m .rdx) (18446744073709551610#64 + reg m .rcx) = BitVec.ofNat 64 (nl m) := by
  rw [ap_shr_cnt, h.cnt]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt h.nl_lt]
  rfl

/-- The assert's `n_lanes << log_rows` is `len`. -/
theorem PreV.shl_nl (h : PreV SX m) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 (nl m)) (18446744073709551610#64 + reg m .rcx) = reg m .rdx := by
  rw [ap_shl_cnt, h.cnt]
  apply BitVec.eq_of_toNat_eq
  have hl : (reg m .rdx).toNat < 2 ^ 64 := (reg m .rdx).isLt
  have hm := h.ml
  unfold lenOf at hm
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.nl_lt, Nat.shiftLeft_eq, hm]
  exact Nat.mod_eq_of_lt (by rw [← hm]; exact hl)

/-- `log_rows + log_inv_rate`: `r8 + (-6 + rcx)`. -/
theorem PreV.r9 (h : PreV SX m) :
    reg m .r8 + (18446744073709551610#64 + reg m .rcx) = BitVec.ofNat 64 (lnOf m - 6 + lirOf m) := by
  have h1 := h.e51
  have h3 := h.ln7
  have h4 : (reg m .rcx).toNat < 2 ^ 64 := (reg m .rcx).isLt
  have h5 : (reg m .r8).toNat < 2 ^ 64 := (reg m .r8).isLt
  unfold lnOf lirOf at *
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The assert `n_lanes - 1 < 64`. -/
theorem PreV.nl_pred (h : PreV SX m) :
    (BinOp.apply .shr .W64 (reg m .rdx) (18446744073709551610#64 + reg m .rcx) + 18446744073709551615#64).toNat <
      (64#64).toNat := by
  rw [h.shr_nl, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.nl_lt]
  have h1 := h.nl1
  have h2 := h.nl64
  show (nl m + 18446744073709551615) % 2 ^ 64 < 64
  omega

end

end

end X86.Auto.WCommit
