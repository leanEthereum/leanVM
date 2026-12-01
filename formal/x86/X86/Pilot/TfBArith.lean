module

public import X86.Pilot.TfBLayModel
public import X86.Pilot.TfBCuts

/-!
# `transform_block`: path B's numbers

`g = min(ilog2 rows, 3)` as the binary computes it (`lzcnt(rows) ^ 63`, then the `cmov` against 3: `gS_eval`), and
the sizes: `sub = len >> g = num_ntts 2^(r - g)`, `len / sub = 2^g`, `len % sub = 0` (`Pre.sub`).
-/

namespace X86.Pilot.TfB

open X86 X86.Sym

@[expose] public section

/-- `lzcnt` of `2^r`. -/
theorem clz_pow {r : Nat} (hr : r < 64) : (BitVec.ofNat 64 (2 ^ r)).clz = BitVec.ofNat 64 (63 - r) := by
  have hb : ∀ i, (BitVec.ofNat 64 (2 ^ r)).getLsbD i = decide (i = r) := fun i => by
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
    by_cases h : i = r
    · subst h; simp [hr]
    · simp only [h, decide_false]
      exact Bool.and_eq_false_iff.mpr (.inr (by simp; omega))
  unfold BitVec.clz
  have e : (BitVec.ofNat 64 (2 ^ r)).clzAuxRec r = (BitVec.ofNat 64 (2 ^ r)).clzAuxRec (r + (64 - 1 - r)) :=
    BitVec.clzAuxRec_eq_clzAuxRec_of_getLsbD_false fun i hi => by rw [hb]; simp; omega
  rw [show 64 - 1 = r + (64 - 1 - r) by omega, ← e]
  cases r with
  | zero => rw [BitVec.clzAuxRec_zero, hb]; rfl
  | succ n => rw [BitVec.clzAuxRec_succ, hb]; simp

theorem xor63 : ∀ r < 64, (63 - r) ^^^ 63 = r := by decide

theorem lzS_eval [Labels] (E : Env) {r : Nat} (hr : r < 64)
    (h : BinOp.apply .udiv .W64 (E.regs .rdx) (E.regs .r9) = BitVec.ofNat 64 (2 ^ r)) :
    lzS.eval E = BitVec.ofNat 64 r := by
  show BinOp.apply .xor .W32 (UnOp.apply .lzcnt .W64 (BinOp.apply .udiv .W64 (E.regs .rdx) (E.regs .r9)))
    (BitVec.ofNat 64 63) = _
  rw [h]
  simp only [BinOp.apply, UnOp.apply, low_W64, ext_W64, clz_pow hr]
  apply BitVec.eq_of_toNat_eq
  simp only [ext, low, BitVec.toNat_setWidth, BitVec.toNat_xor, BitVec.toNat_ofNat,
    show Width.W32.bits = 32 from rfl]
  have h1 : (63 - r) % 2 ^ 64 % 2 ^ 32 = 63 - r := by omega
  have h2 : 63 % 2 ^ 64 % 2 ^ 32 = 63 := rfl
  rw [h1, h2, xor63 r hr]

theorem gS_eval [Labels] (E : Env) {r : Nat} (hr : r < 64)
    (h : BinOp.apply .udiv .W64 (E.regs .rdx) (E.regs .r9) = BitVec.ofNat 64 (2 ^ r)) :
    gS.eval E = BitVec.ofNat 64 (min r 3) := by
  show (if CmpOp.apply .ult .W32 (lzS.eval E) (BitVec.ofNat 64 3) = true then lzS.eval E else
    BitVec.ofNat 64 3) = _
  rw [lzS_eval E hr h]
  have hc : CmpOp.apply .ult .W32 (BitVec.ofNat 64 r) (BitVec.ofNat 64 3) = decide (r < 3) := by
    simp only [CmpOp.apply, low, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      show Width.W32.bits = 32 from rfl]
    have h1 : r % 2 ^ 64 % 2 ^ 32 = r := by omega
    rw [h1]
  rw [hc]
  by_cases h3 : r < 3
  · simp [h3, Nat.min_eq_left (Nat.le_of_lt h3)]
  · simp [h3, Nat.min_eq_right (by omega : 3 ≤ r)]

/-! ## Operations on words -/

theorem shiftCount64 {g : Nat} (hg : g < 64) : shiftCount .W64 (BitVec.ofNat 64 g) = g := by
  have e : ∀ g < 64, g % 2 ^ 64 % 2 ^ 8 &&& 63 = g := by decide
  simp only [shiftCount, low, shiftMask, BitVec.toNat_setWidth, BitVec.toNat_ofNat, show Width.W8.bits = 8 from rfl]
  exact e g hg

theorem udivE (x y : BitVec 64) : BinOp.apply .udiv .W64 x y = BitVec.ofNat 64 (x.toNat / y.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_udiv, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)).symm

theorem umodE (x y : BitVec 64) : BinOp.apply .umod .W64 x y = BitVec.ofNat 64 (x.toNat % y.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_umod, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt)).symm

theorem shrE (x : BitVec 64) {g : Nat} (hg : g < 64) :
    BinOp.apply .shr .W64 x (BitVec.ofNat 64 g) = BitVec.ofNat 64 (x.toNat / 2 ^ g) := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount64 hg]
  apply BitVec.eq_of_toNat_eq
  rw [show x.ushiftRight g = x >>> g from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)).symm

theorem shlE (x : BitVec 64) {g : Nat} (hg : g < 64) :
    BinOp.apply .shl .W64 x (BitVec.ofNat 64 g) = x <<< g := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount64 hg]

theorem addE (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem subE (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem mulE (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem orE (x y : BitVec 64) : BinOp.apply .or .W64 x y = x ||| y := by
  simp only [BinOp.apply, low_W64, ext_W64]

/-- A word of a number below `2^64` read back. -/
theorem toN {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (toN x.isLt)

/-! ## Frame tables -/

theorem wcons {d : DataMem} {B v : BitVec 64} {o : Nat} {t : List (Nat × BitVec 64)}
    (h : X86.word d (B + BitVec.ofNat 64 o) = v) (ht : WordsAt d B t) : WordsAt d B ((o, v) :: t) := fun p hp => by
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h
  · exact ht p hp

theorem wnil {d : DataMem} {B : BitVec 64} : WordsAt d B [] := fun _ hp => absurd hp (List.not_mem_nil)

theorem wuncons {d : DataMem} {B v : BitVec 64} {o : Nat} {t : List (Nat × BitVec 64)}
    (h : WordsAt d B ((o, v) :: t)) : X86.word d (B + BitVec.ofNat 64 o) = v ∧ WordsAt d B t :=
  ⟨h _ (List.mem_cons_self ..), fun p hp => h p (List.mem_cons_of_mem _ hp)⟩

/-! ## The sizes -/

theorem gle3 (m : MachineData) : gOf m ≤ 3 := Nat.min_le_right _ _

theorem cnt8 (m : MachineData) : cnt m ≤ 8 := by
  unfold cnt
  have h := gle3 m
  have : 2 ^ gOf m ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) h
  exact this


section
variable [AllocModel] [XHostV]

theorem Pre.rLt {m : MachineData} (h : Pre m) : rOf m < 60 := by
  have h1 := h.lenLt
  have h2 := h.shape
  have h3 := h.nn1
  refine Classical.byContradiction fun hc => ?_
  have : 2 ^ 60 ≤ 2 ^ rOf m := Nat.pow_le_pow_right (by omega) (by omega)
  have : 2 ^ rOf m ≤ nnOf m * 2 ^ rOf m := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem Pre.rows2 {m : MachineData} (h : Pre m) : lenOf m / nnOf m = 2 ^ rOf m := by
  rw [h.shape, Nat.mul_div_cancel_left _ (by have := h.nn1; omega)]

/-- `sub`, `len / sub` and `len % sub`. -/
theorem Pre.sub {m : MachineData} (h : Pre m) :
    lenOf m / 2 ^ gOf m = subOf m ∧ lenOf m = subOf m * cnt m ∧ lenOf m / subOf m = cnt m ∧ lenOf m % subOf m = 0 ∧
      1 ≤ subOf m := by
  have hg : gOf m ≤ rOf m := Nat.min_le_left _ _
  have hp : 2 ^ rOf m = 2 ^ (rOf m - gOf m) * 2 ^ gOf m := by rw [← Nat.pow_add]; congr 1; omega
  have hl : lenOf m = subOf m * cnt m := by
    unfold subOf cnt; rw [h.shape, Nat.mul_assoc, ← hp]
  have hs : 1 ≤ subOf m := Nat.mul_pos (by have := h.nn1; omega) (Nat.two_pow_pos _)
  refine ⟨?_, hl, ?_, ?_, hs⟩
  · rw [hl]; exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)
  · rw [hl]; exact Nat.mul_div_cancel_left _ (by omega)
  · rw [hl]; exact Nat.mul_mod_right _ _

end

end

end X86.Pilot.TfB
