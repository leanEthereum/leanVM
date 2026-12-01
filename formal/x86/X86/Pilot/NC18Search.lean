module

public import X86.Pilot.NC18Row
public import X86.Cfg.Tac2

/-!
# `build_leaves`' pool task: the first search's turns and its last step

`ev_*`: the walks' arithmetic on numbers. `srchStep`: one halving turn (`hs`), to the head again or to the last step;
`lastStep`: the last step, `at(8r)` the halving's base (the first offset zero, `hs_le`).
-/

namespace X86.Pilot.NC18Search

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit X86.Pilot.NC18Entry
open X86.Pilot.NC18Row

@[expose] public section

/-! ## Arithmetic -/

theorem ev_add (x y : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x + y) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.ofNat_add]

theorem ev_shr1 {x : Nat} (hx : x < 2 ^ 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (x / 2) := by
  have hc : shiftCount .W64 (BitVec.ofNat 64 1) = 1 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, hc]
  apply BitVec.eq_of_toNat_eq
  rw [show (BitVec.ofNat 64 x).ushiftRight 1 = BitVec.ofNat 64 x >>> 1 from rfl, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  simp only [Width.bits]
  omega

theorem ev_shl6 (x : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 6) = BitVec.ofNat 64 (64 * x) := by
  have hc : shiftCount .W64 (BitVec.ofNat 64 6) = 6 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, hc]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [Width.bits]
  omega

theorem ev_gt [Labels] (E : Env) (x y : Sym) :
    (SBool.and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x y))).eval E =
      decide ((y.eval E).toNat < (x.eval E).toNat) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult]
  generalize x.eval E = a
  generalize y.eval E = b
  have hb : (a == b) = decide (a.toNat = b.toNat) := by
    by_cases h : a = b
    · subst h; simp
    · have : a.toNat ≠ b.toNat := fun h' => h (BitVec.eq_of_toNat_eq h')
      simp [h, this]
  rw [hb]
  by_cases h1 : a.toNat < b.toNat
  · simp [h1]
    omega
  · by_cases h2 : a.toNat = b.toNat
    · simp [h2]
    · simp [h1, h2]
      omega

theorem ev_lt [Labels] (E : Env) (x y : Sym) :
    (SBool.cmp .ult .W64 x y).eval E = decide ((x.eval E).toNat < (y.eval E).toNat) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult]

/-- The last step's index: `b + 1 - [i < off b] - 1`. -/
theorem ev_last {b c : Nat} (hb : b < 2 ^ 64) (hc : c ≤ 1) (hcb : c ≤ b) :
    BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 b)
      (BitVec.ofNat 64 18446744073709551615)) (BitVec.ofNat 64 c)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (b - c) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
  omega

/-! ## The halving -/

/-- One turn of `hs`. -/
theorem hs_step (off : Nat → Nat) (i : Nat) {f base size : Nat} (h2 : 2 ≤ size) :
    hs off i (f + 1) base size =
      hs off i f (if i < off (base + size / 2) then base else base + size / 2) (size - size / 2) := by
  simp only [hs, show ¬size ≤ 1 by omega, ↓reduceIte]

theorem hs_one (off : Nat → Nat) (i : Nat) {f base size : Nat} (h : size ≤ 1) : hs off i f base size = base := by
  cases f with
  | zero => rfl
  | succ f => simp only [hs, h, ↓reduceIte]

variable [XHostV]

/-- The first offset zero: `at(i)` is the halving's base. -/
theorem fi_eq {m : MachineData} (hpre : Pre m) (i : Nat) : fi m i = hs (off m) i (nF m) 0 (nF m) := by
  unfold fi atF
  have hl : off m (hs (off m) i (nF m) 0 (nF m)) ≤ i := by
    rcases hs_le (off m) i (nF m) 0 (nF m) (.inl rfl) with h | h
    · rw [h, hpre.off0]; exact Nat.zero_le _
    · exact h
  simp only [hl, ↓reduceIte, Nat.add_sub_cancel]

omit [XHostV] in
/-- The probe of a turn as a formula's address. -/
theorem midE {m : MachineData} {base size : Nat} (hsz : size < 2 ^ 64) :
    BinOp.apply .add .W64 (fsP m) (BinOp.apply .shl .W64 (BinOp.apply .add .W64
      (BinOp.apply .shr .W64 (BitVec.ofNat 64 size) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 base)) (BitVec.ofNat 64 6)) =
      fA m (base + size / 2) := by
  rw [ev_shr1 hsz, ev_add, ev_shl6, Nat.add_comm (size / 2) base]
  simp only [BinOp.apply, low_W64, ext_W64]
  rfl

omit [XHostV] in
/-- The last step's element as a formula's address. -/
theorem baseE {m : MachineData} (b : Nat) :
    BinOp.apply .add .W64 (fsP m) (BinOp.apply .shl .W64 (BitVec.ofNat 64 b) (BitVec.ofNat 64 6)) = fA m b := by
  rw [ev_shl6]
  simp only [BinOp.apply, low_W64, ext_W64]
  rfl

omit [XHostV] in
theorem base2E {m : MachineData} (b : Nat) :
    BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 b) (BitVec.ofNat 64 6)) (fsP m) = fA m b := by
  rw [ev_shl6]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm]
  rfl

end

end X86.Pilot.NC18Search
