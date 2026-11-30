module

public import X86.Pilot.NewCall0CBd
public import X86.Pilot.NewCall0CHsE
public import X86.Pilot.NewCall0CW1572

/-!
# `New_call`: the bus depth's symbolic values

`lz_true`/`lz_false`: `lzcnt(rows - 1, saturated)` zero exactly at depth 64. `gbS_eval`: the grinding bits `d - 3`,
which are `grinding_bits(1 << d)` below 64 (`gb_pow`).
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Pilot.NewCall0CModel X86.Pilot.NewCall0CW1296 X86.Pilot.NewCall0CW1572

@[expose] public section

theorem gb_pow : ∀ d < 64, RVKc.grindingBits (2 ^ d) = d - 3 := by decide +kernel

variable [Labels] {E : Env}

theorem lz_sub {A : Sym} {a : Nat} (hA : A.eval E = BitVec.ofNat 64 a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 (lc a) = BinOp.apply .sub .W64 (BitVec.ofNat 64 64) ((Sym.un .lzcnt .W64 (satS A)).eval E) := by
  have h := lcS_eval (E := E) A
  rw [hA, ofNat_lt ha] at h
  exact h.symm

/-- **`lzcnt` zero**: depth 64. -/
theorem lz_true {A : Sym} {a : Nat} (hA : A.eval E = BitVec.ofNat 64 a) (ha : a < 2 ^ 64)
    (h : (SBool.cmp .eq .W64 (.un .lzcnt .W64 (satS A)) (.lit 0)).eval E = true) : lc a = 64 := by
  have e := lz_sub hA ha
  have hz : (Sym.un .lzcnt .W64 (satS A)).eval E = BitVec.ofNat 64 0 := by
    simpa only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_iff_eq] using h
  rw [hz] at e
  have e2 := congrArg BitVec.toNat e
  have hl := lc_lt (v := a) ha
  rw [ofNat_lt (by omega)] at e2
  simp only [BinOp.apply, low_W64, ext_W64] at e2
  rw [e2]
  rfl

/-- **`lzcnt` nonzero**: depth below 64. -/
theorem lz_false {A : Sym} {a : Nat} (hA : A.eval E = BitVec.ofNat 64 a) (ha : a < 2 ^ 64)
    (h : (SBool.cmp .eq .W64 (.un .lzcnt .W64 (satS A)) (.lit 0)).eval E = false) : lc a < 64 := by
  have e := lz_sub hA ha
  have hz : (Sym.un .lzcnt .W64 (satS A)).eval E ≠ BitVec.ofNat 64 0 := by
    simpa only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_eq_false_iff_ne] using h
  have hl := lc_lt (v := a) ha
  refine Nat.lt_of_le_of_ne hl fun h64 => hz ?_
  rw [h64] at e
  generalize (Sym.un .lzcnt .W64 (satS A)).eval E = y at e
  simp only [BinOp.apply, low_W64, ext_W64] at e
  apply BitVec.eq_of_toNat_eq
  have e2 := congrArg BitVec.toNat e
  rw [BitVec.toNat_sub, ofNat_lt (by omega)] at e2
  have hy := y.isLt
  rw [ofNat_lt (by omega)]
  omega

/-- **The grinding bits**: `d - 3` at depth `d < 64`, two rows or more. -/
theorem gbS_eval {A D : Sym} {a d : Nat} (hA : A.eval E = BitVec.ofNat 64 a) (h2 : 2 ≤ a) (ha : a < 2 ^ 64)
    (hD : D.eval E = BitVec.ofNat 64 d) (hd : d < 64) : (gbS A D).eval E = BitVec.ofNat 64 (d - 3) := by
  have hu : CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 2) = false := by
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not,
      show Width.W64.bits = 64 from rfl]
    omega
  simp only [gbS, clzS, hiS, loS, Sym.eval, SBool.eval, hA, hD, hu, Bool.false_eq_true, ↓reduceIte]
  clear hA hD hu
  revert hd
  revert d
  decide +kernel

end

end X86.Pilot.NewCall0CCuts
