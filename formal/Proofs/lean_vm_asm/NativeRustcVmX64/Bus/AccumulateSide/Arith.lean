module

public import NativeRustcVmX64.Bus.AccumulateSide.FactsK
public import NativeRustcVmX64.Arrays.Common

namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Bus NativeRustcVm.Layout

public section

abbrev U (x : BitVec 64) : UInt64 := UInt64.ofBitVec x

theorem bv_eq {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  rw [← h]
  simp
theorem bvNat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n :=
  Nat.mod_eq_of_lt h

theorem mul24 (x : BitVec 64) : (x + x * 2#64) * 8#64 = BitVec.ofNat 64 (24 * x.toNat) := by
  have hx : BitVec.ofNat 64 x.toNat = x := by simp
  conv => lhs; rw [← hx]
  simp only [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1
  omega

theorem shl4 (x : BitVec 64) : BinOp.apply .shl .W64 x 4#64 = BitVec.ofNat 64 (16 * x.toNat) := by
  change x <<< (4 : Nat) = _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  congr 1
  omega

section
variable [Kraken.Labels] {env : Env}

theorem eval_select_count {z n v : Sym} (hz : z.eval env = 0#64) :
    ((Sym.ite (ult n v) z (.bin .sub .W64 n v)).eval env).toNat =
      (n.eval env).toNat - (v.eval env).toNat := by
  simp only [Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  split <;> rename_i hc <;> simp only [BitVec.ult, decide_eq_true_eq] at hc
  · rw [hz]; simp; omega
  · rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]

theorem eval_select_shift {z x v : Sym} (hz : z.eval env = 0#64) :
    ((Sym.ite (ult v (.lit 64)).not z (.bin .shr .W64 x v)).eval env).toNat =
      (x.eval env).toNat >>> (v.eval env).toNat := by
  simp only [Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  have hr := (x.eval env).isLt
  split <;> rename_i hc <;> simp only [Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not] at hc
  · rw [hz, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt
      (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega)
        (by rw [show (BitVec.ofNat 64 64).toNat = 64 from rfl] at hc; omega)))]
    rfl
  · rw [show (BitVec.ofNat 64 64).toNat = 64 from rfl] at hc
    have hs : shiftCount .W64 (v.eval env) = (v.eval env).toNat := by
      show ((v.eval env).setWidth 8).toNat &&& 63 = _
      rw [BitVec.toNat_setWidth, show (63 : Nat) = 2 ^ 6 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      omega
    rw [hs]
    exact BitVec.toNat_ushiftRight _ _

theorem eval_select_suffix {e : Sym} (he : e.eval env = 8#64) :
    (sufS e).eval env = if (env.load 1 64 8).toNat < (env.load 2 0 8).toNat then 8#64
      else off (env.regs .r11) (24 * (env.load 2 0 8).toNat) := by
  simp only [Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.ult]
  by_cases h : (env.load 1 64 8).toNat < (env.load 2 0 8).toNat
  · simp [h, he]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [mul24]

theorem eval_zero {x : Sym} : (zeroQ x).eval env = decide ((x.eval env).toNat = 0) := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  congr 1

end

theorem liftEq {a : BitVec 64} {i j : Nat} (hn : a.toNat + max i j < 2 ^ 64) :
    off a i = off a j ↔ i = j := by
  constructor
  · intro h
    have e := congrArg BitVec.toNat h
    rw [toNat_off (by omega), toNat_off (by omega)] at e
    omega
  · intro h; rw [h]

/-- Read the three limbs of a represented element in a symbolic environment. -/
theorem loadEW {e : Env} {r j : Nat} {x : EW}
    (h : NativeRustcVm.EWAt e.mem0 (off (e.base r) j) x) :
    e.load r j 8 = x.c0.toBitVec ∧ e.load r (j + 8) 8 = x.c1.toBitVec ∧
      e.load r (j + 16) 8 = x.c2.toBitVec := by
  have hl := NativeRustcVmX64.Arrays.ewOf_loads e r j
  have hv : NativeRustcVm.ewOf e.mem0 (e.base r + BitVec.ofNat 64 j) = x :=
    NativeRustcVm.ewOf_of_ewAt h
  rw [hv] at hl
  exact ⟨(congrArg (fun x : EW ↦ x.c0.toBitVec) hl).symm,
    (congrArg (fun x : EW ↦ x.c1.toBitVec) hl).symm,
    (congrArg (fun x : EW ↦ x.c2.toBitVec) hl).symm⟩

theorem St.ew_at_input [Kraken.Labels] {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}
    {Fm : Array (Array FormW)} {SL : BusLayoutW} {m0 m : MachineData} {O : BitVec 64 → Prop}
    {V : Nat → UInt64} {D : List (Sym × Nat)} {o : Nat} (h : Pre L rows bl Fm SL m0)
    (hst : St m0 O V D o m) (hO : ∀ q, O q → outs m0 q) {a : BitVec 64} {x : EW}
    (hi : In m0 a 24) (hx : NativeRustcVm.EWAt m0.dmem a x) : NativeRustcVm.EWAt m.dmem a x := by
  rw [← NativeRustcVm.ewOf_of_ewAt hx, ← hst.ew_eq h hO hi]
  exact NativeRustcVm.ewAt_of_mapped (Mapped.keeps hi.1.1.1 hst.fr.kept)

theorem slot_ge8 [Kraken.Labels] {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}
    {Fm : Array (Array FormW)} {SL : BusLayoutW} {m0 : MachineData}
    (h : Pre L rows bl Fm SL m0) {j : Nat} (h8 : 8 ≤ j) (hj : j < F + 8) :
    8 ≤ (off (fb m0) j).toNat := by
  have hn := h.frame_nw
  unfold NativeRustcVm.NoWrap at hn
  rw [toNat_off (by omega)]
  omega

end
end NativeRustcVmX64.Bus.AccumulateSide
