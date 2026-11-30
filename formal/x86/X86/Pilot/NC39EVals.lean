module

public import X86.Pilot.NC39EWalks
public import X86.Pilot.NC39Defs
public import X86.Sym.LaneSimp

/-!
# `eq_sums`' fold block task: the term loop's values

The walks' terms as the model's: the products (`clS_lane`), the flags (`flagB_set`), a term's sum (`uw_succ`).
-/

namespace X86.Pilot.NC39EVals

open X86.Sym X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39EWalks X86.Pilot.NC39Model

@[expose] public section

theorem shl4 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]

theorem mul_nat (x y : BitVec 64) : BinOp.apply .mul .W64 x y = BitVec.ofNat 64 (x.toNat * y.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat]

theorem add_eq (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp only [BinOp.apply, low_W64, ext_W64]

/-- `x <<< 3` is `8 x`, wrapping. -/
theorem shl3_ofNat (x : BitVec 64) : x <<< 3 = BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]

/-- Column word `z0 + j`'s address, as the walk forms it. -/
theorem colA (c z : BitVec 64) (j : Nat) :
    c + (z <<< 3) + BitVec.ofNat 64 j * BitVec.ofNat 64 8 = c + BitVec.ofNat 64 (8 * (z.toNat + j)) := by
  rw [shl3_ofNat, BitVec.add_assoc, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 2
  rw [Nat.mul_add, Nat.mul_comm j 8]

theorem clS_lane0 [Labels] (E : Env) (o : Nat) :
    (Sym.vlane (clS o) 0).eval E = (BitVec.clmul (E.load 1 o 8) (E.load 2 0 8)).extractLsb' 0 64 := by
  simp (disch := decide) only [clS, Sym.eval, VSym.eval, VBin.apply, VUn.apply, vlow_vext, lane_vext,
    BitVec.extractLsb'_clmulLanes_at, BitVec.lane_eq_extractLsb', lane_vlow, BitVec.getLsbD_ofNat8_toNat,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd]
  repeat (first | rw [BitVec.extractLsb'_lanes4_0] | rw [BitVec.extractLsb'_lanes4_64])

theorem clS_lane1 [Labels] (E : Env) (o : Nat) :
    (Sym.vlane (clS o) 1).eval E = (BitVec.clmul (E.load 1 o 8) (E.load 2 0 8)).extractLsb' 64 64 := by
  simp (disch := decide) only [clS, Sym.eval, VSym.eval, VBin.apply, VUn.apply, vlow_vext, lane_vext,
    BitVec.extractLsb'_clmulLanes_at, BitVec.lane_eq_extractLsb', lane_vlow, BitVec.getLsbD_ofNat8_toNat,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd]
  repeat (first | rw [BitVec.extractLsb'_lanes4_0] | rw [BitVec.extractLsb'_lanes4_64])

/-- L22's flag is set. -/
theorem flagB_set [Labels] (E : Env) : flagB.eval E = true := by
  show (!(low .W8 (BinOp.apply .and .W8 (UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 (E.regs .rbp)
    (BitVec.ofNat 64 1))) (BitVec.ofNat 64 1)) == low .W8 (BitVec.ofNat 64 0))) = true
  rw [Bool.not_eq_true', beq_eq_false_iff_ne]
  intro h
  have := congrArg (fun v => v.getLsbD 0) h
  simp [BinOp.apply, UnOp.apply, low, ext, BitVec.replaceLow, Width.bits] at this
  rw [BitVec.getElem_append] at this
  simp at this

/-- One term more. -/
theorem uw_succ (m : MachineData) (h t n e q : Nat) :
    uw m h t (n + 1) e q =
      uw m h t n e q ^^^ (BitVec.clmul (loW m n e) (cwd m t (z0 m h + n))).extractLsb' (64 * q) 64 := rfl

/-- The exit test: `j + 1` against the count. -/
theorem exitC_eval [Labels] {E : Env} {j c : Nat} (hj : E.regs .r10 = BitVec.ofNat 64 j)
    (hc : E.regs .rcx = BitVec.ofNat 64 c) (hj1 : j + 1 < 2 ^ 64) (hc1 : c < 2 ^ 64) :
    exitC.eval E = !decide (j + 1 = c) := by
  simp only [exitC, SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, hj, hc, ← BitVec.ofNat_add]
  congr 1
  by_cases h : j + 1 = c
  · rw [h]; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro h'
    apply h
    have := congrArg BitVec.toNat h'
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hc1] at this

end

end X86.Pilot.NC39EVals
