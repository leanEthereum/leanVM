module

public import X86.Pilot.NC3BodyCuts
public import X86.Pilot.NC3BodyS218Defs
public import X86.Sym.LaneSimp

/-!
# `New_call_3`'s pack turn: the values

`chi`'s lanes from `wA`'s terms (`chi_lane`, over the 64-bit lanes `ln` of `NC4BodyEval`'s lemmas), the constants'
vectors from the tables' words (`Tab`, `vk_eval`), a YMM register's words (`V4`) and bits, the inner loop's flag
(`flag_set`), and `transpose_bits`' word from its bits (`tw_bit`).
-/

namespace X86.Pilot.NC3BodyS218Ln

open X86.Sym X86.Pilot.NC3Model X86.Pilot.NC3BodyModel X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyS218Defs

@[expose] public section

section
variable [Labels] (E : Env)

/-- Lane `e` of a vector. -/
def ln (v : VSym) (e : Nat) : BitVec 64 := (v.eval E).extractLsb' (64 * e) 64

theorem ln_xor (x y : VSym) {e : Nat} (he : e < 4) : ln E (.bin .xor .W256 x y) e = ln E x e ^^^ ln E y e := by
  unfold ln
  simp only [VSym.eval, VBin.apply]
  generalize x.eval E = X
  generalize y.eval E = Y
  obtain rfl | rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
  all_goals lane_simp

theorem ln_clmul0 (x y : VSym) {e : Nat} (he : e < 4) : ln E (.bin (.clmul 0) .W256 x y) e =
    (BitVec.clmul (ln E x (2 * (e / 2))) (ln E y (2 * (e / 2)))).extractLsb' (64 * (e % 2)) 64 := by
  unfold ln
  simp only [VSym.eval, VBin.apply]
  generalize x.eval E = X
  generalize y.eval E = Y
  obtain rfl | rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
  all_goals lane_simp

theorem ln_clmul17 (x y : VSym) {e : Nat} (he : e < 4) : ln E (.bin (.clmul 17) .W256 x y) e =
    (BitVec.clmul (ln E x (2 * (e / 2) + 1)) (ln E y (2 * (e / 2) + 1))).extractLsb' (64 * (e % 2)) 64 := by
  unfold ln
  simp only [VSym.eval, VBin.apply]
  generalize x.eval E = X
  generalize y.eval E = Y
  obtain rfl | rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
  all_goals lane_simp

theorem ln_unpack (x y : VSym) {e : Nat} (he : e < 4) :
    ln E (.bin (.unpack 64 false) .W256 x y) e = if e % 2 = 0 then ln E x e else ln E y (e - 1) := by
  unfold ln
  simp only [VSym.eval, VBin.apply]
  generalize x.eval E = X
  generalize y.eval E = Y
  obtain rfl | rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
  all_goals lane_simp

theorem ln_l (a b c d : Sym) : ln E (.lanes4 a b c d) 0 = a.eval E ∧ ln E (.lanes4 a b c d) 1 = b.eval E ∧
    ln E (.lanes4 a b c d) 2 = c.eval E ∧ ln E (.lanes4 a b c d) 3 = d.eval E := by
  unfold ln
  simp only [VSym.eval]
  generalize a.eval E = A
  generalize b.eval E = B
  generalize c.eval E = C
  generalize d.eval E = D
  refine ⟨?_, ?_, ?_, ?_⟩ <;> lane_simp

/-- A product's lanes: the two products' low halves. -/
theorem ln_prod (x y : VSym) {e : Nat} (he : e < 4) :
    ln E (.bin (.unpack 64 false) .W256 (.bin (.clmul 0) .W256 x y) (.bin (.clmul 17) .W256 x y)) e =
      lo64 (ln E x e) (ln E y e) := by
  rw [ln_unpack E _ _ he]
  split
  · rename_i h0
    rw [ln_clmul0 E x y he, show 2 * (e / 2) = e by omega, h0]
    rfl
  · rename_i h0
    rw [ln_clmul17 E x y (by omega), show 2 * ((e - 1) / 2) + 1 = e by omega, show (e - 1) % 2 = 0 by omega]
    rfl

theorem ln_lv (r h : Nat) {e : Nat} (he : e < 4) : ln E (lv r h) e = E.load r (32 * h + 8 * e) 8 := by
  unfold lv
  obtain rfl | rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
  · exact (ln_l E _ _ _ _).1
  · exact (ln_l E _ _ _ _).2.1
  · exact (ln_l E _ _ _ _).2.2.1
  · exact (ln_l E _ _ _ _).2.2.2

theorem ln_acV (h : Nat) {e : Nat} (he : e < 4) :
    ln E (acV h) e = E.load 2 (32 * h + 8 * e) 8 ^^^ E.load 0 (32 * h + 8 * e) 8 := by
  have hs : (acS h e).eval E = E.load 2 (32 * h + 8 * e) 8 ^^^ E.load 0 (32 * h + 8 * e) 8 := by
    show BinOp.apply .xor .W64 (E.load 2 _ 8) (E.load 0 _ 8) = _
    simp only [BinOp.apply, low_W64, ext_W64]
  rw [← hs]
  unfold acV
  obtain rfl | rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
  · exact (ln_l E _ _ _ _).1
  · exact (ln_l E _ _ _ _).2.1
  · exact (ln_l E _ _ _ _).2.2.1
  · exact (ln_l E _ _ _ _).2.2.2

/-- **`chi`'s lane** from `wA`'s term: `b c + ones (c + a)` of the three packs' words. -/
theorem chi_lane (h : Nat) {e : Nat} (he : e < 4) :
    ln E (chiT h) e = lo64 (E.load 1 (32 * h + 8 * e) 8) (E.load 2 (32 * h + 8 * e) 8) ^^^
      lo64 (ln E (.reg .mm8) e) (E.load 2 (32 * h + 8 * e) 8 ^^^ E.load 0 (32 * h + 8 * e) 8) := by
  unfold chiT
  rw [ln_xor E _ _ he, ln_prod E _ _ he, ln_prod E _ _ he, ln_lv E _ _ he, ln_lv E _ _ he, ln_acV E _ he]

end

/-! ## A YMM register's words and bits -/

/-- `V4`'s word `e`. -/
def V4w (a b c d : BitVec 64) (e : Nat) : BitVec 64 := [a, b, c, d].getD e 0

theorem V4_lane (a b c d : BitVec 64) {e : Nat} (he : e < 4) :
    (V4 a b c d).extractLsb' (64 * e) 64 = V4w a b c d e := by
  unfold V4 V4w
  obtain rfl | rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
  all_goals lane_simp
  all_goals rfl

/-- A bit of a 512-bit value's 64-bit lane. -/
theorem lane_getLsbD (x : BitVec 512) (e o : Nat) (ho : o < 64) :
    (x.extractLsb' (64 * e) 64).getLsbD o = x.getLsbD (64 * e + o) := by
  rw [BitVec.getLsbD_extractLsb']
  simp [ho]

/-! ## The inner loop's flag -/

theorem flag_set [Labels] (E : Env) : flagC.eval E = true := by
  show (!(low .W8 (BinOp.apply .and .W8 (UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 (E.regs .r11)
    (BitVec.ofNat 64 1))) (BitVec.ofNat 64 1)) == low .W8 (BitVec.ofNat 64 0))) = true
  rw [Bool.not_eq_true', beq_eq_false_iff_ne]
  intro h
  have := congrArg (fun v => v.getLsbD 0) h
  simp [BinOp.apply, UnOp.apply, low, ext, BitVec.replaceLow, Width.bits] at this
  rw [BitVec.getElem_append] at this
  simp at this

/-! ## The constants -/

section
variable [XHostV]

/-- `transpose_bits`' tables (`.LCPI.Product_block_sums_9273493d.5`, `_6`, `_3`, `_7`) in the entry's memory: a field the body's `BP`
gives. -/
structure Tab (m : MachineData) : Prop where
  a5 : word m.dmem t5 = 0x0109010900080008#64
  b5 : word m.dmem (t5 + 8#64) = 0x030B030B020A020A#64
  a6 : word m.dmem t6 = 0x050D050D040C040C#64
  b6 : word m.dmem (t6 + 8#64) = 0x070F070F060E060E#64
  a3 : word m.dmem t3 = 0x0000000400000000#64
  b3 : word m.dmem (t3 + 8#64) = 0x0000000500000001#64
  c3 : word m.dmem (t3 + 16#64) = 0x0000000600000002#64
  d3 : word m.dmem (t3 + 24#64) = 0x0000000700000003#64
  a7 : word m.dmem t7 = 0x8040201008040201#64

/-- **The constants' vectors**: `VRegs`' YMM9 to YMM12 are the literals `wB` starts with. -/
theorem vk_eval {m : MachineData} (hT : Tab m) (E : Env) :
    V4 (word m.dmem t5) (word m.dmem (t5 + 8#64)) (word m.dmem t5) (word m.dmem (t5 + 8#64)) = c9S.eval E ∧
    V4 (word m.dmem t6) (word m.dmem (t6 + 8#64)) (word m.dmem t6) (word m.dmem (t6 + 8#64)) = c10S.eval E ∧
    V4 (word m.dmem t3) (word m.dmem (t3 + 8#64)) (word m.dmem (t3 + 16#64)) (word m.dmem (t3 + 24#64)) =
      c11S.eval E ∧
    V4 (word m.dmem t7) (word m.dmem t7) (word m.dmem t7) (word m.dmem t7) = c12S.eval E := by
  rw [hT.a5, hT.b5, hT.a6, hT.b6, hT.a3, hT.b3, hT.c3, hT.d3, hT.a7]
  exact ⟨rfl, rfl, rfl, rfl⟩

end

/-! ## `transpose_bits`' word -/

/-- Bit `b` of word `k` of `transpose_bits(rows)`: bit `8 k + b / 8` of row `b % 8`. -/
theorem tw_bit (rows : Nat → BitVec 64) (k : Nat) {b : Nat} (hb : b < 64) :
    (tw rows k).getLsbD b = (rows (b % 8)).getLsbD (8 * k + b / 8) := by
  unfold tw
  rw [VecLanes.getLsbD_ofLanes _ (by decide) hb (by omega)]
  simp [Nat.mod_one]

end

end X86.Pilot.NC3BodyS218Ln
