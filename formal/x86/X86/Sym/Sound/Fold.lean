module

public import X86.Sym.Gf2
public import X86.Sym.LaneSimp

/-!
# Lane-wise vector operations, folded

`mkVBin` and `mkVUn` give the lanes of an operation on 256-bit `lanes4` operands: a bitwise operation or a sum of
64-bit lanes, a shift of each lane, a broadcast of the low lane, a `VPSHUFB` whose literal index vector rotates each
lane by whole bytes. `eval_mkVBin`, `eval_mkVUn`: the folded vector has the operation's value, so a program of such
instructions keeps its vectors as four scalar values each, on which the scalar normal forms work.
-/

namespace X86.Sym

public section

/-- Four lanes, from their `extractLsb'`s, of a vector zero above 256 bits. -/
theorem eq_lanes4 {x : BitVec 512} {a b c d : BitVec 64} (h0 : x.extractLsb' 0 64 = a)
    (h1 : x.extractLsb' 64 64 = b) (h2 : x.extractLsb' 128 64 = c) (h3 : x.extractLsb' 192 64 = d)
    (hz : x.toNat < 2 ^ 256) : x = (d ++ c ++ (b ++ a)).setWidth 512 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_lanes4, ← h0, ← h1, ← h2, ← h3]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

theorem toNat_vext256 (y : AvxWidth.W256.type) : (vext .W256 y).toNat < 2 ^ 256 := by
  have hy : y.toNat < 2 ^ 256 := y.isLt
  simp only [vext, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hy

/-- Bit `j` of four lanes. -/
theorem getLsbD_lanes4 (a b c d : BitVec 64) (j : Nat) :
    ((d ++ c ++ (b ++ a)).setWidth 512).getLsbD j =
      if j < 64 then a.getLsbD j else if j < 128 then b.getLsbD (j - 64) else if j < 192 then c.getLsbD (j - 128)
      else d.getLsbD (j - 192) := by
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
  by_cases h0 : j < 64
  · simp [h0, show j < 128 by omega, show j < 512 by omega]
  by_cases h1 : j < 128
  · simp [h0, h1, show j < 512 by omega]
  by_cases h2 : j < 192
  · simp [h0, h1, h2, show j - 128 < 64 by omega, show j < 512 by omega]
  by_cases h4 : j < 512
  · simp only [h0, h1, h2, h4, show ¬(j - 128 < 64) by omega, decide_true, Bool.true_and, ↓reduceIte]
    exact congrArg d.getLsbD (by omega)
  · simp only [h0, h1, h2, h4, decide_false, Bool.false_and, ↓reduceIte]
    rw [BitVec.getLsbD_of_ge _ _ (by omega)]

/-- Bit `j` of `VPSHUFB`'s value: zero where the index byte's top bit is set, else a bit of the indexed byte of the
same 16-byte block. -/
theorem getLsbD_shuffleBytes {w : Nat} (x m : BitVec w) (j : Nat) :
    (x.shuffleBytes m).getLsbD j = (decide (j < w / 8 * 8) && !(m.lane 8 (j / 8)).msb &&
      x.getLsbD (8 * (16 * (j / 8 / 16) + (m.lane 8 (j / 8)).toNat % 16) + j % 8)) := by
  unfold BitVec.shuffleBytes BitVec.ofLanes
  rw [BitVec.getLsbD_ofLanes_fold _ (by decide) _ _ (Nat.div_mul_le_self w 8)]
  by_cases hj : j < w / 8 * 8
  · simp only [hj, decide_true, Bool.true_and]
    by_cases hm : (m.lane 8 (j / 8)).msb
    · simp [hm]
    · simp only [BitVec.lane] at hm ⊢
      simp only [hm, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
        BitVec.getLsbD_extractLsb', show j % 8 < 8 from Nat.mod_lt _ (by decide), decide_true]
  · simp [hj]

/-- The `VPSHUFB` index vector rotating each 64-bit lane left by `r` bytes, as a 256-bit operand. -/
def maskV (r : Nat) : AvxWidth.W256.type :=
  vlow .W256 ((BitVec.ofNat 64 (rotMask r 3) ++ BitVec.ofNat 64 (rotMask r 2) ++
    (BitVec.ofNat 64 (rotMask r 1) ++ BitVec.ofNat 64 (rotMask r 0))).setWidth 512)

/-- Every index of `maskV r` is in range and picks, for bit `j`, the bit a rotation by `8 r` bits does. -/
def rotMaskOk (r : Nat) : Bool := (List.range 256).all fun j =>
  !((maskV r).lane 8 (j / 8)).msb &&
    8 * (16 * (j / 8 / 16) + ((maskV r).lane 8 (j / 8)).toNat % 16) + j % 8 ==
      64 * (j / 64) + (j % 64 + 64 - 8 * r % 64) % 64

theorem rotMaskOk_all : ∀ r < 8, rotMaskOk r = true := by decide +kernel

theorem rotOfMask_spec {b0 b1 b2 b3 : Sym} {r : Nat} (h : rotOfMask b0 b1 b2 b3 = some r) :
    r < 8 ∧ b0 = .lit (rotMask r 0) ∧ b1 = .lit (rotMask r 1) ∧ b2 = .lit (rotMask r 2) ∧
      b3 = .lit (rotMask r 3) := by
  unfold rotOfMask at h
  split at h
  · have hm := List.find?_some h
    have hr := List.mem_range.mp (List.mem_of_find?_eq_some h)
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hm
    exact ⟨hr, by rw [h0], by rw [h1], by rw [h2], by rw [h3]⟩
  · cases h

variable [Labels] {env : Env}

theorem eval_rol_lit (a : Sym) (k : Nat) :
    (Sym.bin .rol .W64 a (.lit k)).eval env = (a.eval env).rotateLeft (k % 64) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Gf2.shiftCount_lit]

/-- **A byte rotation of each lane** by a literal `VPSHUFB` index vector. -/
theorem eval_shuffle_rot {r : Nat} {b0 b1 b2 b3 : Sym} (h : rotOfMask b0 b1 b2 b3 = some r) (a0 a1 a2 a3 : Sym) :
    (VSym.lanes4 (.bin .rol .W64 a0 (.lit (8 * r))) (.bin .rol .W64 a1 (.lit (8 * r)))
      (.bin .rol .W64 a2 (.lit (8 * r))) (.bin .rol .W64 a3 (.lit (8 * r)))).eval env =
    (VSym.bin .shuffleBytes .W256 (.lanes4 a0 a1 a2 a3) (.lanes4 b0 b1 b2 b3)).eval env := by
  obtain ⟨hr, rfl, rfl, rfl, rfl⟩ := rotOfMask_spec h
  have hc := List.all_eq_true.mp (rotMaskOk_all r hr)
  rw [show (VSym.bin .shuffleBytes .W256 (.lanes4 a0 a1 a2 a3) (.lanes4 (.lit (rotMask r 0)) (.lit (rotMask r 1))
      (.lit (rotMask r 2)) (.lit (rotMask r 3)))).eval env =
    vext .W256 ((vlow .W256 ((VSym.lanes4 a0 a1 a2 a3).eval env)).shuffleBytes (maskV r)) from rfl]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [VSym.eval, eval_rol_lit, BitVec.zeroExtend_eq_setWidth, getLsbD_lanes4]
  simp only [vext, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  simp only [getLsbD_shuffleBytes, vlow, BitVec.take, BitVec.getLsbD_extractLsb', AvxWidth.bits, Nat.zero_add]
  simp only [getLsbD_lanes4]
  by_cases h4 : j < 256
  · have hj' := hc j (List.mem_range.mpr h4)
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hj'
    obtain ⟨hmsb, hsrc⟩ := hj'
    simp only [hmsb, hsrc, Bool.not_false, Bool.and_true, Bool.true_and, show j < 512 by omega,
      show j < 256 / 8 * 8 by omega, decide_true]
    have hs : 64 * (j / 64) + (j % 64 + 64 - 8 * r % 64) % 64 < 256 := by omega
    simp only [hs, decide_true, Bool.true_and]
    by_cases h0 : j < 64
    · simp only [h0, ↓reduceIte, show 64 * (j / 64) + (j % 64 + 64 - 8 * r % 64) % 64 < 64 by omega,
        Gf2.getLsbD_rotl _ _ h0, Nat.mod_mod]
      exact congrArg (BitVec.getLsbD _) (by omega)
    by_cases h1 : j < 128
    · simp only [h0, h1, ↓reduceIte, show ¬(64 * (j / 64) + (j % 64 + 64 - 8 * r % 64) % 64 < 64) by omega,
        show 64 * (j / 64) + (j % 64 + 64 - 8 * r % 64) % 64 < 128 by omega,
        Gf2.getLsbD_rotl _ _ (show j - 64 < 64 by omega), Nat.mod_mod]
      exact congrArg (BitVec.getLsbD _) (by omega)
    by_cases h2 : j < 192
    · simp only [h0, h1, h2, ↓reduceIte, show ¬(64 * (j / 64) + (j % 64 + 64 - 8 * r % 64) % 64 < 64) by omega,
        show ¬(64 * (j / 64) + (j % 64 + 64 - 8 * r % 64) % 64 < 128) by omega,
        show 64 * (j / 64) + (j % 64 + 64 - 8 * r % 64) % 64 < 192 by omega,
        Gf2.getLsbD_rotl _ _ (show j - 128 < 64 by omega), Nat.mod_mod]
      exact congrArg (BitVec.getLsbD _) (by omega)
    · simp only [h0, h1, h2, ↓reduceIte, show ¬(64 * (j / 64) + (j % 64 + 64 - 8 * r % 64) % 64 < 64) by omega,
        show ¬(64 * (j / 64) + (j % 64 + 64 - 8 * r % 64) % 64 < 128) by omega,
        show ¬(64 * (j / 64) + (j % 64 + 64 - 8 * r % 64) % 64 < 192) by omega,
        Gf2.getLsbD_rotl _ _ (show j - 192 < 64 by omega), Nat.mod_mod]
      exact congrArg (BitVec.getLsbD _) (by omega)
  · simp only [h4, decide_false, Bool.false_and, show ¬(j < 64) by omega, show ¬(j < 128) by omega,
      show ¬(j < 192) by omega, ↓reduceIte, Bool.and_false]
    exact BitVec.getLsbD_of_ge _ _ (by omega)

omit [Labels] in
theorem lane_not_vlow (w : AvxWidth) (x : BitVec 512) (s : Nat) (h : s + 64 ≤ w.bits) :
    (~~~vlow w x).extractLsb' s 64 = ~~~x.extractLsb' s 64 := by
  rw [BitVec.extractLsb'_not _ _ _ h, lane_vlow _ _ _ h]

/-- **A lane-wise operation** of two `lanes4` is the operation on each lane. -/
theorem eval_laneWise {op : VBin} (hl : laneWise op = true) (a0 a1 a2 a3 b0 b1 b2 b3 : Sym) :
    (VSym.lanes4 (mkLane2 op a0 b0) (mkLane2 op a1 b1) (mkLane2 op a2 b2) (mkLane2 op a3 b3)).eval env =
    (VSym.bin op .W256 (.lanes4 a0 a1 a2 a3) (.lanes4 b0 b1 b2 b3)).eval env := by
  symm
  cases op <;> simp only [laneWise, Bool.false_eq_true] at hl
  case andn =>
    apply eq_lanes4
    rotate_right
    · exact toNat_vext256 _
    all_goals
      simp only [VSym.eval, VBin.apply]
      lane_simp
      first
        | rw [lane_not_vlow .W256 _ 0 (by decide)] | rw [lane_not_vlow .W256 _ 64 (by decide)]
        | rw [lane_not_vlow .W256 _ 128 (by decide)] | rw [lane_not_vlow .W256 _ 192 (by decide)]
      repeat (first
        | rw [BitVec.extractLsb'_lanes4_0] | rw [BitVec.extractLsb'_lanes4_64] | rw [BitVec.extractLsb'_lanes4_128]
        | rw [BitVec.extractLsb'_lanes4_192])
      simp only [mkLane2, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64]
  all_goals apply eq_lanes4
  all_goals first
    | exact toNat_vext256 _
    | (simp only [VSym.eval, VBin.apply]
       lane_simp
       simp only [mkLane2, Sym.eval, BinOp.apply, low_W64, ext_W64])

/-- A closed vector's value. -/
theorem eval_litVal {a : VSym} {x : BitVec 512} (h : litVal a = some x) : a.eval env = x := by
  unfold litVal at h
  split at h
  · rw [← Option.some.inj h]
    simp only [VSym.eval, Sym.eval]
  · exact absurd h (by simp)

/-- Four literal lanes of a value zero above 256 bits are that value. -/
theorem eval_ofVal {x : BitVec 512} {v : VSym} (h : ofVal x = some v) : v.eval env = x := by
  unfold ofVal at h
  split at h
  · rename_i hz
    cases h
    symm
    simp only [VSym.eval, Sym.eval, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.zeroExtend_eq_setWidth]
    exact eq_lanes4 rfl rfl rfl rfl hz
  · cases h

theorem eval_foldVBin {op : VBin} {w : AvxWidth} {a b v : VSym} (h : foldVBin op w a b = some v) :
    v.eval env = (VSym.bin op w a b).eval env := by
  simp only [foldVBin, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, y, hy, hv⟩ := h
  rw [eval_ofVal hv]
  show _ = op.apply w (a.eval env) (b.eval env)
  rw [eval_litVal hx, eval_litVal hy]

theorem eval_foldVUn {op : VUn} {w : AvxWidth} {a v : VSym} (h : foldVUn op w a = some v) :
    v.eval env = (VSym.un op w a).eval env := by
  simp only [foldVUn, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, hv⟩ := h
  rw [eval_ofVal hv]
  show _ = op.apply w (a.eval env)
  rw [eval_litVal hx]

/-- Zero lanes are the zero vector. -/
theorem eval_zeroLanes : (VSym.lanes4 (.lit 0) (.lit 0) (.lit 0) (.lit 0)).eval env = 0 := by
  show ((BitVec.ofNat 64 0 ++ BitVec.ofNat 64 0) ++ (BitVec.ofNat 64 0 ++ BitVec.ofNat 64 0)).zeroExtend 512 = 0
  decide +kernel

omit [Labels] in
/-- `XOR` and `ANDN` of a value with itself are zero. -/
theorem selfZero_apply {op : VBin} (h : selfZero op = true) (w : AvxWidth) (x : BitVec 512) : op.apply w x x = 0 := by
  cases op <;> simp_all [selfZero, VBin.apply, vext]

theorem eval_mkVBin (op : VBin) (w : AvxWidth) (a b : VSym) :
    (mkVBin op w a b).eval env = (VSym.bin op w a b).eval env := by
  unfold mkVBin
  split
  · rename_i v hv
    exact eval_foldVBin hv
  split
  · rename_i h
    obtain ⟨h1, rfl⟩ := h
    rw [eval_zeroLanes]
    exact (selfZero_apply h1 w _).symm
  split
  · split
    · rename_i r hr
      exact eval_shuffle_rot hr _ _ _ _
    · rfl
  · split
    · rename_i hl
      exact eval_laneWise hl _ _ _ _ _ _ _ _
    · rfl
  · rfl

/-- **A shift of each lane** of a `lanes4`. -/
theorem eval_shift_lanes {n : Nat} (hn : n < 64) (left : Bool) (a0 a1 a2 a3 : Sym) :
    (VSym.lanes4 (.bin (if left then .shl else .shr) .W64 a0 (.lit n)) (.bin (if left then .shl else .shr) .W64 a1 (.lit n))
      (.bin (if left then .shl else .shr) .W64 a2 (.lit n)) (.bin (if left then .shl else .shr) .W64 a3 (.lit n))).eval env =
    (VSym.un (if left then .shlq n else .shrq n) .W256 (.lanes4 a0 a1 a2 a3)).eval env := by
  symm
  cases left <;>
    (apply eq_lanes4
     all_goals first
      | exact toNat_vext256 _
      | (simp only [VSym.eval, VUn.apply, hn, ↓reduceIte, Bool.false_eq_true]
         lane_simp
         simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Gf2.shiftCount_lit, Nat.mod_eq_of_lt hn]
         try rfl))

theorem eval_mkVUn (op : VUn) (w : AvxWidth) (a : VSym) :
    (mkVUn op w a).eval env = (VSym.un op w a).eval env := by
  unfold mkVUn
  split
  · rename_i v hv
    exact eval_foldVUn hv
  split
  · rename_i n a0 a1 a2 a3 _
    split
    · rename_i hn
      exact eval_shift_lanes hn true a0 a1 a2 a3
    · rename_i hn
      symm
      apply eq_lanes4
      all_goals first
        | exact toNat_vext256 _
        | (simp only [VSym.eval, VUn.apply, hn, ↓reduceIte]
           lane_simp
           rfl)
  · rename_i n a0 a1 a2 a3 _
    split
    · rename_i hn
      exact eval_shift_lanes hn false a0 a1 a2 a3
    · rename_i hn
      symm
      apply eq_lanes4
      all_goals first
        | exact toNat_vext256 _
        | (simp only [VSym.eval, VUn.apply, hn, ↓reduceIte]
           lane_simp
           rfl)
  · symm
    apply eq_lanes4
    all_goals first
      | exact toNat_vext256 _
      | (simp only [VSym.eval, VUn.apply]
         lane_simp)
  · rfl

end

end X86.Sym
