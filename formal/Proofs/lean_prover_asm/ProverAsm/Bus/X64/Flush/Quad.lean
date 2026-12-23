module

public import ProverAsm.Bus.X64.Flush.Reduce
import Mathlib.Tactic.IntervalCases

/-!
# `ymm` values as four qwords

`quad a b c d` is the `ymm` value of qwords `a`, `b`, `c`, `d` (the high block's `pair` above the low one's). The
lemmas here write each AVX2 operation `flush` runs on `ymm` values given as quads as a quad of the qwords' values,
so that running its products on Kraken's semantics leaves every register a quad of 64-bit terms, as `pair` does
for `xmm` values (`Flush.Reduce`).
-/

namespace ProverAsm.Bus.X64.Flush

open ProverAsm.Lanes ProverAsm.FieldE ProverAsm.FieldLanes64 ProverAsm.FieldLanes64.Seq

@[expose] public section

/-- The `ymm` value of qwords `a`, `b`, `c`, `d`, lowest first. -/
def quad (a b c d : BitVec 64) : BitVec 256 := pair c d ++ pair a b

theorem lane_quad (a b c d : BitVec 64) :
    (quad a b c d).lane 64 0 = a ∧ (quad a b c d).lane 64 1 = b ∧ (quad a b c d).lane 64 2 = c ∧
      (quad a b c d).lane 64 3 = d := by
  have h0 : (quad a b c d).lane 128 0 = pair a b := BitVec.extractLsb'_append_eq_right
  have h1 : (quad a b c d).lane 128 1 = pair c d := BitVec.extractLsb'_append_eq_left
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← lane_lane_128 _ 0 0 (by decide), h0, lane_pair_zero]
  · rw [← lane_lane_128 _ 0 1 (by decide), h0, lane_pair_one]
  · rw [← lane_lane_128 _ 1 0 (by decide), h1, lane_pair_zero]
  · rw [← lane_lane_128 _ 1 1 (by decide), h1, lane_pair_one]

@[simp] theorem lane_quad_0 (a b c d : BitVec 64) : (quad a b c d).lane 64 0 = a := (lane_quad a b c d).1
@[simp] theorem lane_quad_1 (a b c d : BitVec 64) : (quad a b c d).lane 64 1 = b := (lane_quad a b c d).2.1
@[simp] theorem lane_quad_2 (a b c d : BitVec 64) : (quad a b c d).lane 64 2 = c := (lane_quad a b c d).2.2.1
@[simp] theorem lane_quad_3 (a b c d : BitVec 64) : (quad a b c d).lane 64 3 = d := (lane_quad a b c d).2.2.2

/-- A `ymm` value is the quad of its qwords. -/
theorem eq_quad {x : BitVec 256} {a b c d : BitVec 64} (h0 : x.lane 64 0 = a) (h1 : x.lane 64 1 = b)
    (h2 : x.lane 64 2 = c) (h3 : x.lane 64 3 = d) : x = quad a b c d := by
  apply eq_of_lane_eq 64 4
  intro j hj
  interval_cases j <;> simp [*]

theorem xor_quad (a b c d e f g h : BitVec 64) :
    quad a b c d ^^^ quad e f g h = quad (a ^^^ e) (b ^^^ f) (c ^^^ g) (d ^^^ h) :=
  eq_quad (by simp [lane_xor]) (by simp [lane_xor]) (by simp [lane_xor]) (by simp [lane_xor])

theorem unpack_lo_quad (a b c d e f g h : BitVec 64) (hw) :
    BitVec.unpack (w := .W256) .W64 false (quad a b c d) (quad e f g h) hw = quad a e c g :=
  eq_quad (by rw [lane_unpack _ _ _ _ 0 (by decide)]; simp) (by rw [lane_unpack _ _ _ _ 1 (by decide)]; simp)
    (by rw [lane_unpack _ _ _ _ 2 (by decide)]; simp) (by rw [lane_unpack _ _ _ _ 3 (by decide)]; simp)

theorem unpack_hi_quad (a b c d e f g h : BitVec 64) (hw) :
    BitVec.unpack (w := .W256) .W64 true (quad a b c d) (quad e f g h) hw = quad b f d h :=
  eq_quad (by rw [lane_unpack _ _ _ _ 0 (by decide)]; simp) (by rw [lane_unpack _ _ _ _ 1 (by decide)]; simp)
    (by rw [lane_unpack _ _ _ _ 2 (by decide)]; simp) (by rw [lane_unpack _ _ _ _ 3 (by decide)]; simp)

theorem mapLanes_quad (f : BitVec 64 → BitVec 64) (a b c d : BitVec 64) (hw) :
    BitVec.mapLanes (simdW := .W256) .W64 f (quad a b c d) hw = quad (f a) (f b) (f c) (f d) :=
  eq_quad (by rw [lane_mapLanes .W64 _ _ _ 0 (by decide)]; simp)
    (by rw [lane_mapLanes .W64 _ _ _ 1 (by decide)]; simp)
    (by rw [lane_mapLanes .W64 _ _ _ 2 (by decide)]; simp)
    (by rw [lane_mapLanes .W64 _ _ _ 3 (by decide)]; simp)

theorem packedBinOp_quad (op : BitVec 64 → BitVec 64 → BitVec 64) (a b c d e f g h : BitVec 64) (hw) :
    BitVec.packedBinOp (simdW := .W256) .W64 op (quad a b c d) (quad e f g h) hw =
      quad (op a e) (op b f) (op c g) (op d h) :=
  eq_quad (by rw [lane_packedBinOp .W64 _ _ _ _ 0 (by decide)]; simp)
    (by rw [lane_packedBinOp .W64 _ _ _ _ 1 (by decide)]; simp)
    (by rw [lane_packedBinOp .W64 _ _ _ _ 2 (by decide)]; simp)
    (by rw [lane_packedBinOp .W64 _ _ _ _ 3 (by decide)]; simp)

/-- `vpclmulqdq $0`: each block's product of the blocks' low qwords. -/
theorem clmulQwords_quad (a b c d e f g h : BitVec 64) :
    BitVec.clmulQwords (w := .W256) (quad a b c d) (quad e f g h) 0#8 =
      quad ((BitVec.clmul a e).lane 64 0) ((BitVec.clmul a e).lane 64 1) ((BitVec.clmul c g).lane 64 0)
        ((BitVec.clmul c g).lane 64 1) :=
  eq_quad (by rw [lane_clmulQwords_64 _ _ _ 0 0 (by decide) (by decide)]; simp)
    (by rw [lane_clmulQwords_64 _ _ _ 0 1 (by decide) (by decide)]; simp)
    (by rw [lane_clmulQwords_64 _ _ _ 1 0 (by decide) (by decide)]; simp)
    (by rw [lane_clmulQwords_64 _ _ _ 1 1 (by decide) (by decide)]; simp)

/-- `vpermq`: qword `i` the one bits `2i`, `2i + 1` of `imm` pick. -/
theorem permuteQwords_quad (a b c d : BitVec 64) (imm : BitVec 8) :
    BitVec.permuteQwords (w := .W256) (quad a b c d) imm =
      quad ((quad a b c d).lane 64 (imm.toNat % 4)) ((quad a b c d).lane 64 ((imm.toNat >>> 2) % 4))
        ((quad a b c d).lane 64 ((imm.toNat >>> 4) % 4)) ((quad a b c d).lane 64 ((imm.toNat >>> 6) % 4)) :=
  eq_quad (by rw [BitVec.permuteQwords, lane_ofLanes .W256 .W64 _ _ 0 (by decide)]; simp)
    (by rw [BitVec.permuteQwords, lane_ofLanes .W256 .W64 _ _ 1 (by decide)]; simp)
    (by rw [BitVec.permuteQwords, lane_ofLanes .W256 .W64 _ _ 2 (by decide)]; simp)
    (by rw [BitVec.permuteQwords, lane_ofLanes .W256 .W64 _ _ 3 (by decide)]; simp)

/-- A qword of a dword blend whose two dwords come from one source. -/
theorem lane_blend32 (x y : BitVec 256) (imm : BitVec 8) (j : Nat) (hj : j < 4)
    (he : imm.getLsbD ((2 * j) % 8) = imm.getLsbD ((2 * j + 1) % 8)) :
    (BitVec.blend (w := .W256) .W32 x y imm).lane 64 j =
      if imm.getLsbD ((2 * j) % 8) then y.lane 64 j else x.lane 64 j := by
  apply eq_of_lane_eq 32 2
  intro t ht
  rw [lane_lane _ 32 2 j t ht, BitVec.blend, lane_ofLanes .W256 .W32 _ _ (2 * j + t) (by simp; omega)]
  have hb : imm.getLsbD ((2 * j + t) % 8) = imm.getLsbD ((2 * j) % 8) := by
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · rfl
    · exact he.symm
  simp only [LaneWidth.bits]
  rw [hb]
  split <;> rw [lane_lane _ 32 2 j t ht]

/-- `vpsrldq $8`: each block's high qword moved down, zero above. -/
theorem alignBytes_8_quad (a b c d : BitVec 64) :
    BitVec.alignBytes (w := .W256) 0#256 (quad a b c d) 8#8 = quad b 0 d 0 := by
  apply eq_of_lane_eq 8 32
  intro j hj
  rw [BitVec.alignBytes, lane_ofLanes .W256 .W8 _ _ j (by simp; omega)]
  simp only [LaneWidth.bits]
  have hq : ∀ v : BitVec 256, ∀ k, k < 32 → v.lane 8 k = (v.lane 64 (k / 8)).lane 8 (k % 8) := fun v k _ ↦ by
    rw [lane_lane _ 8 8 _ _ (Nat.mod_lt _ (by omega)), Nat.div_add_mod]
  interval_cases j <;> simp (disch := decide) [hq]

/-- `vpbroadcastq`: the qword in every qword. -/
theorem ofLanes_bcast (x : BitVec 64) (hw) :
    BitVec.ofLanes .W256 .W64 (fun _ ↦ x) hw = quad x x x x :=
  eq_quad (lane_ofLanes .W256 .W64 _ _ 0 (by decide)) (lane_ofLanes .W256 .W64 _ _ 1 (by decide))
    (lane_ofLanes .W256 .W64 _ _ 2 (by decide)) (lane_ofLanes .W256 .W64 _ _ 3 (by decide))

/-- An `xmm` value read as a `ymm` value: zero above. -/
theorem take_256_pair (a b : BitVec 64) : (BitVec.zeroExtend 512 (pair a b)).take 256 = quad a b 0 0 := by
  apply eq_quad <;> apply BitVec.eq_of_getLsbD_eq <;> intro k hk <;>
    simp [BitVec.lane, BitVec.take, getLsbD_pair, hk, show k < 512 by omega, show 64 + k < 512 by omega,
      show 128 + k < 512 by omega, show 192 + k < 512 by omega, show ¬ 64 + k < 64 by omega,
      show ¬ 192 + k < 64 by omega, show 192 + k - 64 = 128 + k by omega,
      BitVec.getLsbD_of_ge b (128 + k) (by omega)]

/-- A `ymm` value read as an `xmm` value: its low block. -/
theorem take_128_quad (a b c d : BitVec 64) : (BitVec.zeroExtend 512 (quad a b c d)).take 128 = pair a b := by
  rw [← pair_lanes ((BitVec.zeroExtend 512 (quad a b c d)).take 128)]
  congr 1 <;> apply BitVec.eq_of_getLsbD_eq <;> intro k hk <;>
    simp [BitVec.lane, BitVec.take, quad, hk, show k < 512 by omega, show 64 + k < 512 by omega] <;>
    rw [BitVec.getLsbD_append, getLsbD_pair] <;>
    simp [hk, show k < 128 by omega, show 64 + k < 128 by omega, show ¬ 64 + k < 64 by omega]

/-- `vmovq` to an `xmm` register: the qword, zero above. -/
theorem zeroExtend_128_eq_pair (x : BitVec 64) : BitVec.zeroExtend 128 x = pair x 0 := setWidth_eq_pair x

/-- `vinserti128 $1`: the `xmm` value as the high block. -/
theorem insert_quad (a b c d e f : BitVec 64) (h) :
    BitVec.ofLanes .W256 .W128 (fun i ↦ if (i.val == 1) = true then pair e f else (quad a b c d).lane 128 i.val) h =
      quad a b e f := by
  apply eq_quad
  · rw [← lane_lane_128 _ 0 0 (by decide), lane_ofLanes .W256 .W128 _ _ 0 (by decide)]; simp [lane_lane_128]
  · rw [← lane_lane_128 _ 0 1 (by decide), lane_ofLanes .W256 .W128 _ _ 0 (by decide)]; simp [lane_lane_128]
  · rw [← lane_lane_128 _ 1 0 (by decide), lane_ofLanes .W256 .W128 _ _ 1 (by decide)]; simp
  · rw [← lane_lane_128 _ 1 1 (by decide), lane_ofLanes .W256 .W128 _ _ 1 (by decide)]; simp

/-- `vpblendd` whose dwords pair into qwords: qword `j` from the second source where bit `2 j` of `imm` is
set. -/
theorem blend_quad (a b c d e f g h : BitVec 64) (imm : BitVec 8) (hw)
    (h0 : imm.getLsbD 0 = imm.getLsbD 1) (h1 : imm.getLsbD 2 = imm.getLsbD 3)
    (h2 : imm.getLsbD 4 = imm.getLsbD 5) (h3 : imm.getLsbD 6 = imm.getLsbD 7) :
    BitVec.blend (w := .W256) .W32 (quad a b c d) (quad e f g h) imm hw =
      quad (if imm.getLsbD 0 then e else a) (if imm.getLsbD 2 then f else b)
        (if imm.getLsbD 4 then g else c) (if imm.getLsbD 6 then h else d) := by
  apply eq_quad
  · rw [lane_blend32 _ _ _ 0 (by decide) h0]; split <;> simp
  · rw [lane_blend32 _ _ _ 1 (by decide) h1]; split <;> simp
  · rw [lane_blend32 _ _ _ 2 (by decide) h2]; split <;> simp
  · rw [lane_blend32 _ _ _ 3 (by decide) h3]; split <;> simp

theorem blend_48_quad (a b c d e f g h : BitVec 64) (hw) :
    BitVec.blend (w := .W256) .W32 (quad a b c d) (quad e f g h) 48#8 hw = quad a b g d := by
  rw [blend_quad _ _ _ _ _ _ _ _ _ hw (by decide) (by decide) (by decide) (by decide)]; rfl

theorem blend_240_quad (a b c d e f g h : BitVec 64) (hw) :
    BitVec.blend (w := .W256) .W32 (quad a b c d) (quad e f g h) 240#8 hw = quad a b g h := by
  rw [blend_quad _ _ _ _ _ _ _ _ _ hw (by decide) (by decide) (by decide) (by decide)]; rfl

theorem blend_60_quad (a b c d e f g h : BitVec 64) (hw) :
    BitVec.blend (w := .W256) .W32 (quad a b c d) (quad e f g h) 60#8 hw = quad a f g d := by
  rw [blend_quad _ _ _ _ _ _ _ _ _ hw (by decide) (by decide) (by decide) (by decide)]; rfl

/-- The immediates `flush`'s products use, as Kraken reads them. -/
theorem take_imm_8 : BitVec.take (8 : BitVec 64) 8 = 8#8 := rfl
theorem take_imm_48 : BitVec.take (48 : BitVec 64) 8 = 48#8 := rfl
theorem take_imm_60 : BitVec.take (60 : BitVec 64) 8 = 60#8 := rfl
theorem take_imm_68 : BitVec.take (68 : BitVec 64) 8 = 68#8 := rfl
theorem take_imm_75 : BitVec.take (75 : BitVec 64) 8 = 75#8 := rfl
theorem take_imm_85 : BitVec.take (85 : BitVec 64) 8 = 85#8 := rfl
theorem take_imm_164 : BitVec.take (164 : BitVec 64) 8 = 164#8 := rfl
theorem take_imm_212 : BitVec.take (212 : BitVec 64) 8 = 212#8 := rfl
theorem take_imm_240 : BitVec.take (240 : BitVec 64) 8 = 240#8 := rfl
theorem take_imm_248 : BitVec.take (248 : BitVec 64) 8 = 248#8 := rfl

/-- `karatsuba_vec2`'s `pack`: the two elements' coefficient in the blocks' low qwords. -/
theorem pack2_quad (c : Fin 2 → BitVec 64) : pack2 c = quad (c 0) 0 (c 1) 0 :=
  eq_quad (by rw [pack2, lane_ofLanes .W256 .W64 _ _ 0 (by decide)]; rfl)
    (by rw [pack2, lane_ofLanes .W256 .W64 _ _ 1 (by decide)]; rfl)
    (by rw [pack2, lane_ofLanes .W256 .W64 _ _ 2 (by decide)]; rfl)
    (by rw [pack2, lane_ofLanes .W256 .W64 _ _ 3 (by decide)]; rfl)

/-- `vpshufd $68`: each block's low qword twice. -/
theorem shuffleDwords_68_quad (a b c d : BitVec 64) :
    BitVec.shuffleDwords (w := .W256) (quad a b c d) 68#8 = quad a a c c := by
  rw [← unpack_lo_quad a b c d a b c d (by decide)]
  apply eq_of_lane_eq 32 8
  intro i hi
  have hl : ∀ x : BitVec 256, x.lane 32 i = (x.lane (32 * 2) (i / 2)).lane 32 (i % 2) := fun x ↦ by
    rw [lane_lane _ 32 2 _ _ (Nat.mod_lt _ (by omega)), Nat.div_add_mod]
  rw [lane_shuffleDwords _ _ i (by simp only [AvxWidth.bits]; omega), hl (BitVec.unpack _ _ _ _ _),
    show 32 * 2 = 64 from rfl, lane_unpack (w := .W256) false _ _ _ (i / 2) (by simp only [AvxWidth.bits]; omega),
    ite_self, show 64 = 32 * 2 from rfl, lane_lane _ 32 2 _ _ (Nat.mod_lt _ (by omega))]
  congr 1
  interval_cases i <;> rfl

/-- Two `xmm` values side by side, as the semantics leaves a quad. -/
theorem append_pair (a b c d : BitVec 64) : pair c d ++ pair a b = quad a b c d := rfl

/-- `vpshufd $238`: each block's high qword twice. -/
theorem shuffleDwords_238_quad (a b c d : BitVec 64) :
    BitVec.shuffleDwords (w := .W256) (quad a b c d) 238#8 = quad b b d d := by
  rw [← unpack_hi_quad a b c d a b c d (by decide)]
  exact SeqVec2.shuffleDwords_238_unpack _ (by decide)

/-- The table lookup on the top nibbles of four qwords: `gSpillOf` of each. -/
theorem shuffleBytes_gSpill_quad (a b c d : BitVec 64) :
    BitVec.shuffleBytes (w := .W256) (gSpillTable .W256) (quad (a >>> 60) (b >>> 60) (c >>> 60) (d >>> 60)) =
      quad (gSpillOf (a >>> 60)) (gSpillOf (b >>> 60)) (gSpillOf (c >>> 60)) (gSpillOf (d >>> 60)) := by
  rw [← mapLanes_quad (· >>> 60) a b c d (by decide)]
  exact eq_quad (by rw [lane_gSpill _ 0 (by decide)]; simp; rfl) (by rw [lane_gSpill _ 1 (by decide)]; simp; rfl)
    (by rw [lane_gSpill _ 2 (by decide)]; simp; rfl) (by rw [lane_gSpill _ 3 (by decide)]; simp; rfl)

end

end ProverAsm.Bus.X64.Flush
