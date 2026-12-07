/-
  Rv64mc.Proof.Keccak.LinearTransposeArith

  `linear_transpose::<E>` keeps its contract (`Spec.Keccak.LinearTranspose.spec`). Its frame holds `g` (1600 `E`s
  at `top - 30792`) and the column sums (320 `E`s at `top - 5192`), and the result's header at `top - 72`. Three
  loops: `g`'s fill (`loop1`, by lane and bit, the tables `KECCAK_PI` and `KECCAK_RHO` read at the lane), the
  column sums (`loop2`, `columns[j % 320] += g[j]`, the index by a multiplication), and the result (`loop3`, the
  rows `(x + 1) % 5` and `(x + 4) % 5` by a multiplication and masks). Each loop lemma ends at a continuation, the
  next segment's.
-/

import Rv64mc.Spec.Runtime.Mem
import Rv64mc.Core.ReprLemmas
import Rv64mc.Model.Extra.Keccak
import Rv64mc.Proof.Keccak.Mem
import Rv64mc.Tactic.Sym

namespace Rv64mc.Proof.Keccak.LinearTranspose

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters


/-! ## Arithmetic -/

theorem mulhu_eval (a c : Word) : BinOp.mulhu.eval a c = BitVec.ofNat 64 (a.toNat * c.toNat / 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.eval, BitVec.truncate_eq_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have ha := a.isLt; have hc := c.isLt
  have h : a.toNat * c.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hc
  have e : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by rw [← Nat.pow_add]
  rw [Nat.mod_eq_of_lt (show a.toNat < 2 ^ 128 by omega), Nat.mod_eq_of_lt (show c.toNat < 2 ^ 128 by omega),
    Nat.mod_eq_of_lt (show a.toNat * c.toNat < 2 ^ 128 by omega)]

theorem ofNat_ushiftRight {x : Nat} (hx : x < 2 ^ 64) (k : Nat) :
    BitVec.ofNat 64 x >>> k = BitVec.ofNat 64 (x / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hx]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)).symm

theorem mulhu_lit {j c : Nat} (hj : j < 2 ^ 64) (hc : c < 2 ^ 64) :
    BinOp.mulhu.eval (BitVec.ofNat 64 j) (BitVec.ofNat 64 c) = BitVec.ofNat 64 (j * c / 2 ^ 64) := by
  rw [mulhu_eval, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hc]

theorem div320 {j : Nat} (hj : j < 1600) : j * 14757395258967641293 / 2 ^ 64 / 2 ^ 8 = j / 320 := by
  rw [Nat.div_div_eq_div_mul, show (2 : Nat) ^ 64 * 2 ^ 8 = 4722366482869645213696 from rfl]
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 320 ∧ j = 320 * q + r :=
    ⟨j / 320, j % 320, Nat.mod_lt _ (by omega), (Nat.div_add_mod j 320).symm⟩
  rw [show (320 * q + r) / 320 = q by omega]
  apply Nat.div_eq_of_lt_le <;> omega

theorem neg5120 : (18446744073709546496#64 : BitVec 64) = -5120#64 := by decide +kernel

/-- The column `columns[j % 320]` of the column loop: `j - 320 (j / 320)`, the quotient by `mulhu`. -/
theorem cols_off {j : Nat} (hj : j < 1600) :
    BitVec.ofNat 64 (16 * j) +
      BinOp.mulhu.eval (BitVec.ofNat 64 j) 14757395258967641293#64 >>> 8 * 18446744073709546496#64 =
      BitVec.ofNat 64 (16 * (j % 320)) := by
  rw [mulhu_lit (by omega) (by decide), ofNat_ushiftRight (Nat.div_lt_of_lt_mul (by omega)), div320 hj, neg5120,
    show 16 * j = 16 * (j % 320) + j / 320 * 5120 by omega, BitVec.ofNat_add (16 * (j % 320)),
    BitVec.ofNat_mul (j / 320) 5120, BitVec.mul_neg, BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero]

theorem cols_addr (q : Word) {j : Nat} (hj : j < 1600) :
    q + BitVec.ofNat 64 (16 * j) +
      BinOp.mulhu.eval (BitVec.ofNat 64 j) 14757395258967641293#64 >>> 8 * 18446744073709546496#64 =
      q + BitVec.ofNat 64 (16 * (j % 320)) := by
  rw [BitVec.add_assoc, cols_off hj]

theorem cols_addr8 (q : Word) {j : Nat} (hj : j < 1600) :
    q + BitVec.ofNat 64 (16 * j) + 8#64 +
      BinOp.mulhu.eval (BitVec.ofNat 64 j) 14757395258967641293#64 >>> 8 * 18446744073709546496#64 =
      q + BitVec.ofNat 64 (16 * (j % 320)) + 8#64 := by
  rw [BitVec.add_assoc, BitVec.add_comm 8#64, ← BitVec.add_assoc, cols_addr q hj]

theorem div5 {q : Nat} (hq : q < 25) : q * 3689348814741910324 / 2 ^ 64 = q / 5 := by
  rw [show (2 : Nat) ^ 64 = 18446744073709551616 from rfl]
  obtain ⟨a, b, hb, rfl⟩ : ∃ a b, b < 5 ∧ q = 5 * a + b :=
    ⟨q / 5, q % 5, Nat.mod_lt _ (by omega), (Nat.div_add_mod q 5).symm⟩
  rw [show (5 * a + b) / 5 = a by omega]
  apply Nat.div_eq_of_lt_le <;> omega

set_option maxHeartbeats 200000 in
theorem xval {j : Nat} (hj : j < 1600) :
    BitVec.ofNat 64 j >>> 6 -
      (BinOp.mulhu.eval (BitVec.ofNat 64 j >>> 6) 3689348814741910324#64 <<< 2 +
        BinOp.mulhu.eval (BitVec.ofNat 64 j >>> 6) 3689348814741910324#64) = BitVec.ofNat 64 (j / 64 % 5) := by
  rw [ofNat_ushiftRight (by omega), show (2 : Nat) ^ 6 = 64 from rfl, mulhu_lit (by omega) (by decide),
    div5 (by omega), BitVec.shiftLeft_eq_mul_twoPow]
  obtain ⟨a, b, hb, e⟩ : ∃ a b, b < 5 ∧ j / 64 = 5 * a + b :=
    ⟨j / 64 / 5, j / 64 % 5, Nat.mod_lt _ (by omega), (Nat.div_add_mod _ 5).symm⟩
  rw [e, show (5 * a + b) / 5 = a by omega, show (5 * a + b) % 5 = b by omega,
    show BitVec.twoPow 64 2 = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_mul, BitVec.ofNat_add_ofNat,
    show a * 4 + a = 5 * a by omega, BitVec.ofNat_add (5 * a) b, BitVec.add_comm, BitVec.add_sub_cancel]

/-! ## The frame's objects -/

/-- `g`'s entries: the weight each position of θ's output carries. -/
def gF (ws : List E) (k : Nat) : Word × Word := Model.limbs ((Model.transposeG ws).getD k 0)

/-- The column sums after `j` positions. -/
def colsF (ws : List E) (j c : Nat) : Word × Word := Model.limbs ((Model.colsUpTo (Model.transposeG ws) j).getD c 0)

/-- The column sums after one more position. -/
theorem colsF_succ (ws : List E) {j : Nat} (hj : j < 1600) (c : Nat) :
    colsF ws (j + 1) c = if c = j % 320 then Model.eAdd (colsF ws j (j % 320)) (gF ws j) else colsF ws j c := by
  have hl : j < (Model.transposeG ws).length := by rw [Model.transposeG_length_eq]; exact hj
  unfold colsF gF
  rw [Model.colsUpTo_succ _ hl, Model.set_getD_eq, Model.colsUpTo_length, Model.eAdd_eq,
    ← List.getD_eq_getElem _ 0 hl]
  by_cases h : c = j % 320
  · rw [ite_eq_left ⟨h.symm, Nat.mod_lt _ (by decide)⟩, ite_eq_left h]
  · rw [ite_eq_right (fun h' => h h'.1.symm), ite_eq_right h]

/-! ## The result -/

/-- Position `k` of the result. -/
def outE (ws : List E) (k : Nat) : E :=
  (Model.transposeG ws).getD k 0 +
    (Model.transposeColumns (Model.transposeG ws)).getD (64 * ((k / 64 % 5 + 1) % 5) + k % 64) 0 +
    (Model.transposeColumns (Model.transposeG ws)).getD (64 * ((k / 64 % 5 + 4) % 5) + (k % 64 + 1) % 64) 0

/-- The limbs of position `j` of the result, from `g` and the two column sums the code reads, in its order. -/
theorem outE_limbs (ws : List E) {j : Nat} {a b : Nat}
    (ha : a / 16 = 64 * ((j / 64 % 5 + 1) % 5) + j % 64) (hb : b / 16 = 64 * ((j / 64 % 5 + 4) % 5) + (j % 64 + 1) % 64) :
    ((colsF ws 1600 (a / 16)).1 ^^^ (gF ws j).1 ^^^ (colsF ws 1600 (b / 16)).1) = (Model.limbs (outE ws j)).1 ∧
      ((colsF ws 1600 (a / 16)).2 ^^^ (gF ws j).2 ^^^ (colsF ws 1600 (b / 16)).2) = (Model.limbs (outE ws j)).2 := by
  have hl : (Model.transposeG ws).length = 1600 := Model.transposeG_length_eq ws
  have hc : Model.colsUpTo (Model.transposeG ws) 1600 = Model.transposeColumns (Model.transposeG ws) := by
    rw [← hl]; exact Model.colsUpTo_full _
  rw [ha, hb]
  unfold outE colsF gF
  rw [hc, ← Model.eAdd_eq, ← Model.eAdd_eq]
  simp only [Model.eAdd]
  exact ⟨by rw [BitVec.xor_comm ((Model.limbs _).1)], by rw [BitVec.xor_comm ((Model.limbs _).2)]⟩

set_option hygiene false in
/-- One position of the result's loop after its last stop: the three column reads normalized and read, the stores
    made the next position's, and the head or the exit. -/
macro "lt_close3" : tactic => `(tactic| first
  | exact absurd (by rw [succ_ofNat, show j + 1 = 1600 by omega]) hc
  | (
  rw [colA_eq]
  first | rw [colB0_eq] | rw [colB_eq]
  simp (disch := omega) only [PairsAt.get0 hinv_25, PairsAt.get1 hinv_25, (hinv_24 _ hjl).1, (hinv_24 _ hjl).2]
  rw [(outE_limbs ws (by omega) (by omega)).1, (outE_limbs ws (by omega) (by omega)).2]
  have hm := loop3_mem htop hjl ⟨hinv_22, hinv_23, hinv_24, hinv_25, hinv_26, hinv_27, hinv_28, hinv_29, hinv_30, hinv_31, hinv_32⟩
  first
  | (apply ih (j + 1) _ _ (by omega)
     obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11⟩ := hm
     rv_close
     all_goals first | exact succ_ofNat _ | exact step_ptr _ _ | with_reducible assumption)
  | (have e : j + 1 = 1600 := (ofNat_inj (by omega) (by omega)).1 ((succ_ofNat j).symm.trans hc)
     rw [e] at hm
     obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11⟩ := hm
     apply hfin
     rv_close
     all_goals first | exact hc | with_reducible assumption)))

/-! The masks and row offsets of the result's loop for each `x = j / 64 % 5`, closed words. -/

set_option hygiene false in
/-- One pass of the result's loop from its head: `x = j / 64 % 5` by cases, each to the next head or the exit. -/
macro "lt_iter3" : tactic => `(tactic| (
  have hjl : j < 1600 := by omega
  rv_intro hinv
  rv_sym hp stop [314, 332]
  · rw [xval hjl] at hc ⊢
    have hx : j / 64 % 5 = 0 := by rw [ofNat_inj (by omega) (by decide)] at hc; exact hc
    rw [hx]
    rv_sym hp stop [314, 332]
    rv_sym hp stop [314, 332]
    all_goals (rw [maskA0]; lt_close3)
  · rw [xval hjl] at hc ⊢
    have hx : j / 64 % 5 = 1 ∨ j / 64 % 5 = 2 ∨ j / 64 % 5 = 3 ∨ j / 64 % 5 = 4 := by
      rw [ofNat_inj (by omega) (by decide)] at hc; omega
    rcases hx with hx | hx | hx | hx <;> rw [hx] <;> rv_sym hp stop [314, 332]
    all_goals (first | rw [maskA1, rowB1] | rw [maskA2, rowB2] | rw [maskA3, rowB3] | rw [maskA4, rowB4])
    all_goals lt_close3))

/-! ## The tables -/

theorem rho_lt (k : Nat) (hk : k < 25) : Model.keccakRhoRust.getD k 0 < 64 := by
  have : ∀ k, k < 25 → Model.keccakRhoRust.getD k 0 < 64 := by decide
  exact this k hk

theorem pi_lt (k : Nat) (hk : k < 25) : Model.keccakPiRust.getD k 0 < 25 := by
  have : ∀ k, k < 25 → Model.keccakPiRust.getD k 0 < 25 := by decide
  exact this k hk

theorem sext32 {r : Nat} (hr : r < 64) :
    UnOp.eval (UnOp.sext .b4) ((BitVec.ofNat 32 r).zeroExtend 64) = BitVec.ofNat 64 r := by
  have : ∀ r, r < 64 → UnOp.eval (UnOp.sext .b4) ((BitVec.ofNat 32 r).zeroExtend 64) = BitVec.ofNat 64 r := by
    decide +kernel
  exact this r hr

theorem shl_ofNat (k s : Nat) : BitVec.ofNat 64 k <<< s = BitVec.ofNat 64 (2 ^ s * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mul_comm (2 ^ s), Nat.mod_mul_mod]

/-! ## `g`'s fill -/

/-- **A doubleword whose eight bytes are zero** is zero, at an aligned address. -/
theorem getMem_eq_zero {M : MachineState} {a : Word} (ha : a.toNat % 8 = 0) (ha' : a.toNat + 8 < 2 ^ 64)
    (h : ∀ k, k < 8 → M.getByte (a + BitVec.ofNat 64 k) = 0#8) : M.getMem a = 0#64 := by
  have e : ∀ k, k < 8 → extractByte (M.getMem a) k = 0#8 := fun k hk => by
    have := h k hk
    have hn : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := toNat_add_ofNat (by omega)
    have hal : alignToDword (a + BitVec.ofNat 64 k) = a := by
      apply BitVec.eq_of_toNat_eq; rw [toNat_alignToDword, hn]; omega
    simpa [MachineState.getByte, hal, byteOffset_eq_toNat_mod, hn, Nat.add_mod, ha, Nat.mod_eq_of_lt hk] using this
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (fun b => BitVec.getLsbD b (i % 8)) (e (i / 8) (by omega))
  simp only [extractByte, BitVec.getLsbD_setWidth, BitVec.truncate_eq_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_zero] at this
  simp only [BitVec.getLsbD_zero]
  rw [show i = i / 8 * 8 + i % 8 by omega]
  simpa [Nat.mod_lt _ (show 8 > 0 by decide)] using this

set_option hygiene false in
/-- One bit of `g`'s fill from the inner head: the read from `w`, the two stores, and the inner head again, the
    outer head and on to the inner one, or the column sums' head after `memset`. -/
macro "lt_iter1" : tactic => `(tactic| (
  have hlane : lane < 25 := by omega
  have hkn : 64 * lane + z < 1600 := by omega
  rv_intro hinv
  obtain ⟨f1, f2, f3, f4, f5⟩ := loop1_mem htop hkn hst hinv_13 hinv_14 hinv_24
  have := top.isLt
  have hg := load_g hinv_13 hnx hx hl hlen hlane hz
  rv_sym hp stop [154] with [hL] using [hms, hpb]
  all_goals (try rw [idx_eq (pi_lt lane hlane)] at *)
  all_goals (try rw [hg.1, hg.2] at *)
  all_goals first
    | with_reducible exact f4
    | with_reducible exact f5
    | (rw [colsBase_toNat (by omega)]; simp only [BitVec.toNat_ofNat]; omega)
    | (have hz1 : z + 1 < 64 := by rw [dec_ofNat hz, ofNat_inj (by omega) (by omega)] at hc; omega
       first
       | (exfalso; omega)
       | (apply ih lane (z + 1) _ _ (by omega) hz1
          rv_close
          all_goals
            first
            | with_reducible exact f1
            | with_reducible exact f2
            | (rw [← Nat.add_assoc]; exact f3)
            | rw [succ_ofNat2]
            | rw [dec_ofNat hz]
            | rw [step_ptr2]))
    | (have hl1 : lane + 1 < 25 := by rw [ofNat_inj (by omega) (by omega)] at hc; omega
       have hz63 : z = 63 := by rw [dec_ofNat hz, ofNat_inj (by omega) (by omega)] at hc_2; omega
       first
       | (exfalso; omega)
       | (rv_sym hp stop [78] with [hL] using [hms, hpb]
          rw [pi_load hpi f4 hl1, rho_load hrho f4 hl1]
          apply ih (lane + 1) 0 _ _ (by omega) (by omega)
          rv_close
          all_goals
            first
            | with_reducible exact f2
            | rw [succ_ofNat]
            | (rw [lane_ptr]; done)
            | (rw [lane_ptr']; done)
            | rfl
            | (rw [show 64 * (lane + 1) + 0 = 64 * lane + z + 1 by omega]; exact f3)))
    | (have hl24 : lane = 24 := by rw [ofNat_inj (by omega) (by omega)] at hc; omega
       have hz63 : z = 63 := by rw [dec_ofNat hz, ofNat_inj (by omega) (by omega)] at hc_2; omega
       first
       | (exfalso; omega)
       | (obtain ⟨g1, g2, g3, g4⟩ := memset_cols (ws := ws) htop htal f1 f2
            (by rw [show (1600 : Nat) = 64 * lane + z + 1 by omega]; exact f3) hret2_14
            (fun b hb => by
              simp only [Spec.Runtime.CopyOut, Spec.Runtime.DwordsOf, Lprog.updReg_apply, Tactic.rf,
                reduceCtorEq, ite_false] at hb
              rw [alignToDword_self hcal, hcal] at hb
              exact hb)
            (fun k hk => (hret2_17 k (by simpa using hk)).trans (by decide))
          apply hl2
          refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, g1, g2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, g3, g4⟩
          all_goals rv_close
          · exact start_ofs top 18446744073709546424
          · exact start_ofs8 top 18446744073709546424
          · exact start_ofs8 top 18446744073709520824))))

end Rv64mc.Proof.Keccak.LinearTranspose
