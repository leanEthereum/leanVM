module

public import ProverX64V3Clmul.Ntt.Fill.EntryExec
public import ProverX64V3Clmul.Ntt.Fill.Bits
public import ProverX64V3Clmul.Ntt.Fill.RowStep
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# `Stage::fill`'s entry: its values

In the entry's environment (`Run.env0`: region 0 the frame, region 1 `Stage`), under `FillPre`:
`Stage`'s words are its fields, the assertions' branches are not taken (`asserts_eval`), lane `j`'s
padding test is `j < p` (`eval_laneC`), the gathered padding bits are zero iff `p = 0` (`eval_maskS`),
and lane `k`'s base as rustc computes it is `Run.base k` (`eval_baseS`).
-/

namespace ProverX64V3Clmul.Ntt.Fill

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Calib ProverX64V3Clmul.Ntt.StageFill

namespace Run

@[expose] public section

/-- The entry's environment: region 0 the frame, region 1 `Stage`. -/
abbrev env0 (R : Run) : Env := frameEnv R.m0 R.m0 fillStack [(reg R.m0 .rdi, 48)]

end

variable {R : Run}

public section

theorem ofNat_mul64 (a b : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) :=
  (BitVec.ofNat_mul a b).symm

theorem reg_eq (r : Reg64) : reg R.m0 r = BitVec.ofNat 64 (reg R.m0 r).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `a > b` of two values below `2^64`. -/
theorem aboveC_eval [Kraken.Labels] {env : Env} {a b : Sym} {na nb : Nat} (ha : a.eval env = BitVec.ofNat 64 na)
    (hb : b.eval env = BitVec.ofNat 64 nb) (hna : na < 2 ^ 64) (hnb : nb < 2 ^ 64) :
    (aboveC a b).eval env = decide (nb < na) := by
  simp only [aboveC, SBool.eval]
  rw [ha, hb, ult_ofNat hna hnb, eval_eq_ofNat hna hnb]
  by_cases h1 : na < nb
  · simp [h1, show ¬nb < na by omega]
  · by_cases h2 : na = nb
    · simp [h2]
    · simp [h1, h2, show nb < na by omega]

variable (h : R.Pre)
include h

theorem load_msg : R.env0.load 1 0 8 = R.st.msg :=
  KeccakF.load_of_wordAt (by
    show KeccakF.WordAt R.m0.dmem (reg R.m0 .rdi + BitVec.ofNat 64 0) _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact (stageAt h).1)

theorem load_len : R.env0.load 1 8 8 = BitVec.ofNat 64 R.st.len := KeccakF.load_of_wordAt (stageAt h).2.1
theorem load_nl : R.env0.load 1 16 8 = BitVec.ofNat 64 R.st.nLanes := KeccakF.load_of_wordAt (stageAt h).2.2.1
theorem load_ls : R.env0.load 1 24 8 = BitVec.ofNat 64 R.st.logStep :=
  KeccakF.load_of_wordAt (stageAt h).2.2.2.1
theorem load_mr : R.env0.load 1 32 8 = BitVec.ofNat 64 R.st.msgRows :=
  KeccakF.load_of_wordAt (stageAt h).2.2.2.2.1
theorem load_rw : R.env0.load 1 40 8 = BitVec.ofNat 64 R.st.rowWords :=
  KeccakF.load_of_wordAt (stageAt h).2.2.2.2.2.1

theorem lt_fields : R.st.len < 2 ^ 64 ∧ R.st.nLanes < 2 ^ 64 ∧ R.st.msgRows < 2 ^ 64 :=
  ⟨(stageAt h).2.2.2.2.2.2.1, (stageAt h).2.2.2.2.2.2.2.1, (stageAt h).2.2.2.2.2.2.2.2.2.1⟩

variable [Kraken.Labels]

omit h in
theorem eval_rows : rowsS.eval R.env0 = BitVec.ofNat 64 R.rows := by
  simp only [rowsS, Sym.eval, BinOp.apply, low_W64, ext_W64, Lin.shiftCount_lit (by decide : 6 < 64)]
  apply BitVec.eq_of_toNat_eq
  show (R.env0.regs .rdx >>> 6).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
  · rfl
  · have := (reg R.m0 .rdx).isLt
    show (reg R.m0 .rdx).toNat / 2 ^ 6 < 2 ^ 64
    omega

omit h in
theorem eval_octS {j : Nat} (hj : j < 8) : (octS j).eval R.env0 = BitVec.ofNat 64 (8 * R.oct + j) := by
  have hm : BinOp.apply .mul .W64 (R.env0.regs .r8) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * R.oct) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show R.env0.regs .r8 = reg R.m0 .r8 from rfl, reg_eq, ofNat_mul64, Nat.mul_comm]
    rfl
  unfold octS
  split
  · subst j
    exact hm
  · simp only [Sym.eval]
    rw [hm]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]

theorem eval_padS : padS.eval R.env0 = BitVec.ofNat 64 R.pad := by
  simp only [padS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [load_rw h, load_nl h]
  have := (args h).2.2.1
  rw [show R.st.rowWords = R.pad + R.st.nLanes by unfold pad; omega, BitVec.ofNat_add, BitVec.add_sub_cancel]

/-- **Lane `j`'s padding test** is `j < p`. -/
theorem eval_laneC {j : Nat} (hj : j < 8) : (laneC j).eval R.env0 = decide (j < R.p) := by
  have ho := oct_lt h
  have hpad : R.pad < 2 ^ 64 := by have := rowWords_lt h; unfold pad; omega
  simp only [laneC, SBool.eval]
  rw [eval_octS hj, eval_padS h, ult_ofNat (by omega) hpad]
  exact decide_eq_decide.mpr (lt_p_iff hj).symm

omit [Kraken.Labels] in
/-- The stage is whole rows below `2^60` words: rustc's mask of its length keeps it. -/
theorem mask_len : BitVec.ofNat 64 1152921504606846912 &&& reg R.m0 .rdx = reg R.m0 .rdx := by
  have hl := len_eq h
  have hlt := len_lt h
  rw [reg_eq .rdx]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide),
    Nat.mod_eq_of_lt (reg R.m0 .rdx).isLt]
  show 1152921504606846912 &&& R.len = R.len
  rw [hl, show (1152921504606846912 : Nat) = (2 ^ 54 - 1) <<< 6 from rfl,
    show 64 * R.rows = R.rows <<< 6 by rw [Nat.shiftLeft_eq]; omega, ← Nat.shiftLeft_and_distrib,
    Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

/-- **The assertions hold**: no branch to a panic is taken. -/
theorem asserts_eval (hr : 0 < R.rows) : ∀ q ∈ asserts, q.1.eval R.env0 = q.2 := by
  obtain ⟨_, ho, hn, hls, ht, hm⟩ := args h
  obtain ⟨hlen, hnl, hmr⟩ := lt_fields h
  have hrw := rowWords_lt h
  have hrows := rows_lt (R := R)
  have hmsg := msg_noWrap h
  have ht : R.t0 + (R.rows - 1) * 2 ^ R.st.logStep + 8 ≤ R.st.msgRows := ht hr
  simp only [asserts, List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl)
  · simp only [SBool.eval, Sym.eval]
    rw [eval_rows, eval_eq_ofNat hrows (by decide)]
    simp only [decide_eq_false_iff_not]
    omega
  · simp only [SBool.eval, Sym.eval]
    rw [show BinOp.apply .and .W64 (BitVec.ofNat 64 1152921504606846912) (R.env0.regs .rdx) = R.env0.regs .rdx by
      simp only [BinOp.apply, low_W64, ext_W64]; exact mask_len h]
    simp [CmpOp.apply]
  · simp only [SBool.eval, Sym.eval]
    rw [load_rw h, load_nl h, ult_ofNat hrw hnl]
    simp only [decide_eq_false_iff_not]
    omega
  · rw [aboveC_eval (na := 8 * R.oct + 8) (nb := R.st.rowWords) ?_ (show (Sym.load 1 40 8).eval R.env0 = _ from load_rw h) (by omega) hrw]
    · exact decide_eq_false (by omega)
    · simp only [Sym.eval]
      rw [eval_octS (by decide : 0 < 8)]
      simp only [BinOp.apply, low_W64, ext_W64, Nat.add_zero, ← BitVec.ofNat_add]
  · have hnm : R.st.nLanes * R.st.msgRows < 2 ^ 64 := by omega
    rw [aboveC_eval (na := R.st.nLanes * R.st.msgRows) (nb := R.st.len) ?_ (show (Sym.load 1 8 8).eval R.env0 = _ from load_len h) hnm hlen]
    · exact decide_eq_false (by omega)
    · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [load_nl h, load_mr h, ofNat_mul64]
  · rw [aboveC_eval (na := 8 + (R.t0 + (R.rows - 1) * 2 ^ R.st.logStep)) (nb := R.st.msgRows) ?_ (show (Sym.load 1 32 8).eval R.env0 = _ from load_mr h)
      (by omega) hmr]
    · exact decide_eq_false (by omega)
    · simp only [Sym.eval]
      rw [eval_rows, load_ls h]
      have hand : BinOp.apply .and .W32 (BitVec.ofNat 64 R.st.logStep) (BitVec.ofNat 64 63) =
          BitVec.ofNat 64 R.st.logStep := by
        apply BitVec.eq_of_toNat_eq
        simp only [BinOp.apply, toNat_ext, BitVec.toNat_and, toNat_low, BitVec.toNat_ofNat]
        rw [show Width.W32.bits = 32 from rfl, Nat.mod_eq_of_lt (by omega : R.st.logStep < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : R.st.logStep < 2 ^ 32), show (63 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 6 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : R.st.logStep < 2 ^ 6)]
      have hsub : BinOp.apply .add .W64 (BitVec.ofNat 64 R.rows) (BitVec.ofNat 64 18446744073709551615) =
          BitVec.ofNat 64 (R.rows - 1) := by
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [show R.rows = (R.rows - 1) + 1 by omega, BitVec.ofNat_add, Nat.add_sub_cancel, BitVec.add_assoc,
          ← BitVec.ofNat_add]
        rw [show BitVec.ofNat 64 (1 + 18446744073709551615) = 0#64 from rfl, BitVec.add_zero]
      rw [hand, hsub]
      simp only [BinOp.apply, low_W64, ext_W64, Lin.shiftCount_lit hls]
      rw [show R.env0.regs .rcx = BitVec.ofNat 64 R.t0 from reg_eq .rcx]
      rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 R.st.logStep = BitVec.ofNat 64 (2 ^ R.st.logStep) by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_twoPow]]
      rw [ofNat_mul64, ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_comm 8]

/-- **The gathered padding bits are zero** iff no lane of the octet is padding. -/
theorem eval_maskS (h7 : R.p < 8) : maskS.eval R.env0 = decide (R.p = 0) := by
  have hl : ∀ j < 8, (laneC j).eval R.env0 = decide (j < R.p) := fun j hj ↦ eval_laneC h hj
  simp only [maskS, bitA, bitI, SBool.eval, Sym.eval, CmpOp.apply, hl 0 (by decide), hl 1 (by decide),
    hl 2 (by decide), hl 3 (by decide), hl 4 (by decide), hl 5 (by decide), hl 6 (by decide)]
  simp (disch := decide) only [low8_merge, low8_or, low8_add, low8_shl, low8_trunc32, low8_zext, low8_bit]
  generalize R.p = q at h7 ⊢
  interval_cases q <;> decide

omit h in
/-- Lane `k`'s offset from `row_words` as rustc computes it, times 8, is `-(8 octet + k + 1)`'s. -/
theorem eval_laneOff {k : Nat} (hk : k < 8) :
    (laneOff k).eval R.env0 * BitVec.ofNat 64 8 =
      -BitVec.ofNat 64 (8 * R.oct + k + 1) * BitVec.ofNat 64 8 := by
  have hx : R.env0.regs .r8 = BitVec.ofNat 64 R.oct := reg_eq .r8
  have hy : (octS 0).eval R.env0 = R.env0.regs .r8 * BitVec.ofNat 64 8 := by
    simp only [octS, ↓reduceIte, Sym.eval, BinOp.apply, low_W64, ext_W64]
  have h8 : BitVec.ofNat 64 (8 * R.oct + k + 1) = R.env0.regs .r8 * BitVec.ofNat 64 8 + BitVec.ofNat 64 (k + 1) := by
    rw [hx, ofNat_mul64, Nat.mul_comm R.oct, Nat.add_assoc, BitVec.ofNat_add]
  have hn : ∀ v : BitVec 64, UnOp.apply .not .W64 v = -v - 1 := fun v ↦ by
    simp only [UnOp.apply, low_W64, ext_W64]
    exact not_eq_neg_sub v
  rw [h8]
  match k, hk with
  | 0, _ =>
    simp only [laneOff, Sym.eval]
    rw [hy, hn, show BitVec.ofNat 64 (0 + 1) = 1 from rfl]
    ring
  | 7, _ =>
    simp only [laneOff, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [hn, show BitVec.ofNat 64 (7 + 1) = BitVec.ofNat 64 8 from rfl]
    ring
  | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
    simp only [laneOff, Sym.eval]
    rw [hy]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact xor_lane _ (by decide)

/-- **Lane `k`'s base**, as rustc computes it. -/
theorem eval_baseS {k : Nat} (hk : k < 8) : (baseS k).eval R.env0 = R.base k := by
  have ho := (args h).2.1
  have e : BitVec.ofNat 64 R.st.rowWords =
      BitVec.ofNat 64 (R.st.rowWords - 1 - (8 * R.oct + k)) + BitVec.ofNat 64 (8 * R.oct + k + 1) := by
    rw [← BitVec.ofNat_add]
    congr 1
    omega
  have hoff : (BitVec.ofNat 64 R.st.rowWords + (laneOff k).eval R.env0) * BitVec.ofNat 64 8 =
      BitVec.ofNat 64 (R.st.rowWords - 1 - (8 * R.oct + k)) * BitVec.ofNat 64 8 := by
    rw [e, BitVec.add_assoc, BitVec.add_mul, BitVec.add_mul, eval_laneOff hk]
    ring
  have hR : BitVec.ofNat 64 (8 * ((R.st.rowWords - 1 - (8 * R.oct + k)) * R.st.msgRows + R.t0)) =
      BitVec.ofNat 64 (R.st.rowWords - 1 - (8 * R.oct + k)) * BitVec.ofNat 64 8 * BitVec.ofNat 64 R.st.msgRows +
        BitVec.ofNat 64 R.t0 * BitVec.ofNat 64 8 := by
    rw [BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.ofNat_mul]
    ring
  simp only [baseS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [load_msg h, load_rw h, load_mr h, show R.env0.regs .rcx = BitVec.ofNat 64 R.t0 from reg_eq .rcx]
  unfold base w0
  rw [hR, ← hoff]
  ring

/-- Lane `k`'s base, zero for a padding lane. -/
theorem eval_cbaseS {k : Nat} (hk : k < 8) :
    (cbaseS k).eval R.env0 = if k < R.p then 0#64 else R.base k := by
  simp only [cbaseS, Sym.eval, eval_laneC h hk, eval_baseS h hk, decide_eq_true_eq]

/-- `log_step` as the loops read it, `& 63`. -/
theorem eval_logStepS : (Sym.bin .and .W32 (.load 1 24 8) (.lit 63)).eval R.env0 = BitVec.ofNat 64 R.st.logStep := by
  have hls := logStep_lt h
  simp only [Sym.eval]
  rw [load_ls h]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, toNat_ext, BitVec.toNat_and, toNat_low, BitVec.toNat_ofNat]
  rw [show Width.W32.bits = 32 from rfl, Nat.mod_eq_of_lt (by omega : R.st.logStep < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : R.st.logStep < 2 ^ 32), show (63 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : R.st.logStep < 2 ^ 6)]

end

end Run

end ProverX64V3Clmul.Ntt.Fill
