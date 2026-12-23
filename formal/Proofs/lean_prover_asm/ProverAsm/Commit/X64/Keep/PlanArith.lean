module

public import ProverAsm.Commit.X64.Absorb.Div
public import Bridge.ProverAsm.Statement.Commit.X64
import all Init.Data.Nat.Power2.Basic

/-!
# `commit_keeping`'s plan: the values the walks leave, and their arithmetic

From `cQ` to `cP` the inlined `encode_lane_major` computes `Plan::new(N, row_words, log_inv_rate)` and
`rebuilds_from_lanes` (`Statement/Commit/Spec.lean`: `planFit`, `planParLog`, `planDeepStart`,
`RebuildsFromLanes`). The symbolic values the walks leave are named here (`deep18S` to `r15S`), and each is
evaluated to its number when every input is below `2^64` and the results do not wrap:

* `bsr max(2^k / row_words, 2)` is `planFit 2^k row_words` (`bsr_nat`);
* `tzcnt n_rows` is `log_n - 6` (`ctz_pow`);
* `TOPOLOGY`'s `next_power_of_two(perf + eff)` (`npoS`, `lzcnt`, `shrx`) is `Nat.nextPowerOfTwo`, or `0` past
  `2^63` (`npo_eval`), and its `tzcnt`, capped at `N - 8`, is `planParLog` (`par_eval`);
* the by-halves flag (`r15S`) is `1` exactly when one gathered pass from the lanes covers the layers before the
  deep pass with three to spare (`r15_eval`), which is `RebuildsFromLanes` (`r15_rebuilds`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Statement.Commit

set_option Elab.async false

@[expose] public section

/-! ## The symbolic values -/

/-- `max(2^18 / row_words, 2)` (`cmp $3; cmovb`), the quotient ghost 40. -/
def q40S : Sym := .ite (.cmp .ult .W64 (.var 40) (.lit 3)) (.lit 2) (.var 40)

/-- `planFit 2^18 row_words`: `bsr` of it, R12 (`n_lanes - 1`, ghost 30) kept on a zero source. -/
def deep18S : Sym := .ite (.cmp .eq .W64 q40S (.lit 0)) (.var 30) (.un .bsr .W64 q40S)

/-- `max(2^17 / row_words, 2)` (`cmp $3; cmovae`), the quotient ghost 42. -/
def q42S : Sym := .ite (.not (.cmp .ult .W64 (.var 42) (.lit 3))) (.var 42) (.lit 2)

/-- `planFit 2^17 row_words`, the deep pass's layers when the `2^18` budget does not hold them all. -/
def deep17S : Sym := .ite (.cmp .eq .W64 q42S (.lit 0)) deep18S (.un .bsr .W64 q42S)

/-- `log_n - 6`, `tzcnt n_rows` (ghost 34). -/
def logRowsS : Sym := .un .ctz .W64 (.var 34)

/-- The codeword's log `N`, `log_n - 6 + log_inv_rate`. -/
def codeLogS : Sym := .bin .add .W64 logRowsS (.var 22)

/-- The first deep layer's condition: `log_n - 6 ≤ planFit 2^18 row_words` (`cmp; jbe`). -/
def fits18B : SBool := .or (.cmp .ult .W64 logRowsS deep18S) (.cmp .eq .W64 logRowsS deep18S)

/-- `TOPOLOGY`'s thread count `perf + eff`, both orders the code adds them in. -/
def topoT : Sym := .bin .add .W64 (.load 1 0 8) (.load 1 8 8)
def topoT' : Sym := .bin .add .W64 (.load 1 8 8) (.load 1 0 8)

/-- `num_threads().next_power_of_two()`: `1` below `2`, else `(!0 >> lzcnt(T - 1)) + 1`. -/
def npoS : Sym :=
  .ite (.not (.cmp .ult .W64 topoT (.lit 2)))
    (.bin .add .W64 (.bin .shr .W64 (.lit 18446744073709551615) (.un .clz .W64 (.bin .sub .W64 topoT' (.lit 1))))
      (.lit 1))
    (.lit 1)

/-- `N - 8`. -/
def n8S : Sym := .bin .add .W64 (.var 37) (.lit 18446744073709551608)

/-- `planParLog T N` from `2^12` rows on: `min(tzcnt npo, N - 8)` (`cmovb`). -/
def parS : Sym := .ite (.cmp .ult .W64 n8S (.un .ctz .W64 npoS)) n8S (.un .ctz .W64 npoS)

/-- `N ∸ deep` (`subq %r12, %r14; cmovae`). -/
def dS : Sym := .ite (.not (.cmp .ult .W64 (.var 37) (.var 36))) (.bin .sub .W64 (.var 37) (.var 36)) (.lit 0)

/-- `max(a, N ∸ deep)` (`cmova`), `a` the parallel log: the deep pass's first layer before `start`'s floor. -/
def xS (a : Sym) : Sym := .ite (.and (.not (.cmp .ult .W64 a dS)) (.not (.cmp .eq .W64 a dS))) a dS

/-- The plan's `deep_start ≤ start` (`subq 136(%rsp), %rcx; jbe`). -/
def noGatherB (a : Sym) : SBool := .or (.cmp .ult .W64 (xS a) (.var 22)) (.cmp .eq .W64 (xS a) (.var 22))

/-- `deep_start - start`. -/
def yS (a : Sym) : Sym := .bin .sub .W64 (xS a) (.var 22)

/-- `max(2^17 / row_words, 2)`, the quotient ghost 40. -/
def m40S : Sym := .ite (.not (.cmp .ult .W64 (.var 40) (.lit 3))) (.var 40) (.lit 2)

/-- `max_g`, `planFit 2^17 row_words`. -/
def gS : Sym := .ite (.cmp .eq .W64 m40S (.lit 0)) (.var 40) (.un .bsr .W64 m40S)

/-- `min(deep_start - start, max_g)`, the first gathered pass's layers. -/
def mS (a : Sym) : Sym := .ite (.cmp .ult .W64 gS (yS a)) gS (yS a)

/-- `single_gathered_pass`, `deep_start - start ≤ max_g` (`setbe`), in a byte. -/
def b1S (a : Sym) : Sym :=
  .bin .merge .W8 (.lit 0)
    (.ite (.or (.cmp .ult .W64 (yS a) gS) (.cmp .eq .W64 (yS a) gS)) (.lit 1) (.lit 0))

/-- The by-halves flag: `single_gathered_pass` and three layers past the first pass (`setae`, `andb`). -/
def r15S (a : Sym) : Sym :=
  .bin .merge .W8 (b1S a)
    (.bin .and .W8 (b1S a)
      (.bin .merge .W8 (mS a) (.ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.var 35) (mS a)) (.lit 3))) (.lit 1)
        (.lit 0))))

/-! ## 64-bit operations on small values -/

theorem ult_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem eq_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  rw [ProverAsm.Commit.X64.Absorb.eq_apply, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]

theorem sub_nat {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.ofNat_sub_ofNat_of_le _ _ (Nat.lt_of_le_of_lt hba ha) hba]

theorem add_nat (a b : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]

/-- `N + (2^64 - 8)`, from `N ≥ 8`, is `N - 8`. -/
theorem sub8_nat {n : Nat} (h : 8 ≤ n) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 18446744073709551608) =
      BitVec.ofNat 64 (n - 8) := by
  rw [add_nat]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  rw [show n + 18446744073709551608 = n - 8 + 2 ^ 64 by omega, Nat.add_mod_right]

/-- A nonzero value's leading zeros, from its log. -/
theorem clz_toNat {x : BitVec 64} (h0 : x ≠ 0#64) : x.clz.toNat = 63 - Nat.log2 x.toNat := by
  have hc : x.clz.toNat < 64 := BitVec.lt_def.mp (BitVec.clz_lt_iff_ne_zero.mpr h0)
  have h1 := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide) h0
  have h2 := BitVec.toNat_lt_two_pow_sub_clz (x := x)
  have hx : x.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
  have hl : Nat.log2 x.toNat = 63 - x.clz.toNat :=
    (Nat.log2_eq_iff hx).mpr ⟨h1, by rw [show 63 - x.clz.toNat + 1 = 64 - x.clz.toNat by omega]; exact h2⟩
  omega

/-- `bsr` of a nonzero value is its log. -/
theorem bsr_nat {a : Nat} (h0 : 0 < a) (ha : a < 2 ^ 64) :
    UnOp.apply .bsr .W64 (BitVec.ofNat 64 a) = BitVec.ofNat 64 (Nat.log2 a) := by
  have hne : BitVec.ofNat 64 a ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at this
    simp at this
    omega
  have hc := clz_toNat hne
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at hc
  have hl : Nat.log2 a < 64 := (Nat.log2_lt (by omega)).mpr ha
  simp only [UnOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, hc]
  simp only [Width.bits, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : Nat.log2 a < 2 ^ 64),
    show 2 ^ 64 - (63 - Nat.log2 a) + (64 - 1) % 2 ^ 64 = Nat.log2 a + 2 ^ 64 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

/-- `tzcnt 2^j` is `j`. -/
theorem ctz_pow {j : Nat} (hj : j < 64) :
    UnOp.apply .ctz .W64 (BitVec.ofNat 64 (2 ^ j)) = BitVec.ofNat 64 j := by
  have hx : BitVec.ofNat 64 (2 ^ j) = BitVec.twoPow 64 j := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_twoPow, BitVec.toNat_ofNat]
  have hne : BitVec.twoPow 64 j ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_twoPow, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hj)] at this
    exact Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos j) this
  have hb := BitVec.getLsbD_true_ctz_of_ne_zero hne
  rw [BitVec.getLsbD_twoPow] at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  simp only [UnOp.apply, low_W64, ext_W64, hx]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 64 from Nat.lt_trans hj (by decide))]
  exact hb.2.symm

/-- `!0 >> (63 - j)` is `2^(j + 1) - 1`. -/
theorem ones_shr {j : Nat} (hj : j < 64) :
    (18446744073709551615 : Nat) >>> (63 - j) = 2 ^ (j + 1) - 1 := by
  rw [Nat.shiftRight_eq_div_pow]
  have hp : 2 ^ 64 = 2 ^ (63 - j) * 2 ^ (j + 1) := by rw [← Nat.pow_add]; congr 1; omega
  have ha : 0 < 2 ^ (63 - j) := Nat.two_pow_pos _
  have hb : 0 < 2 ^ (j + 1) := Nat.two_pow_pos _
  rw [show (18446744073709551615 : Nat) = 2 ^ 64 - 1 from rfl, hp]
  generalize 2 ^ (63 - j) = A at *
  generalize 2 ^ (j + 1) = B at *
  apply Nat.div_eq_of_lt_le
  · rw [Nat.sub_one_mul, Nat.mul_comm B A]
    omega
  · rw [Nat.sub_add_cancel hb, Nat.mul_comm B A]
    omega

/-- `Nat.nextPowerOfTwo` from `2` on: `2^(log2 (n - 1) + 1)`. -/
theorem npo_log {n : Nat} (h : 2 ≤ n) : n.nextPowerOfTwo = 2 ^ (Nat.log2 (n - 1) + 1) := by
  have hn : n - 1 ≠ 0 := by omega
  have hlt := Nat.lt_log2_self (n := n - 1)
  rw [Nat.nextPowerOfTwo_eq_iff]
  refine ⟨by omega, ⟨_, rfl⟩, fun k hk hpk => ?_⟩
  obtain ⟨i, rfl⟩ := hpk
  have hle := Nat.log2_self_le hn
  rw [Nat.pow_le_pow_iff_right (by decide)]
  rcases Nat.lt_or_ge i (Nat.log2 (n - 1) + 1) with hi | hi
  · have : 2 ^ i ≤ 2 ^ Nat.log2 (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · exact hi

/-- **`TOPOLOGY`'s thread count rounded up to a power of two**, as the code computes it: `T.nextPowerOfTwo`, or
`0` when that is `2^64`. -/
theorem npo_eval [Kraken.Labels] {env : Env} {perf eff : Nat} (h0 : env.load 1 0 8 = BitVec.ofNat 64 perf)
    (h8 : env.load 1 8 8 = BitVec.ofNat 64 eff) (h1 : 1 ≤ perf + eff) (hT : perf + eff < 2 ^ 64) :
    npoS.eval env = BitVec.ofNat 64 (perf + eff).nextPowerOfTwo := by
  have hT2 : ∀ a b : Nat, a + b = perf + eff → (BitVec.ofNat 64 a + BitVec.ofNat 64 b) =
      BitVec.ofNat 64 (perf + eff) := fun a b h => by rw [← BitVec.ofNat_add, h]
  simp only [npoS, topoT, topoT', Sym.eval, SBool.eval, h0, h8, add_nat, Nat.add_comm eff perf]
  rw [ult_nat hT (by decide)]
  by_cases h2 : perf + eff < 2
  · have : perf + eff = 1 := by omega
    rw [this, Nat.nextPowerOfTwo_eq_self Nat.isPowerOfTwo_one]
    simp
  · simp only [h2, decide_false, Bool.not_false, ite_true]
    rw [sub_nat (by omega) hT]
    have hne : BitVec.ofNat 64 (perf + eff - 1) ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp at this
      omega
    have hc := clz_toNat hne
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc
    have hl : Nat.log2 (perf + eff - 1) < 64 := (Nat.log2_lt (by omega)).mpr (by omega)
    have hcl : (UnOp.apply .clz .W64 (BitVec.ofNat 64 (perf + eff - 1))) =
        BitVec.ofNat 64 (63 - Nat.log2 (perf + eff - 1)) := by
      simp only [UnOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      rw [hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 63 - Nat.log2 (perf + eff - 1) < 2 ^ 64 by omega)]
    have hs := ProverAsm.Commit.X64.Absorb.shr_apply_toNat (BitVec.ofNat 64 18446744073709551615)
      (c := 63 - Nat.log2 (perf + eff - 1)) (by omega)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : (18446744073709551615 : Nat) < 2 ^ 64), ones_shr hl] at hs
    have hp : 2 ^ (Nat.log2 (perf + eff - 1) + 1) - 1 < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [hcl, npo_log (by omega),
      show BinOp.apply .shr .W64 (BitVec.ofNat 64 18446744073709551615)
          (BitVec.ofNat 64 (63 - Nat.log2 (perf + eff - 1))) =
        BitVec.ofNat 64 (2 ^ (Nat.log2 (perf + eff - 1) + 1) - 1) from
        BitVec.eq_of_toNat_eq (by rw [hs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp]),
      add_nat, Nat.sub_add_cancel (Nat.two_pow_pos _)]

/-- The low byte of a byte write is the byte written. -/
theorem low8_merge (x y : BitVec 64) : low .W8 (x.replaceLow (low .W8 y)) = low .W8 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Width.bits] at hi
  have e : ∀ n (a : BitVec n) (b : BitVec 8), a.append b = a ++ b := fun _ _ _ => rfl
  simp only [low, BitVec.replaceLow, Width.bits, BitVec.getLsbD_setWidth, e,
    BitVec.getLsbD_append]
  simp [hi, show i < 64 by omega] <;> intros <;> omega

/-- A 32-bit division of values below `2^32`. -/
theorem udiv32_nat {n w : Nat} (hn : n < 2 ^ 32) (hw : w < 2 ^ 32) :
    udivW .W32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 w) = BitVec.ofNat 64 (n / w) ∧
      umodW .W32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 w) = BitVec.ofNat 64 (n % w) := by
  have := ProverAsm.Commit.X64.Absorb.div32_apply n w hn hw
  rwa [ProverAsm.Commit.X64.Absorb.trunc32_apply hn] at this

theorem lt64 {n : Nat} (h : n < 64) : n < 2 ^ 64 := Nat.lt_trans h (by decide)

/-- `planParLog` as the code computes it from `2^12` rows on, the thread count rounded up below `2^64`. -/
theorem par_eval [Kraken.Labels] {env : Env} {perf eff N : Nat} (h0 : env.load 1 0 8 = BitVec.ofNat 64 perf)
    (h8 : env.load 1 8 8 = BitVec.ofNat 64 eff) (h1 : 1 ≤ perf + eff) (hT : perf + eff < 2 ^ 64)
    (h37 : env.vars 37 = BitVec.ofNat 64 N) (h12 : 12 ≤ N) (hN : N < 64) (hnz : npoS.eval env ≠ 0#64) :
    parS.eval env = BitVec.ofNat 64 (planParLog (perf + eff) N) := by
  have hn := npo_eval h0 h8 h1 hT
  obtain ⟨q, hq⟩ := Nat.isPowerOfTwo_nextPowerOfTwo (perf + eff)
  rw [hq] at hn
  have hq64 : q < 64 := by
    refine Nat.lt_of_not_le fun hge => hnz ?_
    rw [hn]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.zero_mod]
    exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hge)
  have hpar : planParLog (perf + eff) N = min q (N - 8) := by
    simp only [planParLog, h12, ite_true, hq, Nat.log2_two_pow]
  simp only [parS, n8S, Sym.eval, SBool.eval, h37, hn]
  rw [sub8_nat (by omega), ctz_pow hq64, ult_nat (lt64 (by omega)) (lt64 hq64), hpar]
  by_cases h : N - 8 < q
  · simp only [h, decide_true, ite_true]
    congr 1
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    congr 1
    omega

/-- `planFit` of a budget that holds at least two rows. -/
theorem planFit_eq {w rw : Nat} (h : 2 ≤ w / rw) : planFit w rw = Nat.log2 (w / rw) := by
  unfold planFit
  rw [Nat.max_eq_left h]

/-- **`planFit 2^18 row_words`**, the quotient `2^18 / row_words` ghost 40. -/
theorem deep18_eval [Kraken.Labels] {env : Env} {rw : Nat} (h40 : env.vars 40 = BitVec.ofNat 64 (262144 / rw))
    (h1 : 1 ≤ rw) (h64 : rw ≤ 64) : deep18S.eval env = BitVec.ofNat 64 (planFit (2 ^ 18) rw) := by
  have hq : 4096 ≤ 262144 / rw := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hlt : 262144 / rw < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  have hq40 : q40S.eval env = BitVec.ofNat 64 (262144 / rw) := by
    simp only [q40S, Sym.eval, SBool.eval, h40]
    rw [ult_nat hlt (by decide)]
    simp only [show ¬ 262144 / rw < 3 by omega, decide_false, Bool.false_eq_true, ite_false]
  simp only [deep18S, Sym.eval, SBool.eval]
  simp only [hq40, eq_nat hlt (show (0 : Nat) < 2 ^ 64 by decide),
    show ¬ 262144 / rw = 0 by omega, decide_false, Bool.false_eq_true, ite_false]
  rw [bsr_nat (by omega) hlt, planFit_eq (show 2 ≤ 2 ^ 18 / rw by
    rw [show (2 : Nat) ^ 18 = 262144 from rfl]; omega)]

/-- **`planFit 2^17 row_words`**, the quotient `2^17 / row_words` ghost 42, past the `2^18` budget. -/
theorem deep17_eval [Kraken.Labels] {env : Env} {rw : Nat} (h42 : env.vars 42 = BitVec.ofNat 64 (131072 / rw))
    (h1 : 1 ≤ rw) (h64 : rw ≤ 64) : deep17S.eval env = BitVec.ofNat 64 (planFit (2 ^ 17) rw) := by
  have hq : 2048 ≤ 131072 / rw := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hlt : 131072 / rw < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  have hq42 : q42S.eval env = BitVec.ofNat 64 (131072 / rw) := by
    simp only [q42S, Sym.eval, SBool.eval, h42]
    rw [ult_nat hlt (by decide)]
    simp only [show ¬ 131072 / rw < 3 by omega, decide_false, Bool.not_false, ite_true]
  simp only [deep17S, Sym.eval, SBool.eval]
  simp only [hq42, eq_nat hlt (show (0 : Nat) < 2 ^ 64 by decide),
    show ¬ 131072 / rw = 0 by omega, decide_false, Bool.false_eq_true, ite_false]
  rw [bsr_nat (by omega) hlt, planFit_eq (show 2 ≤ 2 ^ 17 / rw by
    rw [show (2 : Nat) ^ 17 = 131072 from rfl]; omega)]

/-- **`max_g`**, `planFit 2^17 row_words`, the quotient `2^17 / row_words` ghost 40. -/
theorem g_eval [Kraken.Labels] {env : Env} {rw : Nat} (h40 : env.vars 40 = BitVec.ofNat 64 (131072 / rw))
    (h1 : 1 ≤ rw) (h64 : rw ≤ 64) : gS.eval env = BitVec.ofNat 64 (planFit (2 ^ 17) rw) := by
  have hq : 2048 ≤ 131072 / rw := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hlt : 131072 / rw < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  have hm : m40S.eval env = BitVec.ofNat 64 (131072 / rw) := by
    simp only [m40S, Sym.eval, SBool.eval, h40]
    rw [ult_nat hlt (by decide)]
    simp only [show ¬ 131072 / rw < 3 by omega, decide_false, Bool.not_false, ite_true]
  simp only [gS, Sym.eval, SBool.eval]
  simp only [hm, eq_nat hlt (show (0 : Nat) < 2 ^ 64 by decide),
    show ¬ 131072 / rw = 0 by omega, decide_false, Bool.false_eq_true, ite_false]
  rw [bsr_nat (by omega) hlt, planFit_eq (show 2 ≤ 2 ^ 17 / rw by
    rw [show (2 : Nat) ^ 17 = 131072 from rfl]; omega)]

/-- `planFit` of a budget of at most `2^18` words is below `19`. -/
theorem planFit_lt {w rw : Nat} (hw : w ≤ 2 ^ 18) : planFit w rw < 19 := by
  unfold planFit
  have : max (w / rw) 2 < 2 ^ 19 :=
    Nat.max_lt.mpr ⟨Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega), by decide⟩
  exact (Nat.log2_lt (by omega)).mpr this

/-- `log_n - 6`, `tzcnt` of `n_rows` (ghost 34). -/
theorem logRows_eval [Kraken.Labels] {env : Env} {L : Nat} (h34 : env.vars 34 = BitVec.ofNat 64 (2 ^ L))
    (hL : L < 64) : logRowsS.eval env = BitVec.ofNat 64 L := by
  simp only [logRowsS, Sym.eval, h34]
  exact ctz_pow hL

/-- The codeword's log, `log_n - 6 + log_inv_rate`. -/
theorem codeLog_eval [Kraken.Labels] {env : Env} {L ρ : Nat} (h34 : env.vars 34 = BitVec.ofNat 64 (2 ^ L))
    (h22 : env.vars 22 = BitVec.ofNat 64 ρ) (hL : L < 64) : codeLogS.eval env = BitVec.ofNat 64 (L + ρ) := by
  simp only [codeLogS, Sym.eval]
  rw [logRows_eval h34 hL, h22, add_nat]

/-- The `2^18` budget's test, `log_n - 6 ≤ planFit 2^18 row_words`. -/
theorem fits18_eval [Kraken.Labels] {env : Env} {L rw : Nat} (h34 : env.vars 34 = BitVec.ofNat 64 (2 ^ L))
    (h40 : env.vars 40 = BitVec.ofNat 64 (262144 / rw)) (hL : L < 64) (h1 : 1 ≤ rw) (h64 : rw ≤ 64) :
    fits18B.eval env = decide (L ≤ planFit (2 ^ 18) rw) := by
  have hf := planFit_lt (w := 2 ^ 18) (rw := rw) (Nat.le_refl _)
  simp only [fits18B, SBool.eval]
  rw [logRows_eval h34 hL, deep18_eval h40 h1 h64, ult_nat (lt64 hL) (lt64 (by omega)),
    eq_nat (lt64 hL) (lt64 (by omega))]
  by_cases h : L ≤ planFit (2 ^ 18) rw
  · by_cases h' : L < planFit (2 ^ 18) rw
    · simp [h, h']
    · simp [show L = planFit (2 ^ 18) rw by omega]
  · simp [h, show ¬ L < planFit (2 ^ 18) rw by omega, show ¬ L = planFit (2 ^ 18) rw by omega]

section
variable [Kraken.Labels] {env : Env} {N deep ρ p : Nat}

/-- `N ∸ deep`. -/
theorem d_eval (h37 : env.vars 37 = BitVec.ofNat 64 N) (h36 : env.vars 36 = BitVec.ofNat 64 deep) (hN : N < 64)
    (hd : deep < 64) : dS.eval env = BitVec.ofNat 64 (N - deep) := by
  simp only [dS, Sym.eval, SBool.eval, h37, h36]
  rw [ult_nat (lt64 hN) (lt64 hd)]
  by_cases h : N < deep
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [show N - deep = 0 by omega]
  · simp only [h, decide_false, Bool.not_false, ite_true]
    exact sub_nat (by omega) (lt64 hN)

/-- `max(a, N ∸ deep)`. -/
theorem x_eval {a : Sym} (ha : a.eval env = BitVec.ofNat 64 p) (hp : p < 64)
    (h37 : env.vars 37 = BitVec.ofNat 64 N) (h36 : env.vars 36 = BitVec.ofNat 64 deep) (hN : N < 64)
    (hd : deep < 64) : (xS a).eval env = BitVec.ofNat 64 (max p (N - deep)) := by
  simp only [xS, Sym.eval, SBool.eval, ha, d_eval h37 h36 hN hd,
    ult_nat (lt64 hp) (lt64 (by omega) : N - deep < 2 ^ 64),
    eq_nat (lt64 hp) (lt64 (by omega) : N - deep < 2 ^ 64)]
  by_cases h : N - deep < p
  · simp [show ¬ p < N - deep by omega, show ¬ p = N - deep by omega, Nat.max_eq_left (Nat.le_of_lt h)]
  · by_cases h' : p = N - deep
    · simp [h']
    · simp [show p < N - deep by omega, h', Nat.max_eq_right (by omega : p ≤ N - deep)]

/-- `deep_start ≤ start`. -/
theorem noGather_eval {a : Sym} (ha : a.eval env = BitVec.ofNat 64 p) (hp : p < 64)
    (h37 : env.vars 37 = BitVec.ofNat 64 N) (h36 : env.vars 36 = BitVec.ofNat 64 deep)
    (h22 : env.vars 22 = BitVec.ofNat 64 ρ) (hN : N < 64) (hd : deep < 64) (hρ : ρ < 64) :
    (noGatherB a).eval env = decide (max p (N - deep) ≤ ρ) := by
  simp only [noGatherB, SBool.eval]
  rw [x_eval ha hp h37 h36 hN hd, Sym.eval, h22, ult_nat (lt64 (by omega)) (lt64 hρ),
    eq_nat (lt64 (by omega)) (lt64 hρ)]
  by_cases h : max p (N - deep) < ρ
  · simp [h, Nat.le_of_lt h]
  · by_cases h' : max p (N - deep) = ρ
    · simp [h']
    · simp [h, h', show ¬ max p (N - deep) ≤ ρ by omega]

/-- **The by-halves flag**: `1` exactly when `deep_start - start ≤ max_g` and three layers are left past the first
gathered pass, `deep_start > start` and `deep_start ≤ N`. -/
theorem r15_eval {a : Sym} {L rw : Nat} (ha : a.eval env = BitVec.ofNat 64 p) (hp : p ≤ N)
    (h37 : env.vars 37 = BitVec.ofNat 64 N) (h36 : env.vars 36 = BitVec.ofNat 64 deep)
    (h22 : env.vars 22 = BitVec.ofNat 64 ρ) (h35 : env.vars 35 = BitVec.ofNat 64 L)
    (h40 : env.vars 40 = BitVec.ofNat 64 (131072 / rw)) (hNL : N = L + ρ) (hN : N < 64) (hd : deep < 64)
    (h1 : 1 ≤ rw) (h64 : rw ≤ 64) (hx : ρ < max p (N - deep)) :
    (r15S a).eval env = BitVec.ofNat 64
      (if max p (N - deep) - ρ ≤ planFit (2 ^ 17) rw ∧
          3 ≤ L - min (planFit (2 ^ 17) rw) (max p (N - deep) - ρ) then 1 else 0) := by
  have hf := planFit_lt (w := 2 ^ 17) (rw := rw) (by decide)
  have hX := x_eval ha (by omega) h37 h36 hN hd
  have hY : (yS a).eval env = BitVec.ofNat 64 (max p (N - deep) - ρ) := by
    simp only [yS, Sym.eval]
    rw [hX, h22, sub_nat (by omega) (lt64 (by omega))]
  have hG := g_eval h40 h1 h64
  generalize planFit (2 ^ 17) rw = G at hf hG ⊢
  generalize hy : max p (N - deep) - ρ = y at hY
  have hyL : y ≤ L := by omega
  have hM : (mS a).eval env = BitVec.ofNat 64 (min G y) := by
    simp only [mS, Sym.eval, SBool.eval, hG, hY, ult_nat (lt64 (by omega) : G < 2 ^ 64) (lt64 (by omega) : y < 2 ^ 64)]
    by_cases h : G < y
    · simp [h, Nat.min_eq_left (Nat.le_of_lt h)]
    · simp [h, Nat.min_eq_right (by omega : y ≤ G)]
  have hb1 : (b1S a).eval env = BitVec.ofNat 64 (if y ≤ G then 1 else 0) := by
    simp only [b1S, Sym.eval, SBool.eval, hY, hG, ult_nat (lt64 (by omega) : y < 2 ^ 64) (lt64 (by omega) : G < 2 ^ 64),
      eq_nat (lt64 (by omega) : y < 2 ^ 64) (lt64 (by omega) : G < 2 ^ 64)]
    by_cases h : y ≤ G
    · by_cases h' : y < G
      · simp [h, h']
        decide
      · simp [show y = G by omega]
        decide
    · simp [h, show ¬ y < G by omega, show ¬ y = G by omega]
      decide
  have hb2 : (Sym.ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.var 35) (mS a)) (.lit 3))) (.lit 1)
      (.lit 0)).eval env = BitVec.ofNat 64 (if 3 ≤ L - min G y then 1 else 0) := by
    simp only [Sym.eval, SBool.eval, hM, h35, sub_nat (by omega : min G y ≤ L) (lt64 (by omega) : L < 2 ^ 64),
      ult_nat (lt64 (by omega) : L - min G y < 2 ^ 64) (by decide : (3 : Nat) < 2 ^ 64)]
    by_cases h : 3 ≤ L - min G y
    · simp [show ¬ L - min G y < 3 by omega, h]
    · simp [show L - min G y < 3 by omega, h]
  simp only [Sym.eval] at hb2
  simp only [r15S, Sym.eval, hb1]
  rw [hb2]
  simp only [BinOp.apply]
  rw [low8_merge]
  by_cases c1 : y ≤ G
  · by_cases c2 : 3 ≤ L - min G y
    · simp only [c1, c2, and_self, ite_true]
      decide
    · simp only [c1, c2, and_false, ite_true, ite_false]
      decide
  · by_cases c2 : 3 ≤ L - min G y
    · simp only [c1, c2, and_true, ite_false, ite_true]
      decide
    · simp only [c1, c2, and_false, ite_false]
      decide

end

/-- **The flag set is `RebuildsFromLanes`**: the plan's `deep_start` is `max(max(N - deep, par), start)` with
`deep` the deep pass's layers (`planFit` of the `2^18` budget if it holds them all, else of `2^17`). -/
theorem r15_rebuilds {T N rw ρ L deep p : Nat} (hNL : N = L + ρ)
    (hdeep : deep = if L ≤ planFit (2 ^ 18) rw then planFit (2 ^ 18) rw else planFit (2 ^ 17) rw)
    (hp : p = planParLog T N) (hx : ρ < max p (N - deep)) (hrw : rw % 8 = 0)
    (h : max p (N - deep) - ρ ≤ planFit (2 ^ 17) rw ∧
      3 ≤ L - min (planFit (2 ^ 17) rw) (max p (N - deep) - ρ)) :
    RebuildsFromLanes T N rw ρ := by
  have hL : N - ρ = L := by omega
  unfold RebuildsFromLanes planDeepStart
  simp only [hL, ← hdeep, ← hp]
  refine ⟨by omega, hrw, ?_, by omega⟩
  omega

/-- **The by-halves flag's value**: `0`, or `1` and the plan rebuilds from the lanes. -/
theorem flag_cases {g38 : BitVec 64} {T N rw ρ L deep p : Nat} (hNL : N = L + ρ)
    (hdeep : deep = if L ≤ planFit (2 ^ 18) rw then planFit (2 ^ 18) rw else planFit (2 ^ 17) rw)
    (hp : p = planParLog T N) (hx : ρ < max p (N - deep)) (hrw : rw % 8 = 0)
    (h38 : g38 = BitVec.ofNat 64 (if max p (N - deep) - ρ ≤ planFit (2 ^ 17) rw ∧
      3 ≤ L - min (planFit (2 ^ 17) rw) (max p (N - deep) - ρ) then 1 else 0)) :
    g38 = 0#64 ∨ g38 = 1#64 ∧ RebuildsFromLanes T N rw ρ := by
  by_cases c : max p (N - deep) - ρ ≤ planFit (2 ^ 17) rw ∧
      3 ≤ L - min (planFit (2 ^ 17) rw) (max p (N - deep) - ρ)
  · exact .inr ⟨by rw [h38, ite_eq_left_of_eq_true _ _ (eq_true c)], r15_rebuilds hNL hdeep hp hx hrw c⟩
  · exact .inl (by rw [h38, ite_eq_right_of_eq_false _ _ (eq_false c)])

end

end ProverAsm.Commit.X64.Keep
