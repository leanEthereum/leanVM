module

public import ProverAsm.Model.Execute.Model
public import Common.FieldLaws
public import Common.Log2Ceil
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Data.Set.Function
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The statement's logarithm table finds the discrete logarithm

`Exec.Dlog.log D x bound` (`formal/Spec/Prover/Execute.lean`) looks `x` up in the exponents
announced, then in the coarse index of every multiple of `64` covered, then by baby-step
giant-step (`boundedDlog`). On a table whose entries are true exponents (`Dlog.Good`), its result
is `dlogBelow x bound`, the exponent of `x` below `bound` (`Dlog.log_fst`), and the table stays
good. This is what the executor's model assumes of the Rust's table (`LawfulGPowTable`), so the
two agree on every lookup.

The argument needs `g`'s powers below its order to be distinct (`GInj`), which `lean_vm` proves
(`LeanVM.Parameters.gpow_injOn`) from a certificate of the order.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Prover

@[expose] public section

/-- `g`'s powers below its order `2^64 - 1` are distinct: `LeanVM.Parameters.gpow_injOn`. -/
def GInj : Prop := Set.InjOn addressOfIndex (Set.Iio (2 ^ 64 - 1))

variable (hg : GInj)

include hg in
/-- Exponents below `g`'s order with one power are equal. -/
theorem pow_inj {a b : Nat} (ha : a < 2 ^ 64 - 1) (hb : b < 2 ^ 64 - 1) (h : g ^ a = g ^ b) :
    a = b :=
  hg (Set.mem_Iio.2 ha) (Set.mem_Iio.2 hb) h

/-- `K` words with one lane are equal. -/
theorem K.eq_of_lane {x y : K} (h : x.lane = y.lane) : x = y := by
  cases x; cases y; cases h; rfl

/-- `g⁻¹` is `g`'s inverse. -/
theorem gInv_mul_g : Exec.gInv * g = 1 := by decide +kernel

theorem g_ne_zero : g ≠ 0 := by decide +kernel

theorem gpow_ne_zero (k : Nat) : g ^ k ≠ 0 := pow_ne_zero k g_ne_zero

/-! ## `dlogBelow` -/

include hg in
/-- The exponent below `bound` of a power `g^k`, `k` below the order. -/
theorem dlogBelow_of_pow {x : K} {k bound : Nat} (hk : g ^ k = x) (hk1 : k < 2 ^ 64 - 1)
    (hb : bound ≤ 2 ^ 64 - 1) : dlogBelow x bound = if k < bound then some k else none := by
  unfold dlogBelow
  split_ifs with h
  · have hsome : ((List.range bound).find? fun k ↦ g ^ k == x).isSome :=
      List.find?_isSome.2 ⟨k, List.mem_range.2 h, by simp [hk]⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hsome
    rw [hj]
    have hjx : g ^ j = x := by simpa using List.find?_some hj
    have hjm := List.mem_range.1 (List.mem_of_find?_eq_some hj)
    rw [pow_inj hg (by omega) hk1 (hjx.trans hk.symm)]
  · rw [List.find?_eq_none]
    intro j hj hjx
    have hjm := List.mem_range.1 hj
    have := pow_inj hg (by omega) hk1 ((by simpa using hjx : g ^ j = x).trans hk.symm)
    omega

/-- No exponent below `bound`. -/
theorem dlogBelow_of_forall {x : K} {bound : Nat} (h : ∀ k < bound, g ^ k ≠ x) :
    dlogBelow x bound = none := by
  unfold dlogBelow
  rw [List.find?_eq_none]
  intro j hj hjx
  exact h j (List.mem_range.1 hj) (by simpa using hjx)

/-! ## The tables of exponents -/

/-- `fill` adds `g^(k + step·i) ↦ k + step·i` for `i < n`. -/
theorem fill_sound (P : UInt64 → Nat → Prop) {step : Nat} :
    ∀ (n k : Nat) (I : Exec.Idx), (∀ z j, I[z]? = some j → P z j) →
      (∀ i < n, P (g ^ (k + step * i)).lane (k + step * i)) →
      ∀ z j, (Exec.fill (g ^ step) step n k (g ^ k) I)[z]? = some j → P z j
  | 0, _, _, hI, _ => hI
  | n + 1, k, I, hI, hnew => by
    unfold Exec.fill
    rw [← pow_add]
    refine fill_sound P n (k + step) _ (fun z j h ↦ ?_) (fun i hi ↦ ?_)
    · rw [Std.HashMap.getElem?_insert] at h
      split_ifs at h with hz
      · cases h; have := hnew 0 (by omega); simp only [mul_zero, add_zero] at this
        rwa [← (beq_iff_eq.1 hz)]
      · exact hI z j h
    · have := hnew (i + 1) (by omega)
      rwa [show k + step * (i + 1) = k + step + step * i by ring] at this

/-- `fill` keeps the entries of the keys it does not add. -/
theorem fill_get_of_ne {step : Nat} {z : UInt64} :
    ∀ (n k : Nat) (I : Exec.Idx), (∀ i < n, (g ^ (k + step * i)).lane ≠ z) →
      (Exec.fill (g ^ step) step n k (g ^ k) I)[z]? = I[z]?
  | 0, _, _, _ => rfl
  | n + 1, k, I, hne => by
    unfold Exec.fill
    rw [← pow_add, fill_get_of_ne n (k + step) _ fun i hi ↦ ?_, Std.HashMap.getElem?_insert]
    · have := hne 0 (by omega); simp only [mul_zero, add_zero] at this
      simp [this]
    · have := hne (i + 1) (by omega)
      rwa [show k + step * (i + 1) = k + step + step * i by ring] at this

include hg in
/-- `fill` finds each exponent it adds, its keys distinct below `g`'s order. -/
theorem fill_get {step : Nat} (hstep : 0 < step) :
    ∀ (n k : Nat) (I : Exec.Idx), k + step * n ≤ 2 ^ 64 - 1 → ∀ i < n,
      (Exec.fill (g ^ step) step n k (g ^ k) I)[(g ^ (k + step * i)).lane]? = some (k + step * i)
  | 0, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, k, I, hn, i, hi => by
    unfold Exec.fill
    rw [← pow_add]
    rcases i with _ | i
    · rw [fill_get_of_ne n (k + step) _ fun i' hi' h ↦ ?_]
      · simp
      · have hle : step * (i' + 1) ≤ step * n := Nat.mul_le_mul_left _ (by omega)
        rw [mul_add, mul_one] at hn hle
        have := pow_inj hg (by omega) (by omega) (K.eq_of_lane h)
        omega
    · have hle : k + step + step * n ≤ 2 ^ 64 - 1 := by rw [mul_add, mul_one] at hn; omega
      have := fill_get hstep n (k + step) (I.insert (g ^ k).lane k) hle i (by omega)
      rwa [show k + step + step * i = k + step * (i + 1) by ring] at this

/-! ## Baby-step giant-step -/

/-- The baby steps hold exponents below `2^17`. -/
theorem baby_sound {z : UInt64} {j : Nat} (h : Exec.baby[z]? = some j) :
    j < 2 ^ 17 ∧ (g ^ j).lane = z := by
  unfold Exec.baby at h
  have := fill_sound (step := 1) (fun z j ↦ j < 2 ^ 17 ∧ (g ^ j).lane = z) (2 ^ 17) 0 ∅
    (by simp) (fun i hi ↦ by simpa using hi) z j (by simpa using h)
  exact this

include hg in
/-- The baby steps hold every exponent below `2^17`. -/
theorem baby_get {j : Nat} (hj : j < 2 ^ 17) : Exec.baby[(g ^ j).lane]? = some j := by
  unfold Exec.baby
  have := fill_get hg (step := 1) Nat.one_pos (2 ^ 17) 0 ∅ (by norm_num) j hj
  simpa using this

/-- The giant step undoes `2^17` baby steps. -/
theorem giant_mul : Exec.giant * g ^ 2 ^ 17 = 1 := by
  unfold Exec.giant
  rw [← mul_pow, gInv_mul_g, one_pow]

/-- `bsgs` from `y = x · g^(-2^17·a)` finds an exponent of `x` below `2^17·(a + n)`. -/
theorem bsgs_sound {x : K} : ∀ (n a : Nat) (y : K), y * g ^ (2 ^ 17 * a) = x →
    ∀ r, Exec.bsgs n a y = some r → g ^ r = x ∧ r < 2 ^ 17 * (a + n)
  | 0, _, _, _, _, h => by simp [Exec.bsgs] at h
  | n + 1, a, y, hy, r, h => by
    unfold Exec.bsgs at h
    split at h
    · rename_i j hj
      cases h
      obtain ⟨hj17, hjy⟩ := baby_sound hj
      rw [pow_add, mul_comm, K.eq_of_lane hjy, hy]
      exact ⟨rfl, by nlinarith⟩
    · have := bsgs_sound (x := x) n (a + 1) (y * Exec.giant) (by
        rw [← hy, mul_add, mul_one, pow_add, mul_assoc, ← mul_assoc Exec.giant, mul_comm Exec.giant,
          mul_assoc, giant_mul, mul_one]) r h
      exact ⟨this.1, by nlinarith [this.2]⟩

include hg in
/-- `bsgs` from `y = x · g^(-2^17·a)` finds every exponent of `x` from `2^17·a` to below
`2^17·(a + n)`. -/
theorem bsgs_complete {x : K} {k : Nat} (hk : g ^ k = x) : ∀ (n a : Nat) (y : K),
    y * g ^ (2 ^ 17 * a) = x → 2 ^ 17 * a ≤ k → k < 2 ^ 17 * (a + n) →
    (Exec.bsgs n a y).isSome
  | 0, _, _, _, h1, h2 => by omega
  | n + 1, a, y, hy, h1, h2 => by
    have hyk : y = g ^ (k - 2 ^ 17 * a) := by
      apply mul_right_cancel₀ (gpow_ne_zero (2 ^ 17 * a))
      rw [hy, ← pow_add, Nat.sub_add_cancel h1, hk]
    unfold Exec.bsgs
    split
    · rfl
    · rename_i hnone
      by_cases hlt : k - 2 ^ 17 * a < 2 ^ 17
      · rw [hyk, baby_get hg hlt] at hnone; cases hnone
      · exact bsgs_complete (x := x) hk n (a + 1) (y * Exec.giant) (by
          rw [← hy, mul_add, mul_one, pow_add, mul_assoc, ← mul_assoc Exec.giant,
            mul_comm Exec.giant, mul_assoc, giant_mul, mul_one]) (by omega) (by nlinarith)

/-- The giant steps `boundedDlog` takes. -/
theorem boundedDlog_eq (x : K) (nbits : Nat) :
    Exec.boundedDlog x nbits = Exec.bsgs (if 17 < nbits then 2 ^ (nbits - 17) else 1) 0 x := rfl

/-- `2^nbits` is at most the exponents `boundedDlog` searches, below `2^max(nbits, 17)`. -/
theorem two_pow_le_search (nbits : Nat) :
    2 ^ nbits ≤ 2 ^ 17 * (0 + if 17 < nbits then 2 ^ (nbits - 17) else 1) := by
  split_ifs with h
  · rw [zero_add, ← pow_add, Nat.add_sub_cancel' (by omega)]
  · rw [zero_add, mul_one]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `boundedDlog` finds only exponents. -/
theorem boundedDlog_sound {x : K} {nbits r : Nat} (h : Exec.boundedDlog x nbits = some r) :
    g ^ r = x ∧ r < 2 ^ 17 * (0 + if 17 < nbits then 2 ^ (nbits - 17) else 1) :=
  bsgs_sound _ 0 x (by simp) r h

include hg in
/-- `boundedDlog` finds every exponent below `2^nbits`. -/
theorem boundedDlog_complete {x : K} {nbits k : Nat} (hk : g ^ k = x) (hkn : k < 2 ^ nbits) :
    (Exec.boundedDlog x nbits).isSome :=
  bsgs_complete hg hk _ 0 x (by simp) (by simp) (lt_of_lt_of_le hkn (two_pow_le_search nbits))

/-- `resolve` from `y = x · g^(-j)` finds only exponents of `x`. -/
theorem resolve_sound {coarse : Exec.Idx} {B : Nat}
    (hc : ∀ z k, coarse[z]? = some k → (g ^ k).lane = z ∧ k < B) {x : K} :
    ∀ (n j : Nat) (y : K), y * g ^ j = x → ∀ r, Exec.resolve coarse n j y = some r →
      g ^ r = x ∧ r < B + j + n
  | 0, _, _, _, _, h => by simp [Exec.resolve] at h
  | n + 1, j, y, hy, r, h => by
    unfold Exec.resolve at h
    split at h
    · rename_i k hk
      cases h
      obtain ⟨hkz, hkB⟩ := hc _ _ hk
      rw [pow_add, K.eq_of_lane hkz, hy]
      exact ⟨rfl, by omega⟩
    · have := resolve_sound (x := x) hc n (j + 1) (y * Exec.gInv) (by
        rw [pow_succ, mul_assoc, ← mul_assoc Exec.gInv, mul_comm Exec.gInv, mul_assoc, gInv_mul_g,
          mul_one, hy]) r h
      exact ⟨this.1, by omega⟩

/-! ## The table -/

/-- The table's entries are true exponents, below `2^61`, and `top` is `g^cover`. -/
structure Dlog.Good (D : Exec.Dlog) : Prop where
  noted : ∀ z k, D.noted[z]? = some k → (g ^ k).lane = z ∧ k < 2 ^ 61
  coarse : ∀ z k, D.coarse[z]? = some k → (g ^ k).lane = z ∧ k < 2 ^ 61
  top : D.top = g ^ D.cover
  cover : D.cover ≤ 2 ^ 61

theorem Dlog.good_empty : Dlog.Good Exec.Dlog.empty where
  noted := by simp [Exec.Dlog.empty]
  coarse := by simp [Exec.Dlog.empty]
  top := by simp [Exec.Dlog.empty]
  cover := by simp [Exec.Dlog.empty]

theorem Dlog.good_note {D : Exec.Dlog} (hD : Dlog.Good D) {k : Nat} (hk : k < 2 ^ 61) :
    Dlog.Good (D.note k) where
  noted z j h := by
    simp only [Exec.Dlog.note, Std.HashMap.getElem?_insert] at h
    split_ifs at h with hz
    · cases h; exact ⟨beq_iff_eq.1 hz, hk⟩
    · exact hD.noted z j h
  coarse := hD.coarse
  top := hD.top
  cover := hD.cover

theorem Dlog.good_grow {D : Exec.Dlog} (hD : Dlog.Good D) {n : Nat} (hn : n + 64 ≤ 2 ^ 61) :
    Dlog.Good (D.grow n) := by
  unfold Exec.Dlog.grow
  split_ifs with h
  · obtain ⟨noted, coarse, cover, top⟩ := D
    have hmul : (g ^ 64 : K) = g ^ 64 := rfl
    have htop : top = g ^ cover := hD.top
    subst htop
    have hm : cover + 64 * ((n - cover) / 64 + 1) ≤ 2 ^ 61 := by
      have := Nat.div_mul_le_self (n - cover) 64; dsimp only at h; omega
    refine ⟨hD.noted, fun z j hj ↦ ?_, rfl, hm⟩
    exact fill_sound (fun z j ↦ (g ^ j).lane = z ∧ j < 2 ^ 61) _ cover coarse hD.coarse
      (fun i hi ↦ ⟨rfl, by nlinarith⟩) z j hj
  · exact hD

include hg in
/-- A found exponent below `g`'s order is the exponent below `bound`. -/
theorem dlogBelow_found {x : K} {r bound : Nat} (hr : g ^ r = x) (hr1 : r < 2 ^ 64 - 1)
    (hb : bound ≤ 2 ^ 64 - 1) : (if r < bound then some r else none) = dlogBelow x bound :=
  (dlogBelow_of_pow hg hr hr1 hb).symm

include hg in
/-- **The table's lookup is the discrete logarithm below `bound`.** -/
theorem Dlog.log_fst {D : Exec.Dlog} (hD : Dlog.Good D) {x : K} {bound : Nat}
    (hb : bound ≤ 2 ^ 30) : (D.log x bound).1 = dlogBelow x bound := by
  have hb' : bound ≤ 2 ^ 64 - 1 := le_trans hb (by norm_num)
  unfold Exec.Dlog.log
  split
  · rename_i k hk
    obtain ⟨hkz, hk61⟩ := hD.noted _ _ hk
    exact dlogBelow_found hg (K.eq_of_lane hkz) (by omega) hb'
  · rcases hres : Exec.resolve D.coarse 64 0 x with _ | r
    · rcases hbd : Exec.boundedDlog x (log2Ceil bound) with _ | r
      · simp only [Option.orElse_none]
        refine (dlogBelow_of_forall fun k hk hkx ↦ ?_).symm
        have hk2 : k < 2 ^ log2Ceil bound := by
          rw [log2Ceil_eq_clog]; exact lt_of_lt_of_le hk (Nat.le_pow_clog (by norm_num) _)
        have := boundedDlog_complete hg hkx hk2
        rw [hbd] at this; cases this
      · simp only [Option.orElse_none]
        obtain ⟨hr, hrb⟩ := boundedDlog_sound hbd
        have hl : log2Ceil bound ≤ 30 := by
          rw [log2Ceil_eq_clog]; exact Nat.clog_le_of_le_pow hb
        have : 2 ^ 17 * (0 + if 17 < log2Ceil bound then 2 ^ (log2Ceil bound - 17) else 1) ≤ 2 ^ 30 := by
          split_ifs
          · rw [zero_add, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
          · norm_num
        split_ifs <;> simp only [dlogBelow_of_pow hg hr (by omega) hb'] <;> simp_all
    · simp only [Option.orElse_some]
      obtain ⟨hr, hrb⟩ := resolve_sound (x := x) hD.coarse 64 0 x (by simp) r hres
      split_ifs <;> simp only [dlogBelow_of_pow hg hr (by omega) hb'] <;> simp_all

/-- The table's lookup keeps it good. -/
theorem Dlog.good_log {D : Exec.Dlog} (hD : Dlog.Good D) {x : K} {bound : Nat}
    (hb : bound ≤ 2 ^ 30) : Dlog.Good (D.log x bound).2 := by
  unfold Exec.Dlog.log
  split
  · exact hD
  · split
    · split_ifs with h
      · exact Dlog.good_note hD (by omega)
      · exact hD
    · exact hD

end

end ProverAsm.Model.Execute
