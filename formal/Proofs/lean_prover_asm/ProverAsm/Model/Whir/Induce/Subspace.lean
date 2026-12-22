module

public import ProverAsm.Model.Ntt.Twiddles
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination

/-!
# The subspace polynomials, as the induction computes them

`crates/prover/pcs/src/whir_induce.rs` evaluates the subspace polynomials on a point by their
recurrence, `s_0(x) = x`, `s_{i+1}(x) = s_i(x)^2 + s_i(v_i)·s_i(x)` (`next_s`), with
`v_i = F64(1 << i)`: the values `s_i(v_i)` (`eval_sk_at_vks`, a triangle of layers), their
inverses (`invert_sks`), and the normalized `Ŵ_i(x) = s_i(x) / s_i(v_i)` at one point
(`normalized_sks_at`).

`vanAt c a` is the recurrence. It is additive (`vanAt_add`), it is the specification's `vanRow` on
the basis (`vanRow_getD_eq`), and it vanishes exactly on the words below `2^c` (`vanAt_eq_zero_iff`),
so `s_c(v_c) ≠ 0` for `c < 64`. Hence `normalized_sks_at` at `F64(q)` is the specification's
`hatAt c q` (`normalizedSksAt_getD`), and `hatAt` takes the values a transposed butterfly needs:
`0` below `2^c` and `1` at `2^c` (`hatAt_block_pos`).
-/

@[expose] public section

namespace ProverAsm.Model.Whir.Induce

open LeanVM.Parameters LeanVM.Prover ProverAsm.Model.Ntt

/-! ## The model -/

/-- `next_s`: `s·s + s_at_root·s`. -/
def nextS (s sAtRoot : K) : K := s * s + sAtRoot * s

/-- One pass `i` of `eval_sk_at_vks`'s triangle, `j` from `j₀` to `curLen`: entry `j` of the layer
stepped by `next_s` against `sks_vks[i]`, into `sks_vks[i + 1]` at `j = 0` and into the layer's
entry `j - 1` otherwise. -/
def skPass (i curLen : Nat) : Nat → Array K × Array K → Array K × Array K
  | j, st =>
    if _h : j < curLen then
      let (sks, layer) := st
      let v := nextS (layer.getD j 0) (sks.getD i 0)
      skPass i curLen (j + 1) (if j = 0 then (sks.set! (i + 1) v, layer) else (sks, layer.set! (j - 1) v))
    else st
termination_by j => curLen - j

/-- `eval_sk_at_vks(log_n)`: `sks_vks[k] = s_k(v_k)` for `k ≤ log_n`, by the triangle of layers,
layer `i` holding `s_i(v_j)` for `j > i`. -/
def evalSkAtVks (logN : Nat) : Array K :=
  let sks := (Array.replicate (logN + 1) 0).set! 0 1
  if logN = 0 then sks else
    let layer := (List.range logN).toArray.map fun i ↦ K.ofBits (2 ^ (i + 1))
    ((List.range logN).foldl (fun st i ↦ skPass i (logN - i) 0 st) (sks, layer)).1

/-- `invert_sks`: each value's inverse, zero at zero. -/
def invertSks (sks : Array K) : Array K := sks.map fun v ↦ if v = 0 then 0 else v⁻¹

/-- `normalized_sks_at(x, sks_vks, inv_sks_vks, out)` with `out` of length `len`: `out[0] = x`,
`out[i] = next_s(out[i-1], sks_vks[i-1])`, then each entry times its inverse. -/
def normalizedSksAt (x : K) (sks inv : Array K) (len : Nat) : Array K :=
  if len = 0 then #[] else
    let out := (List.range (len - 1)).foldl (fun out i ↦
      out.push (nextS (out.getD i 0) (sks.getD i 0))) #[x]
    Array.ofFn (n := out.size) fun i ↦ out[i] * inv.getD i 0

/-! ## The recurrence -/

theorem ite_of_pos {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_of_neg {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp [h]

/-- `e_m = F64(1 << m)`. -/
def basisK (m : Nat) : K := K.ofBits (2 ^ m)

/-- `s_c(a)` by the recurrence. -/
def vanAt : Nat → K → K
  | 0, a => a
  | c + 1, a => nextS (vanAt c a) (vanAt c (basisK c))

theorem add_mul_self_char_two (a b : K) : (a + b) * (a + b) = a * a + b * b := by
  linear_combination (a * b) * (CharTwo.two_eq_zero : (2 : K) = 0)

/-- `s_c` is additive. -/
theorem vanAt_add : ∀ (c : Nat) (a b : K), vanAt c (a + b) = vanAt c a + vanAt c b
  | 0, _, _ => rfl
  | c + 1, a, b => by
    simp only [vanAt, nextS, vanAt_add c a b, add_mul_self_char_two]
    ring

theorem vanAt_zero : ∀ c, vanAt c 0 = 0
  | 0 => rfl
  | c + 1 => by simp [vanAt, nextS, vanAt_zero c]

/-- `vanRow c` is `s_c` on the basis. -/
theorem vanRow_getD_eq : ∀ c m, m < 64 → (vanRow c).getD m 0 = vanAt c (basisK m)
  | 0, m, hm => by simp [vanRow, Array.getD_eq_getD_getElem?, hm, vanAt, basisK]
  | c + 1, m, hm => by
    by_cases hc : c < 64
    · rw [vanRow_succ_getD c m hm, vanRow_getD_eq c m hm, vanRow_getD_eq c c hc, vanAt, nextS]
    · -- `vanRow c` reads `0` at `c ≥ 64`, as `basisK c` is `0` there.
      have hb : basisK c = 0 := by
        apply K.ext
        simp only [basisK, K.toBitVec_ofBits, K.toBitVec_zero]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega))
      have hs := size_vanRow c
      have hr : (vanRow c).getD c 0 = 0 := by simp [Array.getD_eq_getD_getElem?, hs, hc]
      rw [vanRow_succ_getD c m hm, hr, vanRow_getD_eq c m hm, vanAt, nextS, hb, vanAt_zero]

/-! ## Words as sums of the basis -/

theorem ofBits_xor (a b : Nat) : K.ofBits (a ^^^ b) = K.ofBits a + K.ofBits b := by
  apply K.ext
  simp only [K.toBitVec_ofBits, K.toBitVec_add]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

/-- A word is the subset sum of the basis over its bits. -/
theorem ofBits_eq_spanSum (x : Nat) :
    K.ofBits x = spanSum ((List.range 64).map basisK) x := by
  suffices h : ∀ n j x, spanSum ((List.range n).map fun m ↦ basisK (j + m)) x =
      K.ofBits (x % 2 ^ n * 2 ^ j) by
    have := h 64 0 x
    simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one] at this
    rw [this]
    apply K.ext
    simp only [K.toBitVec_ofBits]
    apply BitVec.eq_of_toNat_eq
    simp
  intro n
  induction n with
  | zero =>
    intro j x
    simp only [List.range_zero, List.map_nil, spanSum, pow_zero, Nat.mod_one, Nat.zero_mul]
    rfl
  | succ n ih =>
    intro j x
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, spanSum]
    have e : (fun m ↦ basisK (j + m)) ∘ Nat.succ = fun m ↦ basisK ((j + 1) + m) := by
      funext m; simp [Nat.succ_eq_add_one]; ring_nf
    rw [e, ih (j + 1) (x >>> 1), Nat.add_zero]
    have hsplit : x % 2 ^ (n + 1) * 2 ^ j =
        (x % 2 * 2 ^ j) ^^^ ((x >>> 1) % 2 ^ n * 2 ^ (j + 1)) := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor]
      simp only [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight]
      by_cases hij : j ≤ i
      · by_cases hi : i = j
        · subst hi
          simp
        · have : j + 1 ≤ i := by omega
          simp only [ge_iff_le, hij, decide_true, Bool.true_and, this]
          rw [show (x % 2).testBit (i - j) = false by
            rw [show (2 : Nat) = 2 ^ 1 from rfl, Nat.testBit_mod_two_pow]; simp; omega]
          rw [show 1 + (i - (j + 1)) = i - j by omega]
          simp only [Bool.false_xor]
          congr 1
          simp; omega
      · simp [hij, show ¬ j + 1 ≤ i by omega]
    rw [hsplit, ofBits_xor]
    congr 1
    by_cases hb : x.testBit 0
    · have : x % 2 = 1 := by rw [Nat.testBit_zero] at hb; simpa using hb
      simp [hb, this, basisK]
    · have : x % 2 = 0 := by rw [Nat.testBit_zero] at hb; simpa using hb
      simp only [hb, this, Nat.zero_mul, Bool.false_eq_true, ite_false]
      rfl

/-- A subset sum scaled. -/
theorem spanSum_mul : ∀ (L : List K) (x : Nat) (s : K),
    spanSum L x * s = spanSum (L.map (· * s)) x
  | [], _, s => by simp [spanSum]
  | b :: L, x, s => by
    rw [spanSum, List.map_cons, spanSum, ← spanSum_mul L (x >>> 1) s, add_mul]
    split <;> simp

/-- An additive map through a subset sum. -/
theorem spanSum_map_additive (f : K → K) (hadd : ∀ a b, f (a + b) = f a + f b) (h0 : f 0 = 0) :
    ∀ (L : List K) (x : Nat), f (spanSum L x) = spanSum (L.map f) x
  | [], _ => by simp [spanSum, h0]
  | b :: L, x => by
    rw [spanSum, hadd, List.map_cons, spanSum, spanSum_map_additive f hadd h0 L]
    split <;> simp [h0]

/-! ## The kernel of `s_c` -/

theorem basisK_lane (m : Nat) (hm : m < 64) : (basisK m).lane.toNat = 2 ^ m := by
  simp only [basisK, K.ofBits]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hm)

theorem lane_add_toNat (a b : K) : (a + b).lane.toNat = a.lane.toNat ^^^ b.lane.toNat := by
  simp

/-- The words with a bit at `c` or above are those `a` with `a` and `a + e_c` both at least `2^c`. -/
theorem lt_two_pow_succ_iff (n c : Nat) :
    n < 2 ^ (c + 1) ↔ n < 2 ^ c ∨ (n ^^^ 2 ^ c) < 2 ^ c := by
  constructor
  · intro h
    by_cases hc : n < 2 ^ c
    · exact Or.inl hc
    · right
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      rw [Nat.testBit_xor, Nat.testBit_two_pow]
      by_cases hic : c = i
      · subst hic
        simp only [decide_true, Bool.bne_true]
        rw [Bool.not_eq_false']
        exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) h
      · simp only [hic, decide_false, Bool.bne_false]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
  · rintro (h | h)
    · exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
    · have : n = (n ^^^ 2 ^ c) ^^^ 2 ^ c := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      rw [this]
      exact Nat.xor_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
        (Nat.pow_lt_pow_right (by decide) (by omega))

/-- **`s_c` vanishes exactly on the words below `2^c`**, for `c ≤ 64`. -/
theorem vanAt_eq_zero_iff : ∀ c, c ≤ 64 → ∀ a : K, vanAt c a = 0 ↔ a.lane.toNat < 2 ^ c
  | 0, _, a => by
    simp only [vanAt, pow_zero, Nat.lt_one_iff]
    constructor
    · rintro rfl; rfl
    · intro h; apply K.lane_injective; exact UInt64.toNat_inj.mp (by simpa using h)
  | c + 1, hc, a => by
    have ih := vanAt_eq_zero_iff c (by omega)
    rw [vanAt, nextS, show vanAt c a * vanAt c a + vanAt c (basisK c) * vanAt c a =
      vanAt c a * vanAt c (a + basisK c) by rw [vanAt_add]; ring, mul_eq_zero, ih, ih,
      lane_add_toNat, basisK_lane c (by omega), lt_two_pow_succ_iff]

/-- **`s_c(v_c) ≠ 0`** for `c < 64`. -/
theorem vanAt_basisK_ne_zero (c : Nat) (hc : c < 64) : vanAt c (basisK c) ≠ 0 := by
  rw [Ne, vanAt_eq_zero_iff c (by omega), basisK_lane c hc]
  exact lt_irrefl _

/-! ## `hatAt` -/

/-- `hatAt` is `s_c` at the word, normalized. -/
theorem hatAt_eq_vanAt (c q : Nat) (hc : c < 64) :
    hatAt c q = vanAt c (K.ofBits q) * (vanAt c (basisK c))⁻¹ := by
  rw [hatAt_eq c q hc, ofBits_eq_spanSum,
    spanSum_map_additive (vanAt c) (vanAt_add c) (vanAt_zero c), spanSum_mul, List.map_map,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro m hm
  have hm' : m < 64 := List.mem_range.mp hm
  simp [hatRow_getD c m hm', vanRow_getD_eq c m hm', vanRow_getD_eq c c hc]

/-- `Ŵ_c` is additive in the word's bits: a block's base and an offset below it. -/
theorem hatAt_add_block (c b r k : Nat) (hc : c < 64) (hr : r < 2 ^ k) :
    hatAt c (b * 2 ^ k + r) = hatAt c (b * 2 ^ k) + hatAt c r := by
  have hx : b * 2 ^ k + r = (b * 2 ^ k) ^^^ r := by
    apply Nat.eq_of_testBit_eq
    intro n
    rw [Nat.testBit_xor, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hr, Nat.testBit_two_pow_mul]
    by_cases hn : n < k
    · simp [hn, show ¬ k ≤ n by omega]
    · simp [hn, Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) (by omega) :
        2 ^ k ≤ 2 ^ n)), show k ≤ n by omega]
  rw [hatAt_eq_vanAt c _ hc, hatAt_eq_vanAt c _ hc, hatAt_eq_vanAt c _ hc, hx, ofBits_xor,
    vanAt_add, add_mul]

/-- `Ŵ_c` vanishes below `2^c`. -/
theorem hatAt_lt (c r : Nat) (hc : c < 64) (hr : r < 2 ^ c) : hatAt c r = 0 := by
  rw [hatAt_eq_vanAt c r hc, (vanAt_eq_zero_iff c (by omega) _).mpr, zero_mul]
  simp only [K.ofBits]
  exact lt_of_le_of_lt (Nat.mod_le _ _) hr

/-- `Ŵ_c(e_c) = 1`. -/
theorem hatAt_two_pow (c : Nat) (hc : c < 64) : hatAt c (2 ^ c) = 1 := by
  rw [hatAt_eq_vanAt c _ hc]
  exact mul_inv_cancel₀ (vanAt_basisK_ne_zero c hc)

/-- **`Ŵ_s` on a block of `2^(s+1)` positions**: its twiddle in the top half, the twiddle plus one in
the bottom half. -/
theorem hatAt_block_pos (s b r : Nat) (hs : s < 64) (hr : r < 2 ^ (s + 1)) :
    hatAt s (b * 2 ^ (s + 1) + r) =
      hatAt s (b * 2 ^ (s + 1)) + if r < 2 ^ s then 0 else 1 := by
  rw [hatAt_add_block s b r (s + 1) hs hr]
  split
  · rw [hatAt_lt s r hs (by assumption)]
  · rename_i h
    have hr' : r - 2 ^ s < 2 ^ s := by rw [Nat.pow_succ] at hr; omega
    rw [show r = 1 * 2 ^ s + (r - 2 ^ s) by omega, hatAt_add_block s 1 _ s hs hr', Nat.one_mul,
      hatAt_two_pow s hs, hatAt_lt s _ hs hr', add_zero]

/-! ## `eval_sk_at_vks` and `normalized_sks_at` -/

theorem getD_setBang (a : Array K) (i n : Nat) (v : K) :
    (a.set! i v).getD n 0 = if i = n ∧ i < a.size then v else a.getD n 0 := by
  simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : i = n
  · subst h
    by_cases hi : i < a.size <;> simp [hi]
  · simp [h]

/-- The triangle's state in pass `i` before step `j`: `sks_vks[k] = s_k(v_k)` for `k ≤ i` (and
`k = i + 1` once step `0` ran), the layer's entries before `j - 1` stepped to `s_{i+1}`, the others
still `s_i`. -/
structure SkInv (N i j : Nat) (st : Array K × Array K) : Prop where
  sizeS : st.1.size = N + 1
  sizeL : st.2.size = N
  done : ∀ k ≤ i, st.1.getD k 0 = vanAt k (basisK k)
  next : 1 ≤ j → st.1.getD (i + 1) 0 = vanAt (i + 1) (basisK (i + 1))
  stepped : ∀ m, m + 1 < j → st.2.getD m 0 = vanAt (i + 1) (basisK (i + 2 + m))
  pending : ∀ m, j ≤ m → m < N - i → st.2.getD m 0 = vanAt i (basisK (i + 1 + m))

theorem skPass_inv (N i : Nat) (hi : i < N) : ∀ (d j : Nat) (st : Array K × Array K),
    N - i - j = d → j ≤ N - i → SkInv N i j st → SkInv N i (N - i) (skPass i (N - i) j st) := by
  intro d
  induction d with
  | zero =>
    intro j st hd hj h
    rw [show j = N - i by omega] at h ⊢
    rw [skPass, dite_eq_right (by omega)]
    exact h
  | succ d ih =>
    intro j st hd _ h
    have hj : j < N - i := by omega
    rw [skPass, dite_eq_left hj]
    obtain ⟨S, L⟩ := st
    have hv : nextS (L.getD j 0) (S.getD i 0) = vanAt (i + 1) (basisK (i + 1 + j)) := by
      rw [h.pending j le_rfl hj, h.done i le_rfl, vanAt]
    apply ih (j + 1) _ (by omega) (by omega)
    simp only [hv]
    split
    · rename_i hj0
      subst hj0
      have hs : i + 1 < S.size := by rw [h.sizeS]; omega
      refine ⟨by simp [h.sizeS], h.sizeL, fun k hk ↦ ?_, fun _ ↦ ?_, fun m hm ↦ by omega,
        fun m hm hm' ↦ h.pending m (by omega) hm'⟩
      · rw [getD_setBang, ite_of_neg (by omega), h.done k hk]
      · rw [getD_setBang, ite_of_pos ⟨rfl, hs⟩, Nat.add_zero]
    · rename_i hj0
      refine ⟨h.sizeS, by simp [h.sizeL], h.done, fun _ ↦ h.next (by omega), fun m hm ↦ ?_,
        fun m hm hm' ↦ ?_⟩
      · rw [getD_setBang]
        by_cases hm1 : j - 1 = m
        · rw [ite_of_pos ⟨hm1, by rw [h.sizeL]; omega⟩]; congr 2; omega
        · rw [ite_of_neg fun h' ↦ hm1 h'.1]; exact h.stepped m (by omega)
      · rw [getD_setBang, ite_of_neg (by omega)]
        exact h.pending m (by omega) hm'

theorem skInv_next (N i : Nat) (hi : i < N) (st : Array K × Array K) (h : SkInv N i (N - i) st) :
    SkInv N (i + 1) 0 st :=
  ⟨h.sizeS, h.sizeL, fun k hk ↦ by
    rcases Nat.lt_or_ge k (i + 1) with hk' | hk'
    · exact h.done k (by omega)
    · rw [show k = i + 1 by omega]; exact h.next (by omega),
   fun h' ↦ absurd h' (by omega), fun _ h' ↦ absurd h' (by omega), fun m _ hm ↦ by
    rw [h.stepped m (by omega)]⟩

/-- **`eval_sk_at_vks(log_n)` is `s_k(v_k)`** for `k ≤ log_n`, `log_n + 1` of them. -/
theorem evalSkAtVks_spec (N : Nat) :
    (evalSkAtVks N).size = N + 1 ∧ ∀ k ≤ N, (evalSkAtVks N).getD k 0 = vanAt k (basisK k) := by
  have h0 : (((Array.replicate (N + 1) (0 : K)).set! 0 1)).getD 0 0 = 1 := by
    rw [getD_setBang, ite_of_pos ⟨rfl, by simp⟩]
  rw [evalSkAtVks]
  split
  · subst N
    refine ⟨by simp, fun k hk ↦ ?_⟩
    obtain rfl : k = 0 := by omega
    rw [h0]; rfl
  · rename_i hN
    have base : SkInv N 0 0 ((Array.replicate (N + 1) 0).set! 0 1,
        (List.range N).toArray.map fun i ↦ K.ofBits (2 ^ (i + 1))) := by
      refine ⟨by simp, by simp, fun k hk ↦ ?_, fun h ↦ absurd h (by omega), fun _ h ↦ absurd h (by omega),
        fun m _ hm ↦ ?_⟩
      · obtain rfl : k = 0 := by omega
        rw [h0]; rfl
      · simp [Array.getD_eq_getD_getElem?, show m < N by omega, vanAt, basisK, Nat.add_comm]
    have run : ∀ i, i ≤ N → SkInv N i 0 ((List.range i).foldl (fun st i ↦ skPass i (N - i) 0 st)
        ((Array.replicate (N + 1) 0).set! 0 1,
          (List.range N).toArray.map fun i ↦ K.ofBits (2 ^ (i + 1)))) := by
      intro i
      induction i with
      | zero => intro _; exact base
      | succ i ih =>
        intro hi
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact skInv_next N i (by omega) _ (skPass_inv N i (by omega) _ 0 _ rfl (by omega) (ih (by omega)))
    exact ⟨(run N le_rfl).sizeS, (run N le_rfl).done⟩

theorem size_evalSkAtVks (N : Nat) : (evalSkAtVks N).size = N + 1 := (evalSkAtVks_spec N).1

theorem evalSkAtVks_getD (N k : Nat) (hk : k ≤ N) : (evalSkAtVks N).getD k 0 = vanAt k (basisK k) :=
  (evalSkAtVks_spec N).2 k hk


/-- `invert_sks` is the inverse, `0⁻¹ = 0`. -/
theorem invertSks_getD (sks : Array K) (i : Nat) (hi : i < sks.size) :
    (invertSks sks).getD i 0 = (sks.getD i 0)⁻¹ := by
  simp only [invertSks, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  rw [Array.getElem?_eq_getElem hi]
  simp only [Option.map_some, Option.getD_some]
  split <;> simp_all

/-- The recurrence's loop in `normalized_sks_at`: entry `i` is `s_i(x)`. -/
theorem sksLoop_getD (N : Nat) (x : K) : ∀ n, n ≤ N →
    ((List.range n).foldl (fun out i ↦ out.push (nextS (out.getD i 0) ((evalSkAtVks N).getD i 0)))
      #[x]).size = n + 1 ∧
    ∀ i ≤ n, ((List.range n).foldl (fun out i ↦
      out.push (nextS (out.getD i 0) ((evalSkAtVks N).getD i 0))) #[x]).getD i 0 = vanAt i x
  | 0, _ => ⟨rfl, fun i hi ↦ by obtain rfl : i = 0 := by omega
                                rfl⟩
  | n + 1, hn => by
    obtain ⟨hs, hv⟩ := sksLoop_getD N x n (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by rw [Array.size_push, hs], fun i hi ↦ ?_⟩
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_push]
    split
    · rename_i h
      rw [hs] at h
      subst h
      simp only [Option.getD_some, hv n le_rfl, evalSkAtVks_getD N n (by omega), vanAt]
    · rename_i h
      rw [← Array.getD_eq_getD_getElem?, hv i (by rw [hs] at h; omega)]

/-- **`normalized_sks_at` at `F64(q)` is `hatAt`**: `out[c] = Ŵ_c(x_q)` for `c < len ≤ log_n + 1`,
`log_n < 64`. -/
theorem normalizedSksAt_eq (N len q : Nat) (hN : N < 64) (hlen : len ≤ N + 1) :
    normalizedSksAt (K.ofBits q) (evalSkAtVks N) (invertSks (evalSkAtVks N)) len =
      Array.ofFn (n := len) fun c ↦ hatAt c.val q := by
  rw [normalizedSksAt]
  split
  · subst len; rfl
  · rename_i h0
    obtain ⟨hs, hv⟩ := sksLoop_getD N (K.ofBits q) (len - 1) (by omega)
    apply Array.ext
    · rw [Array.size_ofFn, Array.size_ofFn, hs]; omega
    · intro i h1 h2
      simp only [Array.getElem_ofFn, Fin.getElem_fin]
      have hi : i < len := by simpa using h2
      rw [Array.getElem_eq_getD 0, hv i (by omega),
        invertSks_getD _ _ (by rw [size_evalSkAtVks]; omega), evalSkAtVks_getD N i (by omega),
        hatAt_eq_vanAt i q (by omega)]

end ProverAsm.Model.Whir.Induce
