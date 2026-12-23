/-
  LeanVM.Guest.B1.Bits.Log2

  B1 for `log2_ceil_in_the_exponent`: the hinted `log2Ceil`, pinned by two small g-powers, at both
  floors the guest compiles.
-/

module

public import LeanVM.Guest.B1.Bits.Meaning
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.assert_small_g_power
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.Value.FieldBits
meta import LeanVM.KernelRfl
public import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.Data.NameStrings
public import Spec.Verifier.Multilinear
import LeanVM.Guest.Vc
import LeanVM.Guest.Value.Bits

/-!
## B1 for `assert_small_g_power`: a g-power with an exponent below `2^36`, by nine hinted nibbles.
-/

/-!
# `assert_small_g_power`

`assert_small_g_power(x, g_squares)` hints nine digits `d_j` (`hint_decompose_digits_exponent`),
range checks each below `16` (`log(d) < 16`, against `g^15`), reads the share
`g_squares[g^(34 + 16 j) · d_j]` and multiplies the shares; the product must be `x`. On the
exponent table (`ExpTables`) the share of `d_j = g^n` is `g^(n·16^j)`, so `x = g^e` with
`e = Σ n_j 16^j < 2^36`, and conversely every such `x` passes with the digits of `e`
(`assert_small_g_power_holds`).

`vc` computes its condition; `asg_digit` reads it a digit at a time. The expansion `asgHead` (the
hint and digit `0`), `asgBlk j` per digit `j + 1` (values `17 + 7j ..`, its share multiplied into
the running product `asgAcc j`), the check, and its honest valuation (`asg_holds_ofD`) are what
`Log2Placed`'s placed completeness walks.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Range checks against a power of `g` -/

/-- A range check against `g^(K-1)` (the word `2^(K-1)`), on a memory of `2^κ ≤ 2^32` words:
`x = g^e`, `e < K`, for some complement and touched words. -/
theorem rangeCheck_gen_iff {κ : ℕ} (hκ : κ ≤ 32) (Lm : MemoryImage κ) (x : E) {K : ℕ}
    (hK1 : 1 ≤ K) (hK : K ≤ 2 ^ κ) (hK64 : K ≤ 64) :
    (∃ y t1 t2 : E, LoadHolds Lm.read x 0 t1 ∧ word (2 ^ (K - 1)) 0 = x * y ∧
      LoadHolds Lm.read y 0 t2) ↔ ∃ e < K, x = gen ^ e := by
  rw [word_two_pow (by omega), gen_pow_eq_ofK]
  simp only [gen_pow_eq_ofK]
  exact rangeCheck_iff hκ Lm x hK1 hK

/-! ## The template -/

/-- The hint and digit `0`: its range check and share. -/
def asgHead : List Stmt :=
  [.atom (.hint (.digitsExp (.n (val% «assert_small_g_power» "x")) 36 9 4 0 none
      (.stack [.n (val% «assert_small_g_power» "digits[0]"), .n (val% «assert_small_g_power» "digits[1]"), .n (val% «assert_small_g_power» "digits[2]"), .n (val% «assert_small_g_power» "digits[3]"), .n (val% «assert_small_g_power» "digits[4]"), .n (val% «assert_small_g_power» "digits[5]"), .n (val% «assert_small_g_power» "digits[6]"), .n (val% «assert_small_g_power» "digits[7]"), .n (val% «assert_small_g_power» "digits[8]")]))),
    .atom (.const (.n (val% «assert_small_g_power» "s3.u0.s1#0")) (word 32768 0)),
    .atom (.rangeCheck (.n (val% «assert_small_g_power» "digits[0]")) (.n (val% «assert_small_g_power» "s3.u0.s1#1")) (.n (val% «assert_small_g_power» "s3.u0.s1#2")) (.n (val% «assert_small_g_power» "s3.u0.s1#3")) (.n (val% «assert_small_g_power» "s3.u0.s1#0"))),
    .atom (.mul (.n (val% «assert_small_g_power» "rebuilt@1~0")) (.n (val% «assert_small_g_power» "g_squares")) (.n (val% «assert_small_g_power» "digits[0]"))), .atom (.load (.n (val% «assert_small_g_power» "rebuilt@1")) (.n (val% «assert_small_g_power» "rebuilt@1~0")) 34)]

/-- The running product after digit `j`. -/
def asgAcc : ℕ → ℕ
  | 0 => 16
  | j + 1 => 23 + 7 * j

/-- The pointer into the shares of digit `j`. -/
def asgPtr : ℕ → ℕ
  | 0 => 15
  | j + 1 => 21 + 7 * j

/-- Digit `j + 1`: its range check, its share, the product. -/
def asgBlk (j : ℕ) : List Stmt :=
  [.atom (.const (.n (17 + 7 * j)) (word 32768 0)),
    .atom (.rangeCheck (.n (3 + j)) (.n (18 + 7 * j)) (.n (19 + 7 * j)) (.n (20 + 7 * j))
      (.n (17 + 7 * j))),
    .atom (.mul (.n (21 + 7 * j)) (.n (val% «assert_small_g_power» "g_squares")) (.n (3 + j))),
    .atom (.load (.n (22 + 7 * j)) (.n (21 + 7 * j)) (50 + 16 * j)),
    .atom (.mul (.n (23 + 7 * j)) (.n (asgAcc j)) (.n (22 + 7 * j)))]

/-- The expansion of `assert_small_g_power`. -/
def asgBody : List Stmt :=
  asgHead ⧺ ((List.range 8).map asgBlk).flatten ⧺ [.atom (.assertEq (.n (val% «assert_small_g_power» "rebuilt@9")) (.n (val% «assert_small_g_power» "x"))), .ret []]

theorem assert_small_g_power_body : Fn.body fn% «assert_small_g_power» = asgBody := by
  kernel_rfl

theorem find_assert_small_g_power : coreProgram.find? fn_idx% «assert_small_g_power» = some
    fn% «assert_small_g_power» :=
  coreProgram_find?_at (j := idx% «assert_small_g_power») rfl

/-- Digit `j + 1`'s conditions. -/
def AsgOk (rd : Reader) (σ : Val) (j : ℕ) : Prop :=
  σ (.n (17 + 7 * j)) = word 32768 0 ∧
    (LoadHolds rd (σ (.n (3 + j))) 0 (σ (.n (19 + 7 * j))) ∧
      σ (.n (17 + 7 * j)) = σ (.n (3 + j)) * σ (.n (18 + 7 * j)) ∧
      LoadHolds rd (σ (.n (18 + 7 * j))) 0 (σ (.n (20 + 7 * j)))) ∧
    σ (.n (21 + 7 * j)) = σ (.n (val% «assert_small_g_power» "g_squares")) * σ (.n (3 + j)) ∧
    LoadHolds rd (σ (.n (21 + 7 * j))) (50 + 16 * j) (σ (.n (22 + 7 * j))) ∧
    σ (.n (23 + 7 * j)) = σ (.n (asgAcc j)) * σ (.n (22 + 7 * j))

theorem holds_asgBlk {C : CallRel} {rd : Reader} {σ : Val} (j : ℕ) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (asgBlk j) True kret ↔ AsgOk rd σ j := by
  simp only [asgBlk, AsgOk, Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true]

/-- The body under any call relation, valuation and continuation, unfolded to its conditions. -/
theorem asg_holds_iff (C : CallRel) (rd : Reader) (σ : Val) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ asgBody False kret ↔
      σ (.n (val% «assert_small_g_power» "s3.u0.s1#0")) = word 32768 0 ∧
      (LoadHolds rd (σ (.n (val% «assert_small_g_power» "digits[0]"))) 0 (σ (.n (val% «assert_small_g_power» "s3.u0.s1#2"))) ∧ σ (.n (val% «assert_small_g_power» "s3.u0.s1#0")) = σ (.n (val% «assert_small_g_power» "digits[0]")) * σ (.n (val% «assert_small_g_power» "s3.u0.s1#1")) ∧
        LoadHolds rd (σ (.n (val% «assert_small_g_power» "s3.u0.s1#1"))) 0 (σ (.n (val% «assert_small_g_power» "s3.u0.s1#3")))) ∧
      σ (.n (val% «assert_small_g_power» "rebuilt@1~0")) = σ (.n (val% «assert_small_g_power» "g_squares")) * σ (.n (val% «assert_small_g_power» "digits[0]")) ∧ LoadHolds rd (σ (.n (val% «assert_small_g_power» "rebuilt@1~0"))) 34 (σ (.n (val% «assert_small_g_power» "rebuilt@1"))) ∧
      (∀ j < 8, AsgOk rd σ j) ∧ σ (.n (val% «assert_small_g_power» "rebuilt@9")) + σ (.n (val% «assert_small_g_power» "x")) = 0 ∧ kret [] := by
  rw [asgBody, asgHead]
  simp only [holdsList_append, holdsList_range_flatten 8 asgBlk (fun _ => rfl), holds_asgBlk,
    Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_nil, true_and]

/-! ## The digits -/

/-- On the exponent table at `q`, `q·g^n` at `34 + 16 j` holds digit `j`'s share `g^(n·16^j)`. -/
theorem asg_load {rd : K → Option E} {q : E} (ht : ExpTables rd q) {j n : ℕ} (hj : j < 9) (hn : n < 16) :
    LoadHolds rd (q * gen ^ n) (34 + 16 * j) (gen ^ (n * 16 ^ j)) := by
  rw [loadHolds_mul_gen_pow]
  have := ht.2.1 j hj n hn
  rwa [show sizeBits + 16 * j + n = n + (34 + 16 * j) by simp only [sizeBits]; omega] at this

/-- The share of digit `j` read through `q·g^n` at `34 + 16 j`: `g^(n·16^j)`. -/
theorem asg_share {rd : K → Option E} {q s : E} (ht : ExpTables rd q) {j n : ℕ} (hj : j < 9)
    (hn : n < 16) (h : LoadHolds rd (q * gen ^ n) (34 + 16 * j) s) : s = gen ^ (n * 16 ^ j) :=
  loadHolds_unique h (asg_load ht hj hn)

/-- One digit, as the body's condition has it: its range check below `16` and its share read
at `34 + 16 j` are a digit `n < 16` and its share `g^(n·16^j)`. -/
private theorem asg_digit {κ : ℕ} (hκ : κ ≤ 32) (hκ6 : 6 ≤ κ) {Lm : MemoryImage κ} {q : E}
    (ht : ExpTables Lm.read q) {j : ℕ} (hj : j < 9) (off : ℕ) (hoff : off = 34 + 16 * j)
    {R : E → E → Prop} :
    (∃ d y t1, LoadHolds Lm.read d 0 t1 ∧ word 32768 0 = d * y ∧ ∃ t2, LoadHolds Lm.read y 0 t2 ∧
      ∃ s, LoadHolds Lm.read (q * d) off s ∧ R d s) ↔
      ∃ n < 16, R (gen ^ n) (gen ^ (n * 16 ^ j)) := by
  have hK : (16 : ℕ) ≤ 2 ^ κ := le_trans (by native_decide) (Nat.pow_le_pow_right (by native_decide) hκ6)
  have hrc := fun d ↦ rangeCheck_gen_iff hκ Lm d (K := 16) (by native_decide) hK (by native_decide)
  subst hoff
  constructor
  · rintro ⟨d, y, t1, l1, hw, t2, l2, s, ls, hR⟩
    obtain ⟨n, hn, rfl⟩ := (hrc d).1 ⟨y, t1, t2, l1, hw, l2⟩
    exact ⟨n, hn, asg_share ht hj hn ls ▸ hR⟩
  · rintro ⟨n, hn, hR⟩
    obtain ⟨y, t1, t2, l1, hw, l2⟩ := (hrc _).2 ⟨n, hn, rfl⟩
    exact ⟨_, y, t1, l1, hw, t2, l2, _, asg_load ht hj hn, hR⟩

/-! ## The honest valuation -/

/-- The honest values: the arguments, the nine digits `g^(n_j)`, each block's constant, range
check words, pointer, share and product (`n_j = e / 16^j % 16`). -/
def asgVals (x q : E) (e : ℕ) (y t1 t2 : ℕ → E) (k : ℕ) : E :=
  let n := fun j ↦ e / 16 ^ j % 16
  if k = 0 then x else if k = 1 then q else if k < 11 then gen ^ n (k - 2)
  else if k < 17 then
    [word 32768 0, y 0, t1 0, t2 0, q * gen ^ n 0, gen ^ n 0].getD (k - 11) 0
  else
    let j := (k - 17) / 7 + 1
    [word 32768 0, y j, t1 j, t2 j, q * gen ^ n j, gen ^ (n j * 16 ^ j),
      gen ^ (e % 16 ^ (j + 1))].getD ((k - 17) % 7) 0

theorem asgVals_d (x q : E) (e : ℕ) (y t1 t2 : ℕ → E) (j : ℕ) (hj : j < 9) :
    asgVals x q e y t1 t2 (j + 2) = gen ^ (e / 16 ^ j % 16) := by
  simp only [asgVals]
  rw [ite_neg' (by omega), ite_neg' (by omega), ite_pos' (by omega), Nat.add_sub_cancel]

theorem asgVals_head (x q : E) (e : ℕ) (y t1 t2 : ℕ → E) (i : ℕ) (hi : i < 6) :
    asgVals x q e y t1 t2 (11 + i) =
      [word 32768 0, y 0, t1 0, t2 0, q * gen ^ (e / 16 ^ 0 % 16), gen ^ (e / 16 ^ 0 % 16)].getD
        i 0 := by
  simp only [asgVals]
  rw [ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega), ite_pos' (by omega),
    Nat.add_sub_cancel_left]

theorem asgVals_blk (x q : E) (e : ℕ) (y t1 t2 : ℕ → E) (j i : ℕ) (hi : i < 7) :
    asgVals x q e y t1 t2 (17 + 7 * j + i) =
      [word 32768 0, y (j + 1), t1 (j + 1), t2 (j + 1), q * gen ^ (e / 16 ^ (j + 1) % 16),
        gen ^ (e / 16 ^ (j + 1) % 16 * 16 ^ (j + 1)), gen ^ (e % 16 ^ (j + 2))].getD i 0 := by
  have h1 : (17 + 7 * j + i - 17) / 7 = j := by omega
  have h2 : (17 + 7 * j + i - 17) % 7 = i := by omega
  simp only [asgVals, h1, h2]
  rw [ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega)]

/-- `e mod 16^(j+1)` adds digit `j` to `e mod 16^j`. -/
theorem mod_sixteen_succ (e j : ℕ) : e % 16 ^ (j + 1) = e % 16 ^ j + e / 16 ^ j % 16 * 16 ^ j := by
  rw [Nat.mod_pow_succ, Nat.mul_comm]

/-- **The honest valuation** of `assert_small_g_power` at `g^e`, `e < 16^9`, on any reader where
each digit's range check reads its words (`hrc`) and the table at `q` holds the shares (`hshare`): its digits are
`g^(n_j)`. -/
theorem asg_holds_ofD {C : CallRel} {rd : Reader} {q : E} {e : ℕ} (he : e < 16 ^ 9)
    (hrc : ∀ j, ∃ y t1 t2 : E, LoadHolds rd (gen ^ (e / 16 ^ j % 16)) 0 t1 ∧
      word (2 ^ (16 - 1)) 0 = gen ^ (e / 16 ^ j % 16) * y ∧ LoadHolds rd y 0 t2)
    (hshare : ∀ j < 9, LoadHolds rd (q * gen ^ (e / 16 ^ j % 16)) (34 + 16 * j)
      (gen ^ (e / 16 ^ j % 16 * 16 ^ j))) :
    ∃ σ : Val, σ (.n (val% «assert_small_g_power» "x")) = gen ^ e ∧ σ (.n (val% «assert_small_g_power» "g_squares")) = q ∧
      (∀ j < 9, σ (.n (asgPtr j)) = q * gen ^ (e / 16 ^ j % 16)) ∧
      (∀ j < 9, σ (.n (j + (val% «assert_small_g_power» "digits[0]"))) = gen ^ (e / 16 ^ j % 16)) ∧
      Stmt.HoldsList C rd σ asgBody False (fun rs ↦ rs = []) := by
  choose y t1 t2 hrc using hrc
  let σ : Val := fun v ↦ asgVals (gen ^ e) q e y t1 t2 v.idx
  have ev : ∀ k, σ (.n k) = asgVals (gen ^ e) q e y t1 t2 k := fun _ ↦ rfl
  have eb : ∀ j i, i < 7 → σ (.n (17 + 7 * j + i)) = _ := fun j i hi ↦
    (ev _).trans (asgVals_blk (gen ^ e) q e y t1 t2 j i hi)
  have w15 : word (2 ^ (16 - 1)) 0 = word 32768 0 := rfl
  have ed : ∀ j < 9, σ (.n (j + (val% «assert_small_g_power» "digits[0]"))) = gen ^ (e / 16 ^ j % 16) := fun j hj ↦
    (ev _).trans (asgVals_d _ q e y t1 t2 j hj)
  have eh : ∀ i < 6, σ (.n ((val% «assert_small_g_power» "s3.u0.s1#0") + i)) = _ := fun i hi ↦
    (ev _).trans (asgVals_head (gen ^ e) q e y t1 t2 i hi)
  have e1 : σ (.n (val% «assert_small_g_power» "g_squares")) = q := rfl
  have e0 : σ (.n (val% «assert_small_g_power» "x")) = gen ^ e := rfl
  have hacc : ∀ j < 8, σ (.n (asgAcc j)) = gen ^ (e % 16 ^ (j + 1)) := fun j hj ↦ by
    cases j with
    | zero =>
      rw [show asgAcc 0 = 11 + 5 from rfl, eh 5 (by omega)]
      simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, Nat.div_one, zero_add,
        pow_one]
    | succ j =>
      rw [show asgAcc (j + 1) = 17 + 7 * j + 6 by simp only [asgAcc]; omega, eb j 6 (by omega)]
      rfl
  have d0 := ed 0 (by omega)
  simp only [pow_zero, Nat.div_one, zero_add] at d0
  have ep : ∀ j < 9, σ (.n (asgPtr j)) = q * gen ^ (e / 16 ^ j % 16) := fun j hj ↦ by
    cases j with
    | zero =>
      rw [show asgPtr 0 = 11 + 4 from rfl, eh 4 (by omega)]
      rfl
    | succ j =>
      rw [show asgPtr (j + 1) = 17 + 7 * j + 4 by simp only [asgPtr]; omega, eb j 4 (by omega)]
      rfl
  refine ⟨σ, rfl, rfl, ep, ed, (asg_holds_iff C rd σ _).2
    ⟨eh 0 (by omega), ⟨?_, ?_, ?_⟩, ?_, ?_, fun j hj ↦ ?_, ?_, rfl⟩⟩
  · rw [d0, show 13 = 11 + 2 from rfl, eh 2 (by omega)]
    simpa using (hrc 0).1
  · rw [d0, show 11 = 11 + 0 from rfl, eh 0 (by omega), show 12 = 11 + 1 from rfl,
      eh 1 (by omega)]
    simpa [w15] using (hrc 0).2.1
  · rw [show 12 = 11 + 1 from rfl, eh 1 (by omega), show 14 = 11 + 3 from rfl, eh 3 (by omega)]
    simpa using (hrc 0).2.2
  · rw [show 15 = 11 + 4 from rfl, eh 4 (by omega), e1, d0]
    simp
  · rw [show 15 = 11 + 4 from rfl, eh 4 (by omega), show 16 = 11 + 5 from rfl, eh 5 (by omega)]
    simpa using hshare 0 (by native_decide)
  · have dj := ed (j + 1) (by omega)
    rw [show j + 1 + 2 = 3 + j by omega] at dj
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [show 17 + 7 * j = 17 + 7 * j + 0 from rfl, eb j 0 (by omega)]; rfl
    · rw [show 19 + 7 * j = 17 + 7 * j + 2 by omega, eb j 2 (by omega), dj]
      exact (hrc (j + 1)).1
    · rw [show 17 + 7 * j = 17 + 7 * j + 0 from rfl, eb j 0 (by omega),
        show 18 + 7 * j = 17 + 7 * j + 1 by omega, eb j 1 (by omega), dj]
      have := (hrc (j + 1)).2.1
      rw [w15] at this
      exact this
    · rw [show 18 + 7 * j = 17 + 7 * j + 1 by omega, eb j 1 (by omega),
        show 20 + 7 * j = 17 + 7 * j + 3 by omega, eb j 3 (by omega)]
      exact (hrc (j + 1)).2.2
    · rw [show 21 + 7 * j = 17 + 7 * j + 4 by omega, eb j 4 (by omega), e1, dj]
      rfl
    · rw [show 21 + 7 * j = 17 + 7 * j + 4 by omega, eb j 4 (by omega),
        show 22 + 7 * j = 17 + 7 * j + 5 by omega, eb j 5 (by omega)]
      have := hshare (j + 1) (by omega)
      rwa [show 34 + 16 * (j + 1) = 50 + 16 * j by omega] at this
    · rw [show 23 + 7 * j = 17 + 7 * j + 6 by omega, eb j 6 (by omega),
        show 22 + 7 * j = 17 + 7 * j + 5 by omega, eb j 5 (by omega), hacc j hj]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [mod_sixteen_succ e (j + 1), pow_add]
  · rw [show 72 = 17 + 7 * 7 + 6 from rfl, eb 7 6 (by omega), e0]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [Nat.mod_eq_of_lt (by simpa using he)]
    exact e_add_eq_zero_iff.mpr rfl

/-! ## The theorem -/

/-- **`assert_small_g_power`'s core IR is its meaning.** -/
theorem assert_small_g_power_holds : assert_small_g_power_Spec := by
  intro κ hκ hκ6 Lm x q ht rd hrd rets
  rw [rel_iff_fnSem find_assert_small_g_power]
  vc []
  rw [hrd]
  have d := @asg_digit κ hκ hκ6 Lm q ht
  simp only [MeaningAssertSmallGPower, @d 0 (by native_decide) 34 rfl, @d 1 (by native_decide) 50 rfl,
    @d 2 (by native_decide) 66 rfl, @d 3 (by native_decide) 82 rfl, @d 4 (by native_decide) 98 rfl,
    @d 5 (by native_decide) 114 rfl, @d 6 (by native_decide) 130 rfl, @d 7 (by native_decide) 146 rfl,
    @d 8 (by native_decide) 162 rfl, ← pow_add, e_add_eq_zero_iff, @eq_comm _ []]
  constructor
  · rintro ⟨n0, h0, n1, h1, n2, h2, n3, h3, n4, h4, n5, h5, n6, h6, n7, h7, n8, h8, hx, rfl⟩
    exact ⟨⟨_, by omega, hx.symm⟩, rfl⟩
  · rintro ⟨⟨e, he, rfl⟩, rfl⟩
    have hd : ∀ j, e / 16 ^ j % 16 < 16 := fun _ ↦ Nat.mod_lt _ (by native_decide)
    refine ⟨_, hd 0, _, hd 1, _, hd 2, _, hd 3, _, hd 4, _, hd 5, _, hd 6, _, hd 7, _, hd 8, ?_,
      rfl⟩
    congr 1
    conv_rhs => rw [← Nat.mod_eq_of_lt (show e < 16 ^ 9 by omega)]
    simp only [mod_sixteen_succ, pow_zero, Nat.mod_one, zero_add]

end
end LeanVM.Guest.B1

/-!
# `log2_ceil_in_the_exponent` (lean_ethereum.py)

`log2_ceil_in_the_exponent(g_N, g_squares, floor, 34)` hints `N`'s bits into a run of its frame
(only the hint reads them) and the log `g^L`, range checks `L < 34` and `L - floor < 34`, and asserts
`g^(2^L) / g_N` a small g-power (`assert_small_g_power`, an exponent below `2^36`); unless
`L = floor` also `g_N · g⁻¹ / g^(2^(L-1))`. It returns `g^L` (`MeaningLog2CeilExp`,
`log2_holds`). On `g_N = g^N`, `N < 2^60`, the two bounds are `N ≤ 2^L` and `2^(L-1) < N`, so
`L = max floor (log2Ceil N)` (`meaningLog2CeilExp_pow`).

Each specialization (`__L0_L34`, `__L16_L34`) is its forward condition `LcCond floor` by `vc`
(`lc_L0_iff`, `lc_L16_iff`), which `lc_iff` takes to the meaning. The expansion as a template
(`lcBody`), which the placed run walks, is in `Log2Placed.lean`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## `g⁻¹` -/

/-- `g⁻¹`, the guest's `INV_GEN`, as the data writes it. -/
abbrev invGenWord : E := word 9223372036854775821 0

/-- `INV_GEN` is `g⁻¹`. -/
theorem gen_mul_invGenWord : gen * invGenWord = 1 := by
  rw [show gen = ofK (K.ofBits 2) from rfl, show invGenWord = ofK (K.ofBits 9223372036854775821)
    from word_eOfNat _, ← ofK_mul, show K.ofBits 2 * K.ofBits 9223372036854775821 = 1 by
      native_decide, ofK_one]

theorem gen_pow_mul_invGen (L : ℕ) : gen ^ (L + 1) * invGenWord = gen ^ L := by
  rw [pow_succ, mul_assoc, gen_mul_invGenWord, mul_one]

/-! ## The specializations -/

theorem find_lce_L0 : coreProgram.find? fn_idx% «log2_ceil_in_the_exponent__L0_L34» = some
    fn% «log2_ceil_in_the_exponent__L0_L34» :=
  coreProgram_find?_at (j := idx% «log2_ceil_in_the_exponent__L0_L34») rfl

theorem find_lce_L16 :
    coreProgram.find? fn_idx% «log2_ceil_in_the_exponent__L16_L34» = some
        fn% «log2_ceil_in_the_exponent__L16_L34» :=
  coreProgram_find?_at (j := idx% «log2_ceil_in_the_exponent__L16_L34») rfl

/-- The condition `vc` computes of `log2_ceil_in_the_exponent` at the floor `fl`, on `[gN, q]`:
the log `gL` and `gL / g^fl` range checked (`word (2^33) = x·y`), the square read at `q·gL` a small
g-power times `gN`, and above the floor the square at `q·gL·g⁻¹` one times `gN·g⁻¹`. -/
def LcCond (fl : ℕ) (rd : Reader) (gN q : E) (rets : List E) : Prop :=
  ∃ gL y1 t1, LoadHolds rd gL 0 t1 ∧ word (2 ^ 33) 0 = gL * y1 ∧
    ∃ t2, LoadHolds rd y1 0 t2 ∧ ∃ gc, gL = gc * word (2 ^ fl) 0 ∧
      ∃ y2 u1, LoadHolds rd gc 0 u1 ∧ word (2 ^ 33) 0 = gc * y2 ∧
        ∃ u2, LoadHolds rd y2 0 u2 ∧ ∃ s, LoadHolds rd (q * gL) 0 s ∧
          ∃ e, s = e * gN ∧ coreProgram.Rel rd fn_idx% «assert_small_g_power» [e, q] [] ∧
            IsInK (gL + word (2 ^ fl) 0) ∧ (gL + word (2 ^ fl) 0 = 0 → [gL] = rets) ∧
            (gL + word (2 ^ fl) 0 ≠ 0 → ∃ s', LoadHolds rd (q * (gL * invGenWord)) 0 s' ∧
              ∃ e', gN * invGenWord = e' * s' ∧
                coreProgram.Rel rd fn_idx% «assert_small_g_power» [e', q] [] ∧ [gL] = rets)

theorem lc_L0_iff (rd : Reader) (gN q : E) (rets : List E) :
    coreProgram.Rel rd fn_idx% «log2_ceil_in_the_exponent__L0_L34» [gN, q] rets ↔ LcCond 0 rd gN q rets := by
  rw [rel_iff_fnSem find_lce_L0]
  vc
  exact Iff.rfl

theorem lc_L16_iff (rd : Reader) (gN q : E) (rets : List E) :
    coreProgram.Rel rd fn_idx% «log2_ceil_in_the_exponent__L16_L34» [gN, q] rets ↔ LcCond 16 rd gN q rets := by
  rw [rel_iff_fnSem find_lce_L16]
  vc
  exact Iff.rfl

/-! ## The meaning on `g^N` -/

/-- **On `g_N = g^N`, the meaning is `max floor (log2Ceil N)`**, for `N < 2^60` (any
count the guest sums: below the order of `g` with room for the small exponents). -/
theorem meaningLog2CeilExp_pow {fl N : ℕ} (hfl : fl < 34) (hN : N < 2 ^ 60) (q : E)
    (rets : List E) :
    MeaningLog2CeilExp fl [gen ^ N, q] rets ↔
      max fl (log2Ceil N) < 34 ∧ rets = [gen ^ max fl (log2Ceil N)] := by
  simp only [MeaningLog2CeilExp]
  constructor
  · rintro ⟨L, hfL, hL, ⟨e, he, h1⟩, h2, rfl⟩
    rw [← pow_add] at h1
    have hNL : 2 ^ L = N + e := gen_pow_inj (lt_of_lt_of_le (Nat.pow_lt_pow_right (by native_decide) hL)
      (by native_decide)) (by omega) h1
    have hmax : L = max fl (log2Ceil N) := by
      refine log2Ceil_certified hfL (by omega) fun hne ↦ ?_
      obtain ⟨e', he', h'⟩ := h2 hne
      have h2L : 2 ^ (L - 1) < 2 ^ 34 := Nat.pow_lt_pow_right (by native_decide) (by omega)
      have := gen_pow_inj (by omega) (by omega) h'
      omega
    exact ⟨hmax ▸ hL, by rw [← hmax]⟩
  · rintro ⟨hL, rfl⟩
    set L := max fl (log2Ceil N) with hLdef
    have hle : N ≤ 2 ^ L := log2Ceil_le_iff.mp (le_max_right _ _)
    have h2L : 2 ^ L < 2 ^ 34 := Nat.pow_lt_pow_right (by native_decide) hL
    refine ⟨L, le_max_left _ _, hL, ⟨2 ^ L - N, by omega, ?_⟩, fun hne ↦ ?_, rfl⟩
    · rw [← pow_add]; congr 1; omega
    · have hlt : L - 1 < log2Ceil N := by
        have : L = log2Ceil N := by
          rcases max_choice fl (log2Ceil N) with h | h
          · exact absurd h.symm (by rw [← hLdef] at h; exact fun _ ↦ hne h)
          · rw [← hLdef] at h; exact h
        omega
      have hlow : 2 ^ (L - 1) < N := lt_log2Ceil_iff.mp hlt
      have h33 : N ≤ 2 ^ 33 := le_trans hle (Nat.pow_le_pow_right (by native_decide) (by omega))
      exact ⟨N - (2 ^ (L - 1) + 1), lt_of_le_of_lt (Nat.sub_le _ _) (by omega),
        by congr 1; omega⟩

/-! ## Soundness and completeness -/

/-- A range check against `g^33`, on a memory of `2^κ ≥ 34` words. -/
theorem rangeCheck34_iff {κ : ℕ} (hκ : κ ≤ 32) (hκ6 : 6 ≤ κ) (Lm : MemoryImage κ) (x : E) :
    (∃ y t1 t2 : E, LoadHolds Lm.read x 0 t1 ∧ word (2 ^ 33) 0 = x * y ∧
      LoadHolds Lm.read y 0 t2) ↔ ∃ e < 34, x = gen ^ e :=
  rangeCheck_gen_iff hκ Lm x (K := 34) (by native_decide)
    (le_trans (by native_decide) (Nat.pow_le_pow_right (by native_decide) hκ6)) (by native_decide)

/-- The square `g^(2^L)` read at `q·g^L`, `L < 34`. -/
theorem lc_square {rd : K → Option E} {q s : E} (ht : ExpTables rd q) {L : ℕ} (hL : L < 34)
    (h : LoadHolds rd (q * gen ^ L) 0 s) : s = gen ^ 2 ^ L := by
  rw [loadHolds_mul_gen_pow, Nat.add_zero] at h
  exact loadHolds_unique h (ht.1 L hL)

theorem lc_iff (fl : ℕ) (hfl : fl < 34) {κ : ℕ} (hκ : κ ≤ 32) (hκ6 : 6 ≤ κ) (Lm : MemoryImage κ)
    {gN q : E} (ht : ExpTables Lm.read q) (rd : Reader) (hrd : rd = Lm.read) (rets : List E) :
    LcCond fl rd gN q rets ↔ MeaningLog2CeilExp fl [gN, q] rets := by
  subst hrd
  have hsmall := fun x ↦ assert_small_g_power_holds hκ hκ6 Lm x q ht _ rfl []
  unfold LcCond
  have wfl : word (2 ^ fl) 0 = gen ^ fl := word_two_pow (by omega)
  constructor
  · rintro ⟨gL, y1, t1, l1, r1, t2, l2, gc, m4, y2, u1, l3, r2, u2, l4, s, ls, e, ms, ce, -, h0,
      hmin⟩
    obtain ⟨L, hL, rfl⟩ := (rangeCheck34_iff hκ hκ6 Lm _).1 ⟨y1, t1, t2, l1, r1, l2⟩
    obtain ⟨c, hc, rfl⟩ := (rangeCheck34_iff hκ hκ6 Lm _).1 ⟨y2, u1, u2, l3, r2, l4⟩
    have hLc : L = c + fl := by
      rw [wfl, ← pow_add] at m4
      exact gen_pow_inj (by omega) (by omega) m4
    obtain ⟨⟨e1, he, h17⟩, -⟩ := (hsmall _).1 ce
    have hs := lc_square ht hL ls
    have hret : [gen ^ L] = rets := by
      by_cases h : gen ^ L + word (2 ^ fl) 0 = 0
      · exact h0 h
      · obtain ⟨_, _, _, _, _, h⟩ := hmin h
        exact h
    refine ⟨L, by omega, hL, ⟨e1, he, ?_⟩, fun hne ↦ ?_, hret.symm⟩
    · rw [← hs, ms, h17, mul_comm]
    · have hne' : gen ^ L + word (2 ^ fl) 0 ≠ 0 := by
        rw [wfl]
        intro h0
        exact hne (gen_pow_inj (by omega) (by omega) (e_add_eq_zero_iff.mp h0))
      obtain ⟨s', l25, e2, m21, c26, -⟩ := hmin hne'
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      rw [gen_pow_mul_invGen] at l25
      have hs' := lc_square ht (by omega) l25
      obtain ⟨⟨e', he', h26⟩, -⟩ := (hsmall _).1 c26
      refine ⟨e', he', ?_⟩
      have key : gN * invGenWord * gen = gen ^ e' * gen ^ 2 ^ L' * gen := by rw [m21, h26, hs']
      rw [mul_assoc, mul_comm invGenWord, gen_mul_invGenWord, mul_one] at key
      rw [key, ← pow_add, ← pow_succ, Nat.add_sub_cancel]
      congr 1
      omega
  · rintro ⟨L, hfL, hL, ⟨e, he, h1⟩, h2, rfl⟩
    obtain ⟨y1, t1, t2, r1⟩ := (rangeCheck34_iff hκ hκ6 Lm (gen ^ L)).2 ⟨L, hL, rfl⟩
    obtain ⟨y2, u1, u2, r2⟩ := (rangeCheck34_iff hκ hκ6 Lm (gen ^ (L - fl))).2
      ⟨L - fl, by omega, rfl⟩
    have hsq : LoadHolds Lm.read (q * gen ^ L) 0 (gen ^ 2 ^ L) := by
      rw [loadHolds_mul_gen_pow, Nat.add_zero]; exact ht.1 L hL
    -- the check above the floor, when it runs
    have hmin : L ≠ fl → ∃ e' : ℕ, e' < 2 ^ 36 ∧ gN * invGenWord = gen ^ e' * gen ^ 2 ^ (L - 1) ∧
        LoadHolds Lm.read (q * (gen ^ L * invGenWord)) 0 (gen ^ 2 ^ (L - 1)) := fun hne ↦ by
      obtain ⟨e', he', h'⟩ := h2 hne
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      refine ⟨e', he', ?_, ?_⟩
      · rw [h', Nat.add_sub_cancel, show 2 ^ L' + 1 + e' = (e' + 2 ^ L') + 1 by omega,
          gen_pow_mul_invGen, pow_add]
      · rw [gen_pow_mul_invGen, loadHolds_mul_gen_pow, Nat.add_zero, Nat.add_sub_cancel]
        exact ht.1 L' (show L' < 34 by omega)
    refine ⟨gen ^ L, y1, t1, r1.1, r1.2.1, t2, r1.2.2, gen ^ (L - fl), ?_, y2, u1, r2.1, r2.2.1, u2,
      r2.2.2, gen ^ 2 ^ L, hsq, gen ^ e, ?_, (hsmall _).2 ⟨⟨e, he, rfl⟩, rfl⟩, ?_, fun _ ↦ rfl,
      fun h0 ↦ ?_⟩
    · rw [wfl, ← pow_add, Nat.sub_add_cancel hfL]
    · rw [h1, mul_comm]
    · rw [wfl, gen_pow_eq_ofK, gen_pow_eq_ofK, ← ofK_add]
      exact ofK_isInK _
    · have hne : L ≠ fl := fun h ↦ h0 (by rw [wfl, h]; exact e_add_self _)
      obtain ⟨e', he', hm, hl⟩ := hmin hne
      exact ⟨_, hl, _, hm, (hsmall _).2 ⟨⟨_, he', rfl⟩, rfl⟩, rfl⟩

/-- **`log2_ceil_in_the_exponent`'s core IR is its meaning**, at both floors. -/
theorem log2_holds : log2_Spec :=
  ⟨fun hκ hκ6 Lm _ _ ht rd hrd rets =>
      (lc_L0_iff _ _ _ rets).trans (lc_iff 0 (by native_decide) hκ hκ6 Lm ht rd hrd rets),
    fun hκ hκ6 Lm _ _ ht rd hrd rets =>
      (lc_L16_iff _ _ _ rets).trans (lc_iff 16 (by native_decide) hκ hκ6 Lm ht rd hrd rets)⟩

end
end LeanVM.Guest.B1
