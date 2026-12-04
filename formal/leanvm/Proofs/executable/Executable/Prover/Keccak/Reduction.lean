module

public import Snark.Prover.Sumcheck
public import Pcs.Prover.Mle
public import Executable.Statement.Prover.Keccak
public import Zkvm.Piop.Keccak.Complete
import Iop.ToMathlib.Finset
import Iop.ToMathlib.List
import Zkvm.Piop.Keccak.Gkr
public import Zkvm.EndToEnd.Claims
public import Isa.Semantics.Lemmas
public import Pcs.Statement.Scheme
public import Zkvm.FiatShamir.WithHash

-- LeanVM/Prover/Keccak/Tables.lean
open Iop.Prover Pcs.Prover Snark.Prover

section

/-!
# Tables

* `foldl_range_sum`: a loop adding `f i` is `Σ_i f i`;
* `eqTable_eq`, `eqTable_getD`: `eqTable pt` is `eqKernel pt`, entry `w` is `eqAt pt w`;
* `Affine F`: `F` is affine in each coordinate (`affine_mle`: a multilinear extension is);
  `TabInv t F n acc`: `t` lists `F` at `acc` followed by the remaining cube points;
  `tabInv_fold`: `foldPairsA` keeps it, one coordinate further; `tabInv_split`: the next
  coordinate's values from the table's rows;
* `polyEval_sumCoeffs`, `polyEval_scaleCoeffs`, `polyEval_addCoeffs`: coefficient lists add and
  scale as their polynomials do;
* `testBit_packBits`, `byteSums_getD`, `wordDot_laneTabs`, `addBits_getD`.
-/

namespace LeanVM.Prover.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Verifier Iop LeanVM.Protocol.KeccakGkr Finset
  Common.Parameters

@[expose] public section

/-! ## Loops -/

theorem foldl_range_sum (step : E → ℕ → E) (f : ℕ → E) (hstep : ∀ acc i, step acc i = acc + f i) :
    ∀ (n : ℕ) (a : E), (List.range n).foldl step a = a + ∑ i ∈ range n, f i
  | 0, a => by simp
  | n + 1, a => by
    rw [List.range_succ, List.foldl_append, foldl_range_sum step f hstep n a, List.foldl_cons,
      List.foldl_nil, hstep, Finset.sum_range_succ, add_assoc]

theorem array_getD_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (i : ℕ) (d : α) :
    (Array.ofFn f).getD i d = if h : i < n then f ⟨i, h⟩ else d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split <;> simp_all

theorem array_getD_ofFn_lt {α : Type} {n : ℕ} (f : Fin n → α) {i : ℕ} (h : i < n) (d : α) :
    (Array.ofFn f).getD i d = f ⟨i, h⟩ := by
  rw [array_getD_ofFn, dite_eq_left h]

/-! ## The equality table -/

theorem eqTable_eq (pt : List E) : eqTable pt = (eqKernel pt).toArray := by
  unfold eqTable eqKernel
  suffices h : ∀ (l a : List E), l.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r))
      a.toArray = (l.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) a).toArray from
    h pt [1]
  intro l
  induction l with
  | nil => intro a; rfl
  | cons r l ih =>
    intro a
    rw [List.foldl_cons, List.foldl_cons, ← ih]
    simp

theorem eqTable_getD (pt : List E) (w : ℕ) :
    (eqTable pt).getD w 0 = if w < 2 ^ pt.length then eqAt pt w else 0 := by
  rw [eqTable_eq, array_getD_toArray, eqKernel_getD]

theorem eqTable_getD_lt (pt : List E) {w : ℕ} (hw : w < 2 ^ pt.length) :
    (eqTable pt).getD w 0 = eqAt pt w := by
  rw [eqTable_getD, ite_eq_left hw]

/-! ## Folded tables -/

/-- `F` is affine in each coordinate, between its values at `0` and `1`. -/
def Affine (F : List E → E) : Prop :=
  ∀ pre post x, F (pre ++ x :: post) =
    F (pre ++ 0 :: post) + x * (F (pre ++ 0 :: post) + F (pre ++ 1 :: post))

/-- **A multilinear extension is affine** in each coordinate. -/
theorem affine_mle (N : ℕ) (f : ℕ → E) : Affine fun p ↦ ∑ w ∈ range N, eqAt p w * f w := by
  intro pre post x
  dsimp only
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [eqAt_append, eqAt_cons]
  split_ifs
  · ring
  · rw [CharTwo.add_self_eq_zero (1 : E)]; ring

/-- `t` lists `F` at `acc` followed by each point of the remaining cube of `n - |acc|`
coordinates. -/
def TabInv (t : Array E) (F : List E → E) (n : ℕ) (acc : List E) : Prop :=
  acc.length ≤ n ∧ t.size = 2 ^ (n - acc.length) ∧
    ∀ u < 2 ^ (n - acc.length), t.getD u 0 = F (acc ++ bitsE u (n - acc.length))

/-- The next coordinate's values from the rows `2u`, `2u + 1`. -/
theorem affine_bitsE {F : List E → E} (hF : Affine F) (acc : List E) (m u : ℕ) (x : E) :
    F (acc ++ x :: bitsE u m) = F (acc ++ bitsE (2 * u) (m + 1)) +
      x * (F (acc ++ bitsE (2 * u) (m + 1)) + F (acc ++ bitsE (2 * u + 1) (m + 1))) := by
  rw [bitsE_two_mul, bitsE_two_mul_add_one, hF]

theorem tabInv_split {t : Array E} {F : List E → E} {n : ℕ} {acc : List E} (hF : Affine F)
    (h : TabInv t F n acc) (hlt : acc.length < n) {u : ℕ}
    (hu : u < 2 ^ (n - (acc.length + 1))) (x : E) :
    F (acc ++ x :: bitsE u (n - (acc.length + 1))) =
      t.getD (2 * u) 0 + x * (t.getD (2 * u) 0 + t.getD (2 * u + 1) 0) := by
  have hm : n - acc.length = n - (acc.length + 1) + 1 := by omega
  have h2 : 2 * u + 1 < 2 ^ (n - acc.length) := by rw [hm, pow_succ]; omega
  rw [affine_bitsE hF, h.2.2 _ (by omega), h.2.2 _ h2, hm]

/-- **The fold keeps the table**, one coordinate further. -/
theorem tabInv_fold {t : Array E} {F : List E → E} {n : ℕ} {acc : List E} (hF : Affine F)
    (h : TabInv t F n acc) (hlt : acc.length < n) (c : E) :
    TabInv (foldPairsA c t) F n (acc ++ [c]) := by
  have hm : n - acc.length = n - (acc.length + 1) + 1 := by omega
  have hsz : (foldPairsA c t).size = 2 ^ (n - (acc.length + 1)) := by
    rw [foldPairsA, Array.size_ofFn, h.2.1, hm, pow_succ]; omega
  rw [TabInv, List.length_append, List.length_singleton]
  refine ⟨by omega, hsz, fun u hu ↦ ?_⟩
  rw [getD_foldPairsA _ _ (by rw [h.2.1, hm, pow_succ]; omega), List.append_assoc,
    List.singleton_append, tabInv_split hF h hlt hu]
  ring

/-- An affine function of a table's next coordinate, summed over the rest. -/
theorem tabInv_full {t : Array E} {F : List E → E} {n : ℕ} {acc : List E}
    (h : TabInv t F n acc) (hn : acc.length = n) : t.getD 0 0 = F acc := by
  have := h.2.2 0 (by rw [hn, Nat.sub_self]; norm_num)
  rw [this, hn, Nat.sub_self]
  simp [bitsE]

/-! ## Coefficient lists -/

theorem polyEval_nil' (x : E) : polyEval [] x = 0 := rfl

theorem polyEval_cons' (c : E) (l : List E) (x : E) : polyEval (c :: l) x = polyEval l x * x + c :=
  rfl

theorem polyEval_addCoeffs : ∀ (a b : List E), a.length = b.length → ∀ x,
    polyEval (addCoeffs a b) x = polyEval a x + polyEval b x
  | [], [], _, x => by simp [addCoeffs, polyEval_nil']
  | c :: a, d :: b, h, x => by
    have ih := polyEval_addCoeffs a b (by simpa using h) x
    simp only [addCoeffs, List.zipWith_cons_cons] at ih ⊢
    rw [polyEval_cons', ih, polyEval_cons', polyEval_cons']
    ring
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

theorem length_addCoeffs (a b : List E) : (addCoeffs a b).length = min a.length b.length := by
  simp [addCoeffs]

theorem polyEval_replicate_zero : ∀ (k : ℕ) (x : E), polyEval (List.replicate k 0) x = 0
  | 0, _ => rfl
  | k + 1, x => by
    rw [List.replicate_succ, polyEval_cons', polyEval_replicate_zero k x]; ring

/-- **A sum of coefficient lists evaluates as the sum.** -/
theorem polyEval_sumCoeffs (k n : ℕ) (v : ℕ → List E) (hv : ∀ i < n, (v i).length = k) (x : E) :
    (sumCoeffs k n v).length = k ∧
      polyEval (sumCoeffs k n v) x = ∑ i ∈ range n, polyEval (v i) x := by
  unfold sumCoeffs
  induction n with
  | zero => simp [polyEval_replicate_zero]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi ↦ hv i (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hl : (v n).length = k := hv n (by omega)
    refine ⟨by rw [length_addCoeffs, h1, hl, min_self], ?_⟩
    rw [polyEval_addCoeffs _ _ (by rw [h1, hl]), h2, Finset.sum_range_succ]

theorem polyEval_scaleCoeffs (s : E) (a : List E) (x : E) :
    polyEval (scaleCoeffs s a) x = s * polyEval a x := by
  induction a with
  | nil => simp [scaleCoeffs, polyEval_nil']
  | cons c a ih =>
    simp only [scaleCoeffs, List.map_cons] at ih ⊢
    rw [polyEval_cons', ih, polyEval_cons']
    ring

theorem length_scaleCoeffs (s : E) (a : List E) : (scaleCoeffs s a).length = a.length := by
  simp [scaleCoeffs]

/-! ## Bits -/

theorem ite_bitE (b : Bool) (w : E) : (if b = true then w else 0) = w * bitE b := by
  cases b <;> simp

theorem testBit_packBits (f : ℕ → Bool) : ∀ (n i : ℕ),
    (packBits f n).testBit i = (decide (i < n) && f i)
  | 0, i => by simp [packBits]
  | n + 1, i => by
    rw [packBits, Nat.testBit_or, testBit_packBits f n i]
    split_ifs with hf
    · rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : i < n
      · have h2 : ¬ n = i := by omega
        have h3 : i < n + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : n = i
        · subst h2; simp [hf]
        · have h3 : ¬ i < n + 1 := by omega
          simp [h1, h2, h3]
    · rw [Nat.zero_testBit, Bool.or_false]
      by_cases h1 : i < n
      · have h3 : i < n + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : i = n
        · subst h2; simp [hf]
        · have h3 : ¬ i < n + 1 := by omega
          simp [h1, h3]

theorem packBits_lt (f : ℕ → Bool) : ∀ n, packBits f n < 2 ^ n
  | 0 => by simp [packBits]
  | n + 1 => by
    rw [packBits]
    refine Nat.or_lt_two_pow ((packBits_lt f n).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by omega))) ?_
    split_ifs
    · rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    · positivity

theorem testBit_mod_256 (m : ℕ) {t : ℕ} (ht : t < 8) : (m % 256).testBit t = m.testBit t := by
  rw [show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]
  simp [ht]

theorem testBit_div_256 (m : ℕ) {t : ℕ} (ht : t < 8) :
    (m / 256 % 256).testBit t = m.testBit (8 + t) := by
  rw [testBit_mod_256 _ ht, show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_div_two_pow, Nat.add_comm]

theorem testBit_shift_mod (m k : ℕ) {t : ℕ} (ht : t < 8) :
    ((m >>> (8 * k)) % 256).testBit t = m.testBit (8 * k + t) := by
  rw [testBit_mod_256 _ ht, Nat.testBit_shiftRight]

theorem foldl_cond_sum (p : ℕ → Prop) [DecidablePred p] (v : ℕ → E) (n : ℕ) (a : E) :
    (List.range n).foldl (fun acc t ↦ if p t then acc + v t else acc) a =
      a + ∑ t ∈ range n, if p t then v t else 0 :=
  foldl_range_sum _ _ (fun acc t ↦ by split_ifs <;> simp) n a

/-- **A byte table's entry** is the sum of the values the byte selects. -/
theorem byteSums_getD (v : ℕ → E) {b : ℕ} (hb : b < 256) :
    (byteSums v).getD b 0 = ∑ t ∈ range 8, if b.testBit t then v t else 0 := by
  rw [byteSums, array_getD_ofFn_lt _ hb]
  simp only
  rw [foldl_cond_sum (fun t ↦ b.testBit t = true), zero_add]

/-- **A word's bits against the weights `v(64·l + ·)`**, by eight byte tables. -/
theorem wordDot_laneTabs (v : ℕ → E) (l word : ℕ) :
    wordDot (laneTabs v l) word = ∑ b ∈ range 64, if word.testBit b then v (64 * l + b) else 0 := by
  rw [wordDot, sumRange_eq, show 64 = 8 * 8 from rfl, Finset.sum_range_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_range.1 hk
  rw [laneTabs, array_getD_ofFn_lt _ hk', byteSums_getD _ (Nat.mod_lt _ (by norm_num))]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [testBit_shift_mod _ _ (Finset.mem_range.1 ht), add_assoc]

theorem modify_getD' (a : Array E) (i c : ℕ) (f : E → E) :
    (a.modify i f).getD c 0 = if i = c ∧ c < a.size then f (a.getD c 0) else a.getD c 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h1 : i = c
  · subst h1
    by_cases h2 : i < a.size
    · simp [h2]
    · simp [h2]
  · simp [h1]

/-- **`addBits`**: `x` added at the set bits below `n`. -/
theorem addBits_getD (x : E) (g : ℕ) : ∀ (n : ℕ) (acc : Array E),
    (addBits x g n acc).size = acc.size ∧ ∀ c, (addBits x g n acc).getD c 0 =
      acc.getD c 0 + if c < n ∧ c < acc.size ∧ g.testBit c = true then x else 0
  | 0, acc => ⟨rfl, fun c ↦ by simp [addBits]⟩
  | n + 1, acc => by
    let acc' := if g.testBit n then acc.modify n (· + x) else acc
    have hsz : acc'.size = acc.size := by
      simp only [acc']; split <;> simp
    have hget : ∀ c, acc'.getD c 0 =
        acc.getD c 0 + if c = n ∧ c < acc.size ∧ g.testBit c = true then x else 0 := by
      intro c
      simp only [acc']
      split_ifs with h1 h2 h2
      · rw [modify_getD', ite_eq_left ⟨h2.1.symm, h2.2.1⟩]
      · rw [modify_getD']
        by_cases h3 : n = c ∧ c < acc.size
        · exact absurd ⟨h3.1.symm, h3.2, h3.1 ▸ h1⟩ h2
        · rw [ite_eq_right h3, add_zero]
      · exact absurd (h2.1 ▸ h2.2.2) (by simp [h1])
      · rw [add_zero]
    obtain ⟨h1, h2⟩ := addBits_getD x g n acc'
    refine ⟨h1.trans hsz, fun c ↦ ?_⟩
    show (addBits x g n acc').getD c 0 = _
    rw [h2, hget, hsz, add_assoc]
    congr 1
    by_cases hc : c < n + 1 ∧ c < acc.size ∧ g.testBit c = true
    · rw [ite_eq_left hc]
      by_cases hcn : c = n
      · rw [ite_eq_left ⟨hcn, hc.2⟩, ite_eq_right (fun h ↦ absurd h.1 (by omega)), add_zero]
      · rw [ite_eq_right (fun h ↦ hcn h.1),
          ite_eq_left ⟨Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hc.1) hcn, hc.2⟩, zero_add]
    · rw [ite_eq_right hc,
        ite_eq_right (fun (h : c = n ∧ c < acc.size ∧ g.testBit c = true) ↦
          hc ⟨by rw [h.1]; exact Nat.lt_succ_self n, h.2⟩),
        ite_eq_right (fun (h : c < n ∧ c < acc.size ∧ g.testBit c = true) ↦
          hc ⟨Nat.lt_succ_of_lt h.1, h.2⟩), add_zero]

/-- A loop of `addBits` from zeros: entry `c` is the sum of the `x i` whose `g i` has bit `c`. -/
theorem foldl_addBits (n k : ℕ) (x : ℕ → E) (g : ℕ → ℕ) :
    ((List.range n).foldl (fun acc i ↦ addBits (x i) (g i) k acc) (Array.replicate k 0)).size = k ∧
      ∀ c < k, ((List.range n).foldl (fun acc i ↦ addBits (x i) (g i) k acc)
        (Array.replicate k 0)).getD c 0 =
        ∑ i ∈ range n, if (g i).testBit c then x i else 0 := by
  induction n with
  | zero =>
    refine ⟨by simp, fun c hc ↦ ?_⟩
    simp [Array.getD_eq_getD_getElem?, hc]
  | succ n ih =>
    obtain ⟨hs, hg⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨h1, h2⟩ := addBits_getD (x n) (g n) k
      ((List.range n).foldl (fun acc i ↦ addBits (x i) (g i) k acc) (Array.replicate k 0))
    refine ⟨h1.trans hs, fun c hc ↦ ?_⟩
    rw [h2, hg c hc, hs, Finset.sum_range_succ]
    congr 1
    by_cases hb : (g n).testBit c = true
    · rw [ite_eq_left ⟨hc, hc, hb⟩, ite_eq_left hb]
    · rw [ite_eq_right (fun h ↦ hb h.2.2), ite_eq_right hb]

end
end LeanVM.Prover.KeccakGkr

end

-- LeanVM/Prover/Keccak/Rounds.lean
section

/-!
# Rounds

* `corr_sumcheckBy_lt`: the stateful sumcheck makes the specification's moves, the invariant asked
  of the rounds still to come only (`pre.length < n`), the rounds counted;
* `corr_sampleN`: the challenges drawn have the length asked;
* `OpenInv`: an opening's state lists, per pair, two folded tables of affine families `F z`,
  `G z`; `polyEval_openRound`: its round polynomial is
  `scale · Σ_z Σ_u F z (pre ++ x :: u)·G z (pre ++ x :: u)`; `openInv_fold`.
-/

namespace LeanVM.Prover.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Verifier Iop LeanVM.Protocol.KeccakGkr Finset
  Common.Parameters
open Snark.SumcheckComplete (coeffsOf hSumcheck)

@[expose] public section

/-- Two results related. -/
theorem corr_ret {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    Corr R (Script.ret a) (Script.ret b) := h

/-- **The stateful sumcheck over at most `n` rounds** makes the specification's moves, given the
invariant along the rounds before the `n`-th. -/
theorem corr_sumcheckBy_lt {σ : Type} (count : ℕ) (hc : 1 ≤ count) (hc' : count ≤ 2 ^ 128)
    (claimOf : List E → E) (round : σ → List E) (fold : σ → E → σ) (Inv : List E → σ → Prop)
    (n : ℕ)
    (hround : ∀ pre st, Inv pre st → pre.length < n →
      (round st).length = count ∧ ∀ x, polyEval (round st) x = claimOf (pre ++ [x]))
    (hfold : ∀ pre st c, Inv pre st → pre.length < n → Inv (pre ++ [c]) (fold st c)) :
    ∀ (modes : List (Option E)) (pre : List E) (st : σ), Inv pre st →
      pre.length + modes.length ≤ n →
      Corr (fun a b ↦ a.1 = b.1 ∧ Inv (pre ++ a.1) a.2 ∧ b.2 = claimOf (pre ++ b.1) ∧
          a.1.length = modes.length)
        (sumcheckBy round fold modes st) (hSumcheck count claimOf modes pre)
  | [], pre, st, h, _ => by
    exact corr_ret ⟨rfl, by simpa using h, by simp, rfl⟩
  | mode :: modes, pre, st, h, hn => by
    have hlt : pre.length < n := by simp at hn; omega
    obtain ⟨hlen, hev⟩ := hround pre st h hlt
    have hco : coeffsOf (count - 1) (fun x ↦ claimOf (pre ++ [x])) = round st :=
      coeffsOf_eq (by omega) (by omega) hev
    simp only [sumcheckBy, hSumcheck, hco, ← wire_eq, Script.bind_assoc', roundGrind_eq hlen]
    refine Corr.bind_same _ fun _ ↦ Corr.bind_same _ fun _ ↦ Corr.bind_same _ fun c ↦ ?_
    refine Corr.bind (fun a b hab ↦ ?_) _ _
      (corr_sumcheckBy_lt count hc hc' claimOf round fold Inv n hround hfold modes (pre ++ [c])
        (fold st c) (hfold pre st c h hlt) (by simp at hn ⊢; omega))
    obtain ⟨h1, h2, h3, h4⟩ := hab
    simp only [Corr, List.append_assoc, List.singleton_append] at h2 h3 ⊢
    exact ⟨by rw [h1], h2, h3, by simp [h4]⟩

/-- The challenges drawn. -/
theorem corr_sampleN : ∀ n : ℕ,
    Corr (fun a b ↦ a = b ∧ a.length = n) (Script.sampleN n) (Script.sampleN n)
  | 0 => corr_ret ⟨rfl, rfl⟩
  | n + 1 => by
    show Corr _ (Script.sampleE.bind fun x ↦ (Script.sampleN n).bind fun xs ↦ .ret (x :: xs))
      (Script.sampleE.bind fun x ↦ (Script.sampleN n).bind fun xs ↦ .ret (x :: xs))
    refine Corr.bind_same _ fun x ↦ Corr.bind (fun a b h ↦ ?_) _ _ (corr_sampleN n)
    obtain ⟨rfl, h⟩ := h
    exact corr_ret ⟨rfl, by simp [h]⟩

/-- Equal lists sent, then related continuations. -/
theorem corr_sendList {α β : Type} {S : α → β → Prop} {l l' : List E} (h : l = l')
    {f : Unit → Script α} {g : Unit → Script β} (hk : Corr S (f ()) (g ())) :
    Corr S ((Script.sendList l).bind f) ((Script.sendList l').bind g) := by
  subst h
  exact Corr.bind_same _ fun _ ↦ hk

/-- Equal scalars sent, then related continuations. -/
theorem corr_sendE {α β : Type} {S : α → β → Prop} {x x' : E} (h : x = x')
    {f : Unit → Script α} {g : Unit → Script β} (hk : Corr S (f ()) (g ())) :
    Corr S ((Script.sendE x).bind f) ((Script.sendE x').bind g) := by
  subst h
  exact Corr.bind_same _ fun _ ↦ hk

/-! ## Sums of products of folded tables -/

/-- An opening's state: scale `sc`, `m` pairs of tables, pair `z` folded tables of `F z`, `G z`
over `n` coordinates at the challenges `pre`. -/
def OpenInv (sc : E) (m n : ℕ) (F G : ℕ → List E → E) (pre : List E) (st : OpenState) : Prop :=
  st.scale = sc ∧ st.pairs.length = m ∧ ∀ z < m,
    TabInv (st.pairs.getD z (#[], #[])).1 (F z) n pre ∧
      TabInv (st.pairs.getD z (#[], #[])).2 (G z) n pre

theorem length_prodCoeffs (a b : Array E) : (prodCoeffs a b).length = 3 :=
  (polyEval_sumCoeffs 3 _ _ (fun _ _ ↦ rfl) 0).1

theorem polyEval_prodCoeffs (a b : Array E) (x : E) :
    polyEval (prodCoeffs a b) x = ∑ u ∈ range (a.size / 2),
      (a.getD (2 * u) 0 + x * (a.getD (2 * u) 0 + a.getD (2 * u + 1) 0)) *
        (b.getD (2 * u) 0 + x * (b.getD (2 * u) 0 + b.getD (2 * u + 1) 0)) := by
  rw [prodCoeffs, (polyEval_sumCoeffs 3 _ _ (fun _ _ ↦ rfl) x).2]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [polyEval_cons', polyEval_nil']
  ring

theorem polyEval_foldl_pairs (x : E) : ∀ (L : List (Array E × Array E)) (acc : List E),
    acc.length = 3 →
    (L.foldl (fun acc p ↦ addCoeffs acc (prodCoeffs p.1 p.2)) acc).length = 3 ∧
      polyEval (L.foldl (fun acc p ↦ addCoeffs acc (prodCoeffs p.1 p.2)) acc) x =
        polyEval acc x + ∑ z ∈ range L.length,
          polyEval (prodCoeffs (L.getD z (#[], #[])).1 (L.getD z (#[], #[])).2) x
  | [], acc, h => ⟨h, by simp⟩
  | p :: L, acc, h => by
    rw [List.foldl_cons]
    have hl : (addCoeffs acc (prodCoeffs p.1 p.2)).length = 3 := by
      rw [length_addCoeffs, h, length_prodCoeffs, min_self]
    obtain ⟨h1, h2⟩ := polyEval_foldl_pairs x L _ hl
    refine ⟨h1, ?_⟩
    rw [h2, polyEval_addCoeffs _ _ (by rw [h, length_prodCoeffs]), List.length_cons,
      Finset.sum_range_succ', add_assoc]
    congr 1
    rw [add_comm]
    rfl

/-- **An opening round's polynomial.** -/
theorem polyEval_openRound {sc : E} {m n : ℕ} {F G : ℕ → List E → E}
    (hF : ∀ z, Affine (F z)) (hG : ∀ z, Affine (G z)) {pre : List E} {st : OpenState}
    (h : OpenInv sc m n F G pre st) (hlt : pre.length < n) :
    (openRound st).length = 3 ∧ ∀ x, polyEval (openRound st) x =
      sc * ∑ z ∈ range m, ∑ u ∈ range (2 ^ (n - (pre.length + 1))),
        F z (pre ++ x :: bitsE u (n - (pre.length + 1))) *
          G z (pre ++ x :: bitsE u (n - (pre.length + 1))) := by
  obtain ⟨hsc, hm, hz⟩ := h
  have hlen := (polyEval_foldl_pairs 0 st.pairs (List.replicate 3 0) (by simp)).1
  refine ⟨by rw [openRound, length_scaleCoeffs, hlen], fun x ↦ ?_⟩
  rw [openRound, polyEval_scaleCoeffs, hsc,
    (polyEval_foldl_pairs x st.pairs (List.replicate 3 0) (by simp)).2, polyEval_replicate_zero,
    zero_add, hm]
  congr 1
  refine Finset.sum_congr rfl fun z hzm ↦ ?_
  obtain ⟨h1, h2⟩ := hz z (Finset.mem_range.1 hzm)
  have hsz : (st.pairs.getD z (#[], #[])).1.size / 2 = 2 ^ (n - (pre.length + 1)) := by
    rw [h1.2.1, show n - pre.length = n - (pre.length + 1) + 1 by omega, pow_succ]; omega
  rw [polyEval_prodCoeffs, hsz]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [tabInv_split (hF z) h1 hlt (Finset.mem_range.1 hu),
    tabInv_split (hG z) h2 hlt (Finset.mem_range.1 hu)]

theorem openInv_fold {sc : E} {m n : ℕ} {F G : ℕ → List E → E}
    (hF : ∀ z, Affine (F z)) (hG : ∀ z, Affine (G z)) {pre : List E} {st : OpenState}
    (h : OpenInv sc m n F G pre st) (hlt : pre.length < n) (c : E) :
    OpenInv sc m n F G (pre ++ [c]) (openFold st c) := by
  obtain ⟨hsc, hm, hz⟩ := h
  refine ⟨hsc, by simp [openFold, hm], fun z hzm ↦ ?_⟩
  have hget : (openFold st c).pairs.getD z (#[], #[]) =
      (foldPairsA c (st.pairs.getD z (#[], #[])).1, foldPairsA c (st.pairs.getD z (#[], #[])).2) := by
    simp [openFold, List.getD_eq_getElem?_getD, hm, hzm]
  rw [hget]
  exact ⟨tabInv_fold (hF z) (hz z hzm).1 hlt c, tabInv_fold (hG z) (hz z hzm).2 hlt c⟩

end
end LeanVM.Prover.KeccakGkr

end

-- LeanVM/Prover/Keccak/States.lean
section

/-!
# The bits entering χ

`packMasks col' P (11 - d) z` lists, per position `j`, the sixteen instances' bits of `L` of the
states `11 - d` rounds into the segment: bit `i` of entry `j` is `Lb (stAt T P z i) j` for
`T = statesAt (P + 4) col (d + 1)`, the states layer `d` of the specification reads
(`testBit_layerMasks`), when the column `col'` agrees with `col` on the words the states read.
-/

namespace LeanVM.Prover.KeccakGkr

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
  Common Common.Parameters

@[expose] public section

/-- `col'` agrees with `col` on `q_keccak`'s `2^(P + 10)` words. -/
def ColAgree (P : ℕ) (col' col : ℕ → K) : Prop := ∀ n < 2 ^ (P + 10), col' n = col n

theorem pow_P10 (P : ℕ) : 2 ^ (P + 10) = 2 ^ (P + 4) * 64 := by
  rw [show P + 10 = (P + 4) + 6 by ring, pow_add]; norm_num

theorem slot_lt {P x o : ℕ} (hx : x < 2 ^ (P + 4)) (ho : o < 64) :
    x + 2 ^ (P + 4) * o < 2 ^ (P + 10) := by
  rw [pow_P10]
  have := Nat.mul_le_mul_left (2 ^ (P + 4)) (show o ≤ 63 by omega)
  have : 2 ^ (P + 4) * 64 = 2 ^ (P + 4) * 63 + 2 ^ (P + 4) := by ring
  omega

theorem inStateOf_eq {P : ℕ} {col' col : ℕ → K} (hcol : ColAgree P col' col) {m x : ℕ}
    (hm : m < 2) (hx : x < 2 ^ (P + 4)) : inStateOf col' (P + 4) m x = LeanVM.Protocol.KeccakGkr.inState (P + 4) col m x := by
  unfold inStateOf LeanVM.Protocol.KeccakGkr.inState
  congr 1
  funext l
  rw [hcol _ (slot_lt hx (by omega))]

theorem bitOf_linearOf (a : KeccakState) {j : ℕ} (hj : j < 1600) :
    bitOf (linearOf a) j = Lb (sbit a) j := by
  show sbit (Stage.rhoPi (Stage.theta a)) j = _
  rw [Stage.sbit_rhoPi _ hj, Stage.sbit_theta _ rhoPiSrc_lt]
  rfl

/-- **The masks are the bits entering χ.** -/
theorem testBit_packMasks {P : ℕ} {col' col : ℕ → K} (hcol : ColAgree P col' col) {d z i j : ℕ}
    (hd : d < 12) (hz : z < 2 ^ (P + 1)) (hi : i < 16) (hj : j < 1600) :
    ((packMasks col' P (11 - d) z).getD j 0).testBit i =
      Lb (stAt (statesAt (P + 4) col (d + 1)) P z i) j := by
  have hm : z / 2 ^ P < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    rw [pow_succ] at hz
    linarith
  have hy : z % 2 ^ P < 2 ^ P := Nat.mod_lt _ (by positivity)
  have hx : i + 16 * (z % 2 ^ P) < 2 ^ (P + 4) := by
    rw [pow_add]
    omega
  rw [packMasks, array_getD_ofFn_lt _ hj, testBit_packBits, decide_eq_true hi, Bool.true_and,
    array_getD_ofFn_lt _ hi, bitOf_linearOf _ hj, inStateOf_eq hcol hm hx, stAt]
  unfold statesAt
  rw [show 12 - (d + 1) = 11 - d by omega]
  rfl

theorem testBit_layerMasks {P : ℕ} {col' col : ℕ → K} (hcol : ColAgree P col' col) {d z i j : ℕ}
    (hd : d < 12) (hz : z < 2 ^ (P + 1)) (hi : i < 16) (hj : j < 1600) :
    (((layerMasks col' P (11 - d)).getD z #[]).getD j 0).testBit i =
      Lb (stAt (statesAt (P + 4) col (d + 1)) P z i) j := by
  rw [layerMasks, array_getD_ofFn_lt _ hz]
  exact testBit_packMasks hcol hd hz hi hj

end
end LeanVM.Prover.KeccakGkr

end

-- LeanVM/Prover/Keccak/Open.lean
section

/-!
# The openings

* `slotWords_getD`: the slot words at `inst` are the specification's step extensions;
* `corr_openOut`: the outputs' slot rounds on the slot weights and the slot words make the moves
  of `hSumcheck 3 (Fo …)`;
* `phiTable_getD`, `sliceTable_getD`: the claim restricted to an instance (`PhiI`) and the
  slices at a point (`sliceMle`), by byte tables and bit loops;
* `corr_input`: **the inputs' opening makes the moves of `hInput`**.
-/

namespace LeanVM.Prover.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Verifier Iop LeanVM.Protocol.KeccakGkr Finset
  Common.Parameters
open Snark.SumcheckComplete (hSumcheck)

@[expose] public section

theorem hOpen_eq (F : List E → E) : hOpen F = hSumcheck 3 F (List.replicate 6 none) [] := by
  unfold hOpen
  rw [Script.bind_eq, Script.bind_ret]

theorem headD_getD {α : Type} (l : List α) (d : α) : l.headD d = l.getD 0 d := by
  cases l <;> rfl

/-- A table listing `F` on the cube. -/
theorem tabInv_of (t : Array E) (F : List E → E) (n : ℕ) (hsz : t.size = 2 ^ n)
    (h : ∀ u < 2 ^ n, t.getD u 0 = F (bitsE u n)) : TabInv t F n [] :=
  ⟨by simp, by simpa using hsz, fun u hu ↦ by simpa using h u (by simpa using hu)⟩

theorem cubeSum_snoc (φ : List E → E) (n : ℕ) (pre : List E) (x : E) :
    cubeSum φ n (pre ++ [x]) = ∑ u ∈ range (2 ^ (n - (pre.length + 1))),
      φ (pre ++ x :: bitsE u (n - (pre.length + 1))) := by
  simp [cubeSum, List.append_assoc]

/-! ## The outputs -/

variable {P : ℕ} {col' col : ℕ → K}

theorem slotWords_getD (hcol : ColAgree P col' col) {inst : List E} (hi : inst.length = P + 4)
    {o : ℕ} (ho : o < 64) :
    (slotWords col' (P + 4) inst).getD o 0 =
      stepMle (P + 4) inst (fun x ↦ col (x + 2 ^ (P + 4) * o)) := by
  rw [slotWords, array_getD_ofFn_lt _ ho, sumRange_eq, stepMle]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' := Finset.mem_range.1 hx
  rw [eqTable_getD_lt _ (by rw [hi]; exact hx'), hcol _ (slot_lt hx' ho)]

/-- **The outputs' slot rounds make the moves of `hSumcheck 3 (Fo …)`.** -/
theorem corr_openOut (hcol : ColAgree P col' col) {inst segment lanesPt : List E}
    (hi : inst.length = P + 4) (hs : segment.length = 1) (hl : lanesPt.length = 5) :
    Corr (fun a b ↦ a.1 = b.1 ∧
        OpenInv 1 1 6 (fun _ ↦ Wo segment lanesPt) (fun _ ↦ Qo (P + 4) col inst) a.1 a.2 ∧
        b.2 = Fo (P + 4) col inst segment lanesPt b.1 ∧ a.1.length = 6)
      (sumcheckBy openRound openFold (List.replicate 6 none)
        ⟨1, [(Array.ofFn (n := 64) fun o ↦ if 25 ≤ o.val ∧ o.val < 50 then
            (eqKernel segment).getD 0 0 * (eqKernel lanesPt).getD (o.val - 25) 0 else 0,
          slotWords col' (P + 4) inst)]⟩)
      (hSumcheck 3 (Fo (P + 4) col inst segment lanesPt) (List.replicate 6 none) []) := by
  have hF : ∀ _ : ℕ, Affine (Wo segment lanesPt) := fun _ ↦
    affine_mle (2 ^ 6) fun o ↦ slotW (eqKernel segment) (firstWeights lanesPt) 1 1 o 0
  have hG : ∀ _ : ℕ, Affine (Qo (P + 4) col inst) := fun _ ↦
    affine_mle (2 ^ 6) fun o ↦ stepMle (P + 4) inst (fun x ↦ col (x + 2 ^ (P + 4) * o))
  refine Corr.mono (fun a b h ↦ ?_) _ _ (corr_sumcheckBy_lt 3 (by norm_num) (by norm_num) _
    openRound openFold
    (OpenInv 1 1 6 (fun _ ↦ Wo segment lanesPt) (fun _ ↦ Qo (P + 4) col inst)) 6
    (fun pre st h hlt ↦ ⟨(polyEval_openRound hF hG h hlt).1, fun x ↦ ?_⟩)
    (fun pre st c h hlt ↦ openInv_fold hF hG h hlt c) _ [] _ ⟨rfl, rfl, fun z hz ↦ ?_⟩
    (by simp))
  · obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [List.nil_append] at h2 h3
    exact ⟨h1, h2, h3, by simpa using h4⟩
  · rw [(polyEval_openRound hF hG h hlt).2, Fo, cubeSum_snoc, Finset.sum_range_one, one_mul]
  · have hz0 : z = 0 := by omega
    subst hz0
    refine ⟨tabInv_of _ _ 6 (by simp) fun u hu ↦ ?_, tabInv_of _ _ 6 (by simp [slotWords])
      fun u hu ↦ ?_⟩
    · show (Array.ofFn (n := 64) fun o ↦ if 25 ≤ o.val ∧ o.val < 50 then
          (eqKernel segment).getD 0 0 * (eqKernel lanesPt).getD (o.val - 25) 0 else 0).getD u 0 = _
      beta_reduce
      rw [array_getD_ofFn_lt _ hu, Wo, sum_eqAt_bitsE hu, slotW_out hs hl]
      simp only
      split_ifs with h
      · rw [eqKernel_getD, eqKernel_getD, hs, hl, ite_eq_left (by norm_num),
          ite_eq_left (by omega)]
      · rfl
    · show (slotWords col' (P + 4) inst).getD u 0 = _
      beta_reduce
      rw [slotWords_getD hcol hi hu, Qo, sum_eqAt_bitsE hu]

/-! ## The inputs -/

theorem phiTable_getD (hcol : ColAgree P col' col) (claim : KeccakClaim)
    (hpt : claim.point.length = P + 1) {i : ℕ} (hi : i < 16) :
    (phiTable col' P claim).getD i 0 = PhiI P col claim i := by
  rw [phiTable, array_getD_ofFn_lt _ hi, sumRange_eq, PhiI]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  have hm : z / 2 ^ P < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    rw [pow_succ] at hz'
    linarith
  have hy : z % 2 ^ P < 2 ^ P := Nat.mod_lt _ (by positivity)
  have hx : i + 16 * (z % 2 ^ P) < 2 ^ (P + 4) := by rw [pow_add]; omega
  rw [eqTable_getD_lt _ (by rw [hpt]; exact hz'), sumRange_eq]
  refine congrArg (eqAt claim.point z * ·) ?_
  rw [show 1600 = 25 * 64 from rfl, Finset.sum_range_mul]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [array_getD_ofFn_lt _ hl', wordDot_laneTabs]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb' := Finset.mem_range.1 hb
  have hj : 64 * l + b < 1600 := by omega
  rw [stAt, statesAt_12 P col _ _ hj, show (64 * l + b) / 64 = l by omega,
    show (64 * l + b) % 64 = b by omega, array_getD_toArray, ite_bitE,
    hcol _ (slot_lt hx (show 25 * (z / 2 ^ P) + l < 64 by omega)), BitVec.testBit_toNat]

theorem sliceTable_getD (hcol : ColAgree P col' col) {a : List E} (ha : a.length = P + 4)
    {o z : ℕ} (ho : o < 64) (hz : z < 64) :
    ((sliceTable col' (P + 4) a).getD o #[]).getD z 0 = sliceMle P col a o z := by
  rw [sliceTable, array_getD_ofFn_lt _ ho]
  rw [(foldl_addBits (2 ^ (P + 4)) 64 (fun x ↦ (eqTable a).getD x 0)
    (fun x ↦ (col' (x + 2 ^ (P + 4) * o)).toBitVec.toNat)).2 z hz, sliceMle]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' := Finset.mem_range.1 hx
  rw [eqTable_getD_lt _ (by rw [ha]; exact hx'), ite_bitE, hcol _ (slot_lt hx' ho),
    BitVec.testBit_toNat]

theorem slotWeightOf_eq (segs w : List E) (first count o z : ℕ) :
    slotWeightOf segs w.toArray first count o z = slotW segs w first count o z := by
  simp only [slotWeightOf, slotW, array_getD_toArray]

/-- **The inputs' opening makes the moves of `hInput`.** -/
theorem corr_input (hcol : ColAgree P col' col) (claim : KeccakClaim)
    (hshape : ClaimShape P claim) (outs : List ColumnClaim) :
    Corr (fun _ _ ↦ True) (inputProve col' P claim) (hInput P col claim outs) := by
  have hF : ∀ _ : ℕ, Affine (MuT claim.mu) := fun _ ↦ affine_mle (2 ^ 4) fun i ↦ claim.mu.getD i 0
  have hG : ∀ _ : ℕ, Affine (PhiT P col claim) := fun _ ↦
    affine_mle (2 ^ 4) fun i ↦ PhiI P col claim i
  unfold inputProve hInput
  simp only [Script.bind_eq, Script.ret_bind, hOpen_eq]
  refine Corr.bind (fun y y' hy ↦ ?_) _ _ (corr_sumcheckBy_lt 3 (by norm_num) (by norm_num)
    (Fl P col claim) openRound openFold
    (OpenInv 1 1 4 (fun _ ↦ MuT claim.mu) (fun _ ↦ PhiT P col claim)) 4
    (fun pre st h hlt ↦ ⟨(polyEval_openRound hF hG h hlt).1, fun x ↦ by
      rw [(polyEval_openRound hF hG h hlt).2, Fl, cubeSum_snoc, Finset.sum_range_one, one_mul]⟩)
    (fun pre st c h hlt ↦ openInv_fold hF hG h hlt c) _ [] _ ⟨rfl, rfl, fun z hz ↦ ?_⟩
    (by simp))
  · obtain ⟨h1, h2, h3, h4⟩ := hy
    simp only [List.nil_append] at h2 h3
    have hlow : y.1.length = 4 := by simpa using h4
    have hmu : (y.2.pairs.headD (#[], #[])).1.getD 0 0 = MuT claim.mu y.1 := by
      rw [headD_getD]; exact tabInv_full (h2.2.2 0 (by norm_num)).1 hlow
    have ha : (y.1 ++ claim.point.take P).length = P + 4 := by
      simp [hlow, hshape.2.1]; omega
    have hF' : ∀ z, Affine (Ws P claim z) := fun z ↦
      affine_mle (2 ^ 6) fun o ↦ slotW (eqKernel (claim.point.drop P)) claim.weights 0 2 o z
    have hG' : ∀ z, Affine (Qs P col (y.1 ++ claim.point.take P) z) := fun z ↦
      affine_mle (2 ^ 6) fun o ↦ sliceMle P col (y.1 ++ claim.point.take P) o z
    rw [hmu, ← h1]
    refine Corr.bind (fun x x' hx ↦ ?_) _ _ (corr_sumcheckBy_lt 3 (by norm_num) (by norm_num)
      (Fs P col claim y.1) openRound openFold
      (OpenInv (MuT claim.mu y.1) 64 6 (fun z ↦ Ws P claim z)
        (fun z ↦ Qs P col (y.1 ++ claim.point.take P) z)) 6
      (fun pre st h hlt ↦ ⟨(polyEval_openRound hF' hG' h hlt).1, fun x ↦ by
        rw [(polyEval_openRound hF' hG' h hlt).2, Fs, cubeSum_snoc, Finset.sum_comm,
          Finset.mul_sum]⟩)
      (fun pre st c h hlt ↦ openInv_fold hF' hG' h hlt c) _ [] _
      ⟨rfl, by simp, fun z hz ↦ ?_⟩ (by simp))
    · obtain ⟨h1', h2', h3', h4'⟩ := hx
      simp only [List.nil_append] at h2' h3'
      have hx6 : x.1.length = 6 := by simpa using h4'
      have hsl : x.2.pairs.map (fun p ↦ p.2.getD 0 0) =
          slicesOf P col (y.1 ++ claim.point.take P) x'.1 := by
        refine List.ext_getElem (by rw [List.length_map, h2'.2.1, slicesOf_length])
          fun z hz₁ hz₂ ↦ ?_
        have hz : z < 64 := by simpa [h2'.2.1] using hz₁
        rw [List.getElem_map, ← List.getD_eq_getElem _ (#[], #[]) (by simpa using hz₁),
          ← List.getD_eq_getElem _ 0 hz₂, slicesOf_getD _ _ _ _ hz, ← h1',
          tabInv_full (h2'.2.2 z hz).2 hx6]
      rw [← Script.bind_ret (Script.sendList (x.2.pairs.map fun p ↦ p.2.getD 0 0))]
      exact corr_sendList hsl trivial
    · rw [List.getD_map_range _ hz]
      refine ⟨tabInv_of _ _ 6 (by simp) fun o ho ↦ ?_, tabInv_of _ _ 6 (by simp) fun o ho ↦ ?_⟩
      · beta_reduce
        rw [array_getD_ofFn_lt _ ho, Ws, sum_eqAt_bitsE ho, slotWeightOf_eq]
        rfl
      · beta_reduce
        rw [array_getD_ofFn_lt _ ho, Qs, sum_eqAt_bitsE ho, sliceTable_getD hcol ha ho hz]
  · have hz0 : z = 0 := by omega
    subst hz0
    refine ⟨tabInv_of _ _ 4 (by simp) fun i hi ↦ ?_, tabInv_of _ _ 4 (by simp [phiTable])
      fun i hi ↦ ?_⟩
    · show (Array.ofFn (n := 16) fun i ↦ claim.mu.getD i.val 0).getD i 0 = _
      beta_reduce
      rw [array_getD_ofFn_lt _ hi, MuT, sum_eqAt_bitsE hi]
    · show (phiTable col' P claim).getD i 0 = _
      beta_reduce
      rw [phiTable_getD hcol claim hshape.2.1 hi, PhiT, sum_eqAt_bitsE hi]

end
end LeanVM.Prover.KeccakGkr

end

-- LeanVM/Prover/Keccak/Pack.lean
section

/-!
# The pack and segment rounds

`PackInv T P s r acc st`: after the challenges `acc`, the state's table lists the packs' states
at `s` extended multilinearly, its first coordinates bound to `acc`:
`st.get z j = Ŝ_j(acc ++ z)` (`Shat`), and the coordinates of `r` still to come.

* `packInv_start`: the table built from the masks and the instance weights;
* `packRound_eval`: the round polynomial evaluates as `FP r (acc ++ [x])`;
* `packInv_fold`: the fold keeps the invariant;
* `corr_pack`: **the rounds make the moves of `hPack (FP T P s w r)`**, ending with the same
  challenges.
-/

namespace LeanVM.Prover.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Verifier Iop LeanVM.Protocol.KeccakGkr Finset
  Common.Parameters
open Snark.SumcheckComplete (coeffsOf)

@[expose] public section

variable (T : States) (P : ℕ) (s : E) (w r : List E)

/-- The pack rounds' invariant after the challenges `acc`. -/
def PackInv (acc : List E) (st : PackState) : Prop :=
  acc.length ≤ P + 1 ∧ st.rest = r.drop acc.length ∧
    ∀ z < 2 ^ (P + 1 - acc.length), ∀ j < 1600,
      st.get z j = Shat T P s j (acc ++ bitsE z (P + 1 - acc.length))

theorem affine_Shat (j : ℕ) : Affine (Shat T P s j) :=
  affine_mle (2 ^ (P + 1)) fun z ↦ Shat0 T P s z j

theorem polyEval_chiCoeffs (κ w l0 d0 l1 d1 l2 d2 x : E) :
    polyEval (chiCoeffs κ w l0 d0 l1 d1 l2 d2) x =
      w * (κ * (l0 + x * d0) + (κ + (l1 + x * d1)) * (l2 + x * d2)) := by
  simp only [chiCoeffs, polyEval_cons', polyEval_nil']
  ring

variable {T P s w r}

/-- The rows `2z`, `2z + 1` give the next coordinate's values. -/
theorem packInv_row {acc : List E} {st : PackState} (h : PackInv T P s r acc st)
    (hlt : acc.length < P + 1) {z : ℕ} (hz : z < 2 ^ (P + 1 - (acc.length + 1))) {j : ℕ}
    (hj : j < 1600) (x : E) :
    Shat T P s j (acc ++ x :: bitsE z (P + 1 - (acc.length + 1))) =
      st.get (2 * z) j + x * (st.get (2 * z) j + st.get (2 * z + 1) j) := by
  have hm : P + 1 - (acc.length + 1) + 1 = P + 1 - acc.length := by omega
  have h2 : 2 * z + 1 < 2 ^ (P + 1 - acc.length) := by rw [← hm, pow_succ]; omega
  rw [affine_bitsE (affine_Shat T P s j), hm, ← h.2.2 _ (by omega) j hj, ← h.2.2 _ h2 j hj]

theorem length_packRound (κ : E) (wA : Array E) (st : PackState) :
    (packRound κ wA st).length = 3 := by
  rw [packRound]
  exact (polyEval_sumCoeffs 3 _ _ (fun _ _ ↦ by
    rw [length_scaleCoeffs]; exact (polyEval_sumCoeffs 3 _ _ (fun _ _ ↦ rfl) 0).1) 0).1

/-- **A pack round's polynomial** evaluates as the specification's family. -/
theorem packRound_eval (hr : r.length = P + 1) {acc : List E} {st : PackState}
    (h : PackInv T P s r acc st) (hlt : acc.length < P + 1) (x : E) :
    polyEval (packRound (kappaAt s) w.toArray st) x = FP T P s w r (acc ++ [x]) := by
  have hrest := h.2.1
  have hrl : st.rest.length - 1 = P + 1 - (acc.length + 1) := by
    rw [hrest, List.length_drop, hr]; omega
  have htail : st.rest.tail = r.drop (acc.length + 1) := by rw [hrest, List.tail_drop]
  have hdl : (r.drop (acc.length + 1)).length = P + 1 - (acc.length + 1) := by
    rw [List.length_drop, hr]
  rw [packRound]
  simp only
  rw [(polyEval_sumCoeffs 3 _ _ (fun _ _ ↦ by
    rw [length_scaleCoeffs]; exact (polyEval_sumCoeffs 3 _ _ (fun _ _ ↦ rfl) 0).1) x).2, hrl, FP,
    List.length_append, List.length_singleton]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  rw [polyEval_scaleCoeffs, (polyEval_sumCoeffs 3 _ _ (fun _ _ ↦ rfl) x).2, htail,
    eqTable_getD_lt _ (by rw [hdl]; exact hz'), gt]
  refine congrArg (eqAt (r.drop (acc.length + 1)) z * ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
  have hj' := Finset.mem_range.1 hj
  have h1 := keccakAlong_lt 1 hj'
  have h2 := keccakAlong_lt 2 hj'
  rw [polyEval_chiCoeffs, array_getD_toArray]
  simp only [array_getD_ofFn_lt _ hj', array_getD_ofFn_lt _ h1, array_getD_ofFn_lt _ h2,
    List.append_assoc, List.singleton_append]
  rw [packInv_row h hlt hz' hj', packInv_row h hlt hz' h1, packInv_row h hlt hz' h2]

/-- **The fold keeps the invariant.** -/
theorem packInv_fold (hr : r.length = P + 1) {acc : List E} {st : PackState}
    (h : PackInv T P s r acc st) (hlt : acc.length < P + 1) (c : E) :
    PackInv T P s r (acc ++ [c]) (packFold st c) := by
  have hrest := h.2.1
  have hrl : st.rest.length - 1 = P + 1 - (acc.length + 1) := by
    rw [hrest, List.length_drop, hr]; omega
  refine ⟨by simp; omega, by simp [packFold, hrest, List.tail_drop], fun z hz j hj ↦ ?_⟩
  simp only [List.length_append, List.length_singleton] at hz ⊢
  show ((Array.ofFn (n := 2 ^ (st.rest.length - 1)) fun z ↦ Array.ofFn (n := 1600) fun j ↦
      st.get (2 * z.val) j.val + c * (st.get (2 * z.val) j.val + st.get (2 * z.val + 1) j.val)).getD
      z #[]).getD j 0 = _
  rw [array_getD_ofFn_lt _ (by rw [hrl]; exact hz), array_getD_ofFn_lt _ hj, List.append_assoc,
    List.singleton_append, packInv_row h hlt hz hj]

/-- **The pack rounds make the moves of `hPack`**, and end with its challenges. -/
theorem corr_pack (hr : r.length = P + 1) : ∀ (rs acc : List E) (st : PackState),
    PackInv T P s r acc st → st.rest = rs →
    Corr (fun a b ↦ b = a.1 ∧ a.1.length = rs.length ∧
        PackInv T P s r (acc ++ a.1) a.2)
      (sumcheckBy (packRound (kappaAt s) w.toArray) packFold (rs.map some) st)
      (hPack (FP T P s w r) rs acc)
  | [], acc, st, h, _ => by
    exact corr_ret ⟨rfl, rfl, by simpa using h⟩
  | rk :: rs, acc, st, h, hrs => by
    have hlt : acc.length < P + 1 := by
      have h1 := h.2.1
      rw [hrs] at h1
      by_contra hc
      rw [List.drop_eq_nil_of_le (by omega)] at h1
      exact List.cons_ne_nil _ _ h1
    have hco : coeffsOf 2 (fun x ↦ FP T P s w r (acc ++ [x])) =
        packRound (kappaAt s) w.toArray st :=
      coeffsOf_eq (length_packRound _ _ _) (by norm_num) fun x ↦ packRound_eval hr h hlt x
    simp only [List.map_cons, sumcheckBy, hPack, hco, ← wire_eq, Script.bind_assoc',
      roundGrind_eq (length_packRound _ _ _)]
    refine Corr.bind_same _ fun _ ↦ Corr.bind_same _ fun _ ↦ Corr.bind_same _ fun c ↦ ?_
    refine Corr.bind (fun a b hab ↦ ?_) _ _ (corr_pack hr rs (acc ++ [c]) (packFold st c)
      (packInv_fold hr h hlt c) (by simp [packFold, hrs]))
    obtain ⟨h1, h2, h3⟩ := hab
    exact corr_ret ⟨by rw [h1], by simp [h2], by simpa using h3⟩

/-- **The table before the pack rounds**: the packs' states at `s` from the masks. -/
theorem packInv_start {col' col : ℕ → K} (hcol : ColAgree P col' col) {d : ℕ} (hd : d < 12)
    (s : E) (point : List E) :
    PackInv (statesAt (P + 4) col (d + 1)) P s point []
      (packStart (layerMasks col' P (11 - d)) (keccakInstanceWeights s) point) := by
  refine ⟨by simp, by simp [packStart], fun z hz j hj ↦ ?_⟩
  simp only [List.length_nil, Nat.sub_zero, List.nil_append] at hz ⊢
  rw [Shat_bitsE _ _ _ _ hz, Shat0]
  show shatAt _ _ _ z j = _
  rw [shatAt, byteSums_getD _ (Nat.mod_lt _ (by norm_num)),
    byteSums_getD _ (Nat.mod_lt _ (by norm_num)),
    show 16 = 8 + 8 from rfl, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' := Finset.mem_range.1 ht
    rw [testBit_mod_256 _ ht', testBit_layerMasks hcol hd hz (by omega) hj, array_getD_toArray,
      keccakInstanceWeights_getD _ (by omega), ite_bitE, mul_comm]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' := Finset.mem_range.1 ht
    rw [testBit_div_256 _ ht', testBit_layerMasks hcol hd hz (by omega) hj, array_getD_toArray,
      keccakInstanceWeights_getD _ (by omega), ite_bitE, mul_comm]

end
end LeanVM.Prover.KeccakGkr

end

-- LeanVM/Prover/Keccak/Position.lean
section

/-!
# The position rounds

`PosInv T P s w c pre st`: the four tables of `st` are the folded tables of `T_0, T_1, T_2`
(`Tk T P s c k`, the packs' states at the pack point `c`, `k` columns along) and of the position
weights (`Wt w`) over the `11` position bits, at the challenges `pre`.

* `posInv_start`: the tables from the last pack row;
* `posRound_eval`: the round polynomial evaluates as `FX T P s w c (pre ++ [x])`;
* `corr_pos`: **the rounds make the moves of `hSumcheck 4 (FX …)`**, ending in tables whose
  entries are `T_0, T_1, T_2` at the position point (`posInv_full`).
-/

namespace LeanVM.Prover.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Verifier Iop LeanVM.Protocol.KeccakGkr Finset
  Common.Parameters
open Snark.SumcheckComplete (hSumcheck)

@[expose] public section

theorem affine_Tk (T : States) (P : ℕ) (s : E) (c : List E) (k : ℕ) : Affine (Tk T P s c k) :=
  affine_mle 1600 fun j ↦ Shat T P s (keccakAlong j k) c

theorem affine_Wt (w : List E) : Affine (Wt w) := affine_mle 1600 fun j ↦ w.getD j 0

/-- The position rounds' invariant at the challenges `pre`. -/
def PosInv (T : States) (P : ℕ) (s : E) (w c : List E) (pre : List E) (st : PosState) : Prop :=
  TabInv st.t0 (Tk T P s c 0) 11 pre ∧ TabInv st.t1 (Tk T P s c 1) 11 pre ∧
    TabInv st.t2 (Tk T P s c 2) 11 pre ∧ TabInv st.wt (Wt w) 11 pre

variable {T : States} {P : ℕ} {s : E} {w c : List E}

theorem polyEval_posCoeffs (κ wl wd l0 d0 l1 d1 l2 d2 x : E) :
    polyEval (posCoeffs κ wl wd l0 d0 l1 d1 l2 d2) x =
      (wl + x * wd) * (κ * (l0 + x * d0) + (κ + (l1 + x * d1)) * (l2 + x * d2)) := by
  simp only [posCoeffs, polyEval_cons', polyEval_nil']
  ring

theorem length_posRound (κ : E) (st : PosState) : (posRound κ st).length = 4 := by
  rw [posRound]
  exact (polyEval_sumCoeffs 4 _ _ (fun _ _ ↦ rfl) 0).1

/-- **A position round's polynomial** evaluates as the specification's family. -/
theorem posRound_eval {pre : List E} {st : PosState} (h : PosInv T P s w c pre st)
    (hlt : pre.length < 11) (x : E) :
    polyEval (posRound (kappaAt s) st) x = FX T P s w c (pre ++ [x]) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hsz : st.t0.size / 2 = 2 ^ (11 - (pre.length + 1)) := by
    rw [h0.2.1, show 11 - pre.length = 11 - (pre.length + 1) + 1 by omega, pow_succ]; omega
  rw [posRound, (polyEval_sumCoeffs 4 _ _ (fun _ _ ↦ rfl) x).2, FX,
    List.length_append, List.length_singleton, hsz]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := Finset.mem_range.1 hu
  rw [polyEval_posCoeffs, phi, List.append_assoc, List.singleton_append,
    tabInv_split (affine_Wt w) h3 hlt hu', tabInv_split (affine_Tk T P s c 0) h0 hlt hu',
    tabInv_split (affine_Tk T P s c 1) h1 hlt hu', tabInv_split (affine_Tk T P s c 2) h2 hlt hu']

theorem posInv_fold {pre : List E} {st : PosState} (h : PosInv T P s w c pre st)
    (hlt : pre.length < 11) (r : E) : PosInv T P s w c (pre ++ [r]) (posFold st r) :=
  ⟨tabInv_fold (affine_Tk T P s c 0) h.1 hlt r, tabInv_fold (affine_Tk T P s c 1) h.2.1 hlt r,
    tabInv_fold (affine_Tk T P s c 2) h.2.2.1 hlt r, tabInv_fold (affine_Wt w) h.2.2.2 hlt r⟩

theorem tabInv_start (F : List E → E) (f : ℕ → E) (hF : ∀ u < 2048, F (bitsE u 11) = f u) :
    TabInv (Array.ofFn (n := 2048) fun u ↦ f u.val) F 11 [] := by
  refine ⟨by simp, by simp, fun u hu ↦ ?_⟩
  simp only [List.length_nil, Nat.sub_zero, List.nil_append] at hu ⊢
  rw [array_getD_ofFn_lt _ (by simpa using hu), hF u (by simpa using hu)]

/-- **The tables before the position rounds**, from the last pack row. -/
theorem posInv_start {r acc : List E} {stP : PackState} (hpk : PackInv T P s r acc stP)
    (hacc : acc.length = P + 1) : PosInv T P s w acc [] (posStart (stP.get 0) w.toArray) := by
  have hrow : ∀ j < 1600, stP.get 0 j = Shat T P s j acc := by
    intro j hj
    have := hpk.2.2 0 (by rw [hacc, Nat.sub_self]; norm_num) j hj
    rw [this, hacc, Nat.sub_self]
    simp [bitsE]
  have hT : ∀ k, ∀ u < 2048, Tk T P s acc k (bitsE u 11) =
      if u < 1600 then Shat T P s (keccakAlong u k) acc else 0 :=
    fun k u hu ↦ by rw [Tk]; exact sum1600_bitsE (show u < 2 ^ 11 from hu) _
  dsimp only [PosInv, posStart]
  refine ⟨tabInv_start _ (fun u ↦ if u < 1600 then stP.get 0 u else 0) fun u hu ↦ ?_,
    tabInv_start _ (fun u ↦ if u < 1600 then stP.get 0 (keccakAlong u 1) else 0) fun u hu ↦ ?_,
    tabInv_start _ (fun u ↦ if u < 1600 then stP.get 0 (keccakAlong u 2) else 0) fun u hu ↦ ?_,
    tabInv_start _ (fun u ↦ if u < 1600 then w.toArray.getD u 0 else 0) fun u hu ↦ ?_⟩
  · rw [hT 0 u hu]
    split_ifs with h
    · rw [keccakAlong_zero h, hrow u h]
    · rfl
  · rw [hT 1 u hu]
    split_ifs with h
    · rw [hrow _ (keccakAlong_lt 1 h)]
    · rfl
  · rw [hT 2 u hu]
    split_ifs with h
    · rw [hrow _ (keccakAlong_lt 2 h)]
    · rfl
  · rw [Wt, sum1600_bitsE (show u < 2 ^ 11 from hu)]
    split_ifs with h
    · rw [array_getD_toArray]
    · rfl

/-- **The position rounds make the moves of `hSumcheck 4 (FX …)`.** -/
theorem corr_pos {r acc : List E} {stP : PackState} (hpk : PackInv T P s r acc stP)
    (hacc : acc.length = P + 1) :
    Corr (fun a b ↦ a.1 = b.1 ∧ PosInv T P s w acc a.1 a.2 ∧
        b.2 = FX T P s w acc b.1 ∧ a.1.length = 11)
      (sumcheckBy (posRound (kappaAt s)) posFold (List.replicate keccakLocalBits none)
        (posStart (stP.get 0) w.toArray))
      (hSumcheck 4 (FX T P s w acc) (List.replicate keccakLocalBits none) []) := by
  refine Corr.mono (fun a b h ↦ ?_) _ _ (corr_sumcheckBy_lt 4 (by norm_num) (by norm_num)
    (FX T P s w acc) (posRound (kappaAt s)) posFold (PosInv T P s w acc) 11
    (fun pre st h hlt ↦ ⟨length_posRound _ _, fun x ↦ posRound_eval h hlt x⟩)
    (fun pre st r h hlt ↦ posInv_fold h hlt r) _ [] _ (posInv_start hpk hacc)
    (by simp [keccakLocalBits]))
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [List.nil_append] at h2 h3
  exact ⟨h1, h2, h3, by simpa [keccakLocalBits] using h4⟩

/-- The tables' entries after the eleven rounds. -/
theorem posInv_full {pre : List E} {st : PosState} (h : PosInv T P s w c pre st)
    (hl : pre.length = 11) :
    st.t0.getD 0 0 = Tk T P s c 0 pre ∧ st.t1.getD 0 0 = Tk T P s c 1 pre ∧
      st.t2.getD 0 0 = Tk T P s c 2 pre :=
  ⟨tabInv_full h.1 hl, tabInv_full h.2.1 hl, tabInv_full h.2.2.1 hl⟩

end
end LeanVM.Prover.KeccakGkr

end

-- LeanVM/Prover/Keccak/Product.lean
section

/-!
# The product polynomial

* `bitE_embedMask`: the embedding of a mask by byte tables is the sum of the embeddings of its
  bits, coefficient by coefficient; `embSum_eq`: so the specification's `Σ_i b_i·emb_i` (`SP`,
  and `kP` at the full mask) is the binary polynomial of `embedMask`;
* `testBit_clmul`: the carry-less product is `mulGF2` on bit lists; `coeff_Gterm`: χ's product
  `Gterm` has the bits of `chiProduct` as coefficients;
* `gCoeffs_eq`: **`gCoeffs` of the masks is `gList (Gpoly T P point w)`**.
-/

namespace LeanVM.Prover.KeccakGkr

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
  Common.Parameters
open Polynomial

@[expose] public section

/-! ## Embeddings -/

theorem bitE_foldl_xor (p : ℕ → Bool) (v : ℕ → ℕ) (c : ℕ) : ∀ (n a : ℕ),
    bitE (((List.range n).foldl (fun acc t ↦ if p t then acc ^^^ v t else acc) a).testBit c) =
      bitE (a.testBit c) + ∑ t ∈ range n, bitE (p t && (v t).testBit c)
  | 0, a => by simp
  | n + 1, a => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, ← add_assoc, ← bitE_foldl_xor p v c n a]
    split_ifs with h
    · rw [Nat.testBit_xor, bitE_xor, h, Bool.true_and]
    · rw [Bool.not_eq_true] at h
      rw [h, Bool.false_and, bitE_false, add_zero]

theorem bitE_embedByte (off b c : ℕ) :
    bitE ((embedByte off b).testBit c) =
      ∑ t ∈ range 8, bitE (b.testBit t && (rmfeEmbed.getD (off + t) 0).testBit c) := by
  rw [embedByte, bitE_foldl_xor, Nat.zero_testBit, bitE_false, zero_add]

/-- **The embedding of a mask**, coefficient by coefficient: `Σ_{i ∈ mask} emb_i`. -/
theorem bitE_embedMask (m c : ℕ) :
    bitE ((embedMask m).testBit c) =
      ∑ i ∈ range 16, bitE (m.testBit i && (rmfeEmbed.getD i 0).testBit c) := by
  rw [embedMask, Nat.testBit_xor, bitE_xor, embedLow, embedHigh,
    array_getD_ofFn_lt _ (Nat.mod_lt _ (by norm_num)),
    array_getD_ofFn_lt _ (Nat.mod_lt _ (by norm_num)), bitE_embedByte, bitE_embedByte,
    show 16 = 8 + 8 from rfl, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [testBit_mod_256 _ (Finset.mem_range.1 ht), zero_add]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [testBit_div_256 _ (Finset.mem_range.1 ht)]

theorem bitE_eq_zero {b : Bool} (h : bitE b = 0) : b = false := by
  cases b
  · rfl
  · exact absurd h one_ne_zero

theorem rmfeEmbed_lt (i : ℕ) : rmfeEmbed.getD i 0 < 2 ^ 24 := by
  rw [rmfeEmbed_eq]
  by_cases hi : i < 16
  · revert i; decide
  · rw [List.getD_eq_default _ _ (by simp [embedLit]; omega)]; norm_num

theorem embedMask_lt (m : ℕ) : embedMask m < 2 ^ 24 := by
  refine Nat.lt_pow_two_of_testBit _ fun c hc ↦ bitE_eq_zero ?_
  rw [bitE_embedMask]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Nat.testBit_eq_false_of_lt
      ((rmfeEmbed_lt i).trans_le (Nat.pow_le_pow_right (by norm_num) hc)),
    Bool.and_false, bitE_false]

theorem coeff_polyOfBits_bitsFrom (n k c : ℕ) :
    (polyOfBits (bitsFrom n k)).coeff c = bitE (decide (c < k) && n.testBit c) := by
  rw [coeff_polyOfBits, bitsFrom_getD]

/-- **A combination of the embeddings with `0/1` weights** is the binary polynomial of the
mask's embedding. -/
theorem embSum_eq (b : ℕ → Bool) (m : ℕ) (hm : ∀ i < 16, m.testBit i = b i) :
    ∑ i ∈ range 16, C (bitE (b i)) * embP i = polyOfBits (bitsFrom (embedMask m) 24) := by
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun c ↦ ?_
  rw [finsetSum_coeff, coeff_polyOfBits_bitsFrom]
  simp only [coeff_C_mul, embP_coeff]
  by_cases hc : c < 24
  · simp only [hc, ite_true, decide_true, Bool.true_and]
    rw [bitE_embedMask]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hm i (Finset.mem_range.1 hi), bitE_and]
  · simp [hc]

theorem kP_eq : kP = polyOfBits (bitsFrom kappaBits 24) :=
  embSum_eq (fun _ ↦ true) 0xFFFF (by decide)

theorem polyOfBits_bitsFrom_xor (a b k : ℕ) :
    polyOfBits (bitsFrom a k) + polyOfBits (bitsFrom b k) = polyOfBits (bitsFrom (a ^^^ b) k) := by
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun c ↦ ?_
  rw [coeff_add, coeff_polyOfBits_bitsFrom, coeff_polyOfBits_bitsFrom, coeff_polyOfBits_bitsFrom,
    Nat.testBit_xor]
  by_cases hc : c < k
  · simp only [hc, decide_true, Bool.true_and, bitE_xor]
  · simp [hc]

/-! ## Carry-less products -/

theorem xorL_getD : ∀ (A B : List Bool) (c : ℕ),
    (xorL A B).getD c false = (A.getD c false ^^ B.getD c false)
  | [], B, c => by simp [xorL]
  | x :: xs, [], c => by simp [xorL]
  | x :: xs, y :: ys, 0 => by simp [xorL]
  | x :: xs, y :: ys, c + 1 => by
    rw [xorL, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, xorL_getD xs ys c]

theorem testBit_clmul (B : List Bool) (b : ℕ) (hB : ∀ c, B.getD c false = b.testBit c) :
    ∀ (k a c : ℕ), (mulGF2 (bitsFrom a k) B).getD c false = (clmul k a b).testBit c
  | 0, a, c => by simp [bitsFrom, mulGF2, clmul]
  | k + 1, a, c => by
    rw [bitsFrom, mulGF2, xorL_getD, clmul, Nat.testBit_xor]
    congr 1
    · split_ifs with h1 h2 h2
      · exact hB c
      · simp at h1; exact absurd h1 h2
      · simp at h1; omega
      · simp
    · cases c with
      | zero => simp
      | succ c =>
        rw [List.getD_cons_succ, testBit_clmul B b hB k (a / 2) c, Nat.testBit_shiftLeft]
        simp

theorem bitsFrom_getD_lt {b k : ℕ} (hb : b < 2 ^ k) (c : ℕ) :
    (bitsFrom b k).getD c false = b.testBit c := by
  rw [bitsFrom_getD]
  by_cases hc : c < k
  · simp [hc]
  · rw [Nat.testBit_eq_false_of_lt (hb.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp

theorem coeff_mul_embed (a b : ℕ) (hb : b < 2 ^ 24) (c : ℕ) :
    (polyOfBits (bitsFrom a 24) * polyOfBits (bitsFrom b 24)).coeff c =
      bitE ((clmul 24 a b).testBit c) := by
  rw [← polyOfBits_mulGF2, coeff_polyOfBits,
    testBit_clmul (bitsFrom b 24) b (bitsFrom_getD_lt hb) 24 a c]

/-- **χ's product** has the bits of `chiProduct` as coefficients. -/
theorem coeff_Gterm {T : States} {P z j : ℕ} {m0 m1 m2 : ℕ}
    (h0 : ∀ i < 16, m0.testBit i = Lb (stAt T P z i) j)
    (h1 : ∀ i < 16, m1.testBit i = Lb (stAt T P z i) (keccakAlong j 1))
    (h2 : ∀ i < 16, m2.testBit i = Lb (stAt T P z i) (keccakAlong j 2)) (c : ℕ) :
    (Gterm T P z j).coeff c =
      bitE ((chiProduct (embedMask m0) (embedMask m1) (embedMask m2)).testBit c) := by
  have hs0 : SP T P z j = polyOfBits (bitsFrom (embedMask m0) 24) := embSum_eq _ _ h0
  have hs1 : SP T P z (keccakAlong j 1) = polyOfBits (bitsFrom (embedMask m1) 24) :=
    embSum_eq _ _ h1
  have hs2 : SP T P z (keccakAlong j 2) = polyOfBits (bitsFrom (embedMask m2) 24) :=
    embSum_eq _ _ h2
  rw [Gterm, hs0, hs1, hs2, kP_eq, polyOfBits_bitsFrom_xor, coeff_add,
    coeff_mul_embed _ _ (embedMask_lt _), coeff_mul_embed _ _ (embedMask_lt _), chiProduct,
    Nat.testBit_xor, bitE_xor]

/-! ## The coefficients -/

/-- A loop of rows: entry `c` of the result is `Σ_z f z c`. -/
theorem foldl_rows (k : ℕ) (f : ℕ → ℕ → E) (step : Array E → ℕ → Array E)
    (hstep : ∀ G z, step G z = Array.ofFn (n := k) fun c ↦ G.getD c.val 0 + f z c.val) :
    ∀ n, ∀ c < k, ((List.range n).foldl step (Array.replicate k 0)).getD c 0 =
      ∑ z ∈ range n, f z c
  | 0, c, hc => by simp [Array.getD_eq_getD_getElem?, hc]
  | n + 1, c, hc => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hstep,
      array_getD_ofFn_lt _ hc, foldl_rows k f step hstep n c hc, Finset.sum_range_succ]

theorem array_getD_map {α : Type} (a : Array α) (f : α → ℕ) {j : ℕ} (hj : j < a.size) (d : α) :
    (a.map f).getD j 0 = f (a.getD j d) := by
  simp [Array.getD_eq_getD_getElem?, hj]

theorem packMasks_size (col : ℕ → K) (P e z : ℕ) : (packMasks col P e z).size = 1600 := by
  simp [packMasks]

theorem gPack_getD (w : Array E) (S : Array ℕ) {c : ℕ} (hc : c < 47) :
    (gPack (weightTabs w) S).getD c 0 = ∑ j ∈ range 1600,
      if (chiProduct (S.getD j 0) (S.getD (keccakAlong j 1) 0)
        (S.getD (keccakAlong j 2) 0)).testBit c then w.getD j 0 else 0 := by
  rw [gPack, array_getD_ofFn_lt _ hc, sumRange_eq, show 1600 = 200 * 8 from rfl, Finset.sum_range_mul]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hq' := Finset.mem_range.1 hq
  rw [weightTabs, array_getD_ofFn_lt _ hq', byteSums_getD _ (packBits_lt _ 8)]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' := Finset.mem_range.1 ht
  rw [testBit_packBits, decide_eq_true ht', Bool.true_and, array_getD_ofFn_lt _ (by omega)]

/-- `Gpoly`'s coefficients, for any inner bound: at `1600` the kernel would unfold the sum. -/
theorem coeff_Gpoly_range (N : ℕ) (T : States) (P : ℕ) (point w : List E) (c : ℕ) :
    (∑ z ∈ range (2 ^ (P + 1)), C (eqAt point z) *
      ∑ j ∈ range N, C (w.getD j 0) * Gterm T P z j).coeff c =
      ∑ z ∈ range (2 ^ (P + 1)),
        eqAt point z * ∑ j ∈ range N, w.getD j 0 * (Gterm T P z j).coeff c := by
  simp only [finsetSum_coeff, coeff_C_mul]

theorem coeff_Gpoly (T : States) (P : ℕ) (point w : List E) (c : ℕ) :
    (Gpoly T P point w).coeff c = ∑ z ∈ range (2 ^ (P + 1)),
      eqAt point z * ∑ j ∈ range 1600, w.getD j 0 * (Gterm T P z j).coeff c := by
  unfold Gpoly
  exact coeff_Gpoly_range 1600 T P point w c

/-- **`G`'s coefficients.** -/
theorem gCoeffs_eq {P : ℕ} {col' col : ℕ → K} (hcol : ColAgree P col' col) {d : ℕ} (hd : d < 12)
    {point : List E} (hpt : point.length = P + 1) (w : List E) :
    gCoeffs P (layerMasks col' P (11 - d)) point w =
      gList (Gpoly (statesAt (P + 4) col (d + 1)) P point w) := by
  let T := statesAt (P + 4) col (d + 1)
  have hG : ∀ c < 47, ((List.range (2 ^ (P + 1))).foldl (fun G z ↦
      let gz := gPack (weightTabs w.toArray)
        (((layerMasks col' P (11 - d)).getD z #[]).map embedMask)
      let e := (eqTable point).getD z 0
      Array.ofFn (n := 47) fun c ↦ G.getD c.val 0 + e * gz.getD c.val 0)
      (Array.replicate 47 0)).getD c 0 = (Gpoly T P point w).coeff c := by
    intro c hc
    rw [foldl_rows 47 (fun z c ↦ (eqTable point).getD z 0 * (gPack (weightTabs w.toArray)
      (((layerMasks col' P (11 - d)).getD z #[]).map embedMask)).getD c 0) _ (fun _ _ ↦ rfl)
      _ c hc]
    rw [coeff_Gpoly]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz' := Finset.mem_range.1 hz
    rw [eqTable_getD_lt _ (by rw [hpt]; exact hz'), gPack_getD _ _ hc]
    refine congrArg (eqAt point z * ·) ?_
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    have hrow : ((layerMasks col' P (11 - d)).getD z #[]).size = 1600 := by
      rw [layerMasks, array_getD_ofFn_lt _ hz', packMasks_size]
    have hS : ∀ j' < 1600, (((layerMasks col' P (11 - d)).getD z #[]).map embedMask).getD j' 0 =
        embedMask (((layerMasks col' P (11 - d)).getD z #[]).getD j' 0) :=
      fun j' hj'' ↦ array_getD_map _ _ (by rw [hrow]; exact hj'') 0
    rw [hS j hj', hS _ (keccakAlong_lt 1 hj'), hS _ (keccakAlong_lt 2 hj'), ite_bitE,
      array_getD_toArray, coeff_Gterm (T := T)
        (fun i hi ↦ testBit_layerMasks hcol hd hz' hi hj')
        (fun i hi ↦ testBit_layerMasks hcol hd hz' hi (keccakAlong_lt 1 hj'))
        (fun i hi ↦ testBit_layerMasks hcol hd hz' hi (keccakAlong_lt 2 hj'))]
  refine List.ext_getElem (by rw [gList_length]; simp [gCoeffs]) fun c h₁ h₂ ↦ ?_
  have hc : c < 47 := by simpa [gCoeffs] using h₁
  rw [← List.getD_eq_getElem _ 0 h₂, gList_getD _ hc, ← hG c hc]
  simp [gCoeffs]

end
end LeanVM.Prover.KeccakGkr

end

-- LeanVM/Prover/Keccak/Layer.lean
section

/-!
# The layers

`corr_layer`: on a column agreeing with the specification's on `q_keccak`'s words and a claim of
the layer's shape, `layerProve col' P d claim` makes the moves of
`hLayer (statesAt (P + 4) col (d + 1)) P claim` and returns the same claim: `G`'s coefficients
(`gCoeffs_eq`), the pack rounds (`corr_pack`), the position rounds (`corr_pos`), the `t` values
from the folded tables (`posInv_full`), the next weights (`batchWeights_eq`). `corr_layers`: the
twelve layers.
-/

namespace LeanVM.Prover.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset Common.Parameters

@[expose] public section

theorem batchWeights_eq (p : List E) (beta : E) : batchWeights p beta = batchW p beta := by
  simp only [batchWeights, batchW, eqTable_eq, array_getD_toArray]

/-- **A layer makes the moves of `hLayer`**, and returns its claim. -/
theorem corr_layer {P : ℕ} {col' col : ℕ → K} (hcol : ColAgree P col' col) {d : ℕ} (hd : d < 12)
    (claim : KeccakClaim) (hshape : ClaimShape P claim) :
    Corr (fun a b ↦ a = b ∧ ClaimShape P a) (layerProve col' P d claim)
      (hLayer (statesAt (P + 4) col (d + 1)) P claim) := by
  unfold layerProve hLayer
  simp only [Script.bind_eq, Script.ret_bind]
  rw [gCoeffs_eq hcol hd hshape.2.1]
  refine Corr.bind_same _ fun _ ↦ Corr.bind_same _ fun s ↦ ?_
  rw [kappa_eq s]
  refine Corr.bind (fun a b hab ↦ ?_) _ _ (corr_pack (T := statesAt (P + 4) col (d + 1))
    (w := claim.weights) hshape.2.1 claim.point [] _ (packInv_start hcol hd s claim.point) rfl)
  obtain ⟨hb, hl, hinv⟩ := hab
  rw [List.nil_append] at hinv
  have hacc : a.1.length = P + 1 := by rw [hl, hshape.2.1]
  rw [hb]
  refine Corr.bind (fun a2 b2 hab2 ↦ ?_) _ _ (corr_pos (w := claim.weights) hinv hacc)
  obtain ⟨h1, h2, h3, h4⟩ := hab2
  obtain ⟨t0, t1, t2⟩ := posInv_full h2 h4
  refine corr_sendList (by rw [t0, t1, t2, h1]) ?_
  refine Corr.bind_same _ fun _ ↦ Corr.bind_same _ fun b ↦ ?_
  refine corr_ret ⟨?_, keccakInstanceWeights_length s, hacc, keccakLinearTranspose_length _⟩
  rw [t0, t1, t2, h1, batchWeights_eq]

/-- **The layers make the moves of `hLayers`.** -/
theorem corr_layers {P : ℕ} {col' col : ℕ → K} (hcol : ColAgree P col' col) :
    ∀ (n d : ℕ), d + n = 12 → ∀ claim, ClaimShape P claim →
      Corr (fun a b ↦ a = b ∧ ClaimShape P a) (layersProve col' P (List.range' d n) claim)
        (hLayers P col (List.range' d n) claim)
  | 0, _, _, _, h => corr_ret ⟨rfl, h⟩
  | n + 1, d, hd, claim, h => by
    rw [List.range'_succ]
    show Corr _ ((layerProve col' P d claim).bind fun c ↦
        layersProve col' P (List.range' (d + 1) n) c)
      ((hLayer (statesAt (P + 4) col (d + 1)) P claim).bind fun c ↦
        hLayers P col (List.range' (d + 1) n) c)
    refine Corr.bind (fun a b hab ↦ ?_) _ _ (corr_layer hcol (by omega) claim h)
    obtain ⟨rfl, hs⟩ := hab
    exact corr_layers hcol n (d + 1) (by omega) a hs

end
end LeanVM.Prover.KeccakGkr

end

-- Executable/Prover/Keccak/Reduction.lean
section

/-!
# The reduction

`corr_keccak`: on a column `col'` agreeing with `col` on `q_keccak`'s `2^(P + 10)` words and a
point `inst` of `P + 4` coordinates, `keccakProve col' P inst output` makes the moves of
`hKeccak P col inst output`: `committed` from the slot words
(`committed_eq`), the layers (`corr_layers`), the outputs' opening (`corr_openOut`) and word, the
inputs' opening (`corr_input`).
-/

namespace LeanVM.Prover.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Verifier Iop LeanVM.Protocol.KeccakGkr Finset
  Common.Parameters

@[expose] public section

variable {P : ℕ} {col' col : ℕ → K}

theorem eqKernel_getD_lt (pt : List E) {w : ℕ} (hw : w < 2 ^ pt.length) :
    (eqKernel pt).getD w 0 = eqAt pt w := by
  rw [eqKernel_getD, ite_eq_left hw]

/-- The honest `committed` from the slot words. -/
theorem committed_eq (hcol : ColAgree P col' col) {inst segment lanesPt : List E}
    (hi : inst.length = P + 4) (hs : segment.length = 1) (hl : lanesPt.length = 5) :
    (eqKernel segment).getD 0 0 * sumRange 25 (fun l ↦ (eqKernel lanesPt).getD l 0 *
      (slotWords col' (P + 4) inst).getD (25 + l) 0) = committedOf P col inst segment lanesPt := by
  rw [committedOf, eqKernel_getD_lt _ (by rw [hs]; norm_num), sumRange_eq]
  refine congrArg (eqAt segment 0 * ·) (Finset.sum_congr rfl fun l hl' ↦ ?_)
  have hl'' := Finset.mem_range.1 hl'
  rw [eqKernel_getD_lt _ (by rw [hl]; norm_num; omega), slotWords_getD hcol hi (by omega), midMle]

theorem keccakFirstClaim_eq (inst segment lanesPt output : List E) (committed : E) :
    keccakFirstClaim inst segment lanesPt output committed =
      firstClaim inst segment lanesPt output committed := rfl

/-- **The reduction makes the moves of `hKeccak`.** -/
theorem corr_keccak (hcol : ColAgree P col' col) {inst : List E} (hi : inst.length = P + 4)
    (output : List E) :
    Corr (fun _ _ ↦ True) (keccakProve col' P inst output) (hKeccak P col inst output) := by
  unfold keccakProve hKeccak
  rw [show Common.Grinding.grindingBits (keccakSegmentBits + keccakLaneBits) = 0 by decide,
    keccakSegmentBits_eq,
    show keccakLaneBits = 5 from rfl]
  simp only [Script.grindBits, ↓reduceIte, Script.bind_eq, Script.ret_bind, hOpen_eq]
  refine Corr.bind (fun seg seg' h ↦ ?_) _ _ (corr_sampleN 1)
  obtain ⟨rfl, hs⟩ := h
  refine Corr.bind (fun ln ln' h ↦ ?_) _ _ (corr_sampleN 5)
  obtain ⟨rfl, hl⟩ := h
  rw [committed_eq hcol hi hs hl, keccakFirstClaim_eq]
  refine corr_sendE rfl ?_
  refine Corr.bind (fun c c' h ↦ ?_) _ _
    (corr_layers hcol 12 0 rfl _ (firstClaim_shape _ hi hs))
  obtain ⟨rfl, hsh⟩ := h
  refine Corr.bind (fun x x' h ↦ ?_) _ _ (corr_openOut hcol hi hs hl)
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hword : (x.2.pairs.headD (#[], #[])).2.getD 0 0 = Qo (P + 4) col inst x'.1 := by
    rw [headD_getD, ← h1]; exact tabInv_full (h2.2.2 0 (by norm_num)).2 h4
  rw [hword]
  exact corr_sendE rfl (corr_input hcol c hsh _)

end
end LeanVM.Prover.KeccakGkr

end
