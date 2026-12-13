module

import Snark.Prover.Sumcheck
import Pcs.Prover.Mle
public import Spec.Executable.Prover.Keccak
public import Zkvm.Piop.Keccak.Complete
import Iop.ToMathlib.Finset
import Iop.ToMathlib.List
import Zkvm.Piop.Keccak.Gkr
public import Zkvm.EndToEnd.Claims
public import Isa.Semantics.Lemmas
public import Theory.Pcs.Scheme
public import Zkvm.FiatShamir.WithHash
public import Snark.Prover.Corr

/-!
# The executable Keccak reduction

`keccakProve` makes the moves of the specification's honest Keccak prover `hKeccak`
(`corr_keccak`). In order:

* tables: loops, equality tables, folded tables, coefficient lists, bits (`TabInv`);
* rounds: the bounded stateful sumcheck and the openings' products;
* the bits entering χ (`packMasks`);
* the pack and segment rounds (`PackInv`) and the position rounds (`PosInv`);
* the product polynomial (`G`'s coefficients);
* the layers (`corr_layer`, `corr_layers`);
* the opening, over the step then the slot (`corr_open`);
* the reduction (`corr_keccak`).
-/

namespace LeanVM.Prover.KeccakGkr

open Iop.Prover Pcs.Prover Snark.Prover

@[expose] public section

/-!
## Tables

* `foldl_range_sum`: a loop adding `f i` is `Σ_i f i`;
* `eqTable_eq`, `eqTable_getD`: `eqTable pt` is `eqKernel pt`, entry `w` is `eqAt pt w`;
* `Affine F`: `F` is affine in each coordinate (`affine_mle`: a multilinear extension is);
  `TabInv t F n acc`: `t` lists `F` at `acc` followed by the remaining cube points;
  `tabInv_fold`: `foldPairsA` keeps it, one coordinate further; `tabInv_split`: the next
  coordinate's values from the table's rows;
* `testBit_packBits`, `byteSums_getD`, `wordDot_laneTabs`, `addBits_getD`.
-/

section

open LeanVM.Parameters LeanVM.Protocol.Verifier Iop LeanVM.Protocol.KeccakGkr Finset
  Common.Parameters

/-! ### Loops -/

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

/-! ### The equality table -/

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

/-! ### Folded tables -/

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

/-! ### Coefficient lists -/

/-! ### Bits -/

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

/-!
## Rounds

* `corr_sumcheckBy_lt`: the stateful sumcheck makes the specification's moves, the invariant asked
  of the rounds still to come only (`pre.length < n`), the rounds counted;
* `corr_sampleN`: the challenges drawn have the length asked;
* `OpenInv`: an opening's state lists, per pair, two folded tables of affine families `F z`,
  `G z`; `polyEval_openRound`: its round polynomial is
  `scale · Σ_z Σ_u F z (pre ++ x :: u)·G z (pre ++ x :: u)`; `openInv_fold`.
-/

section

open LeanVM.Parameters LeanVM.Protocol.Verifier Iop LeanVM.Protocol.KeccakGkr Finset
  Common.Parameters
open Snark.SumcheckComplete (coeffsOf hSumcheck)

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

/-! ### Sums of products of folded tables -/

/-- An opening's state: scale `sc`, `m` pairs of tables, pair `z` folded tables of `F z`, `G z`
over `n` coordinates at the challenges `pre`. -/
def OpenInv (sc : E) (m n : ℕ) (F G : ℕ → List E → E) (pre : List E) (st : OpenState) : Prop :=
  st.scale = sc ∧ st.pairs.length = m ∧ ∀ z < m,
    TabInv (st.pairs.getD z (#[], #[])).1 (F z) n pre ∧
      TabInv (st.pairs.getD z (#[], #[])).2 (G z) n pre

theorem polyEval_foldl_pairs (x : E) : ∀ (L : List (Array E × Array E)) (acc : List E),
    acc.length = 3 →
    (L.foldl (fun acc p ↦ addCoeffs acc (prodRound p)) acc).length = 3 ∧
      polyEval (L.foldl (fun acc p ↦ addCoeffs acc (prodRound p)) acc) x =
        polyEval acc x + ∑ z ∈ range L.length,
          polyEval (prodRound (L.getD z (#[], #[]))) x
  | [], acc, h => ⟨h, by simp⟩
  | p :: L, acc, h => by
    rw [List.foldl_cons]
    have hl : (addCoeffs acc (prodRound p)).length = 3 := by
      rw [length_addCoeffs, h, length_prodRound, max_self]
    obtain ⟨h1, h2⟩ := polyEval_foldl_pairs x L _ hl
    refine ⟨h1, ?_⟩
    rw [h2, polyEval_addCoeffs, List.length_cons,
      Finset.sum_range_succ', add_assoc]
    refine congrArg (polyEval acc x + ·) ?_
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
  refine congrArg (sc * ·) (Finset.sum_congr rfl fun z hzm ↦ ?_)
  obtain ⟨h1, h2⟩ := hz z (Finset.mem_range.1 hzm)
  have hsz : (st.pairs.getD z (#[], #[])).1.size / 2 = 2 ^ (n - (pre.length + 1)) := by
    rw [h1.2.1, show n - pre.length = n - (pre.length + 1) + 1 by omega, pow_succ]; omega
  rw [polyEval_prodRound, hsz]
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
    simp [openFold, prodFold, List.getD_eq_getElem?_getD, hm, hzm]
  rw [hget]
  exact ⟨tabInv_fold (hF z) (hz z hzm).1 hlt c, tabInv_fold (hG z) (hz z hzm).2 hlt c⟩

end

/-!
## The bits entering χ

`packMasks col' P (11 - d) z` lists, per position `j`, the sixteen instances' bits of `L` of the
states `11 - d` rounds into the segment: bit `i` of entry `j` is `Lb (stAt T P z i) j` for
`T = statesAt (P + 4) col (d + 1)`, the states layer `d` of the specification reads
(`testBit_layerMasks`), when the column `col'` agrees with `col` on the words the states read.
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
  Common Common.Parameters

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

theorem bitOf_linear (a : KeccakState) {j : ℕ} (hj : j < 1600) :
    bitOf (Keccak.linear a) j = Lb (sbit a) j := by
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
    array_getD_ofFn_lt _ hi, bitOf_linear _ hj, inStateOf_eq hcol hm hx, stAt]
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


/-!
## The pack and segment rounds

`PackInv T P s r acc st`: after the challenges `acc`, the state's table lists the packs' states
at `s` extended multilinearly, its first coordinates bound to `acc`:
`st.get z j = Ŝ_j(acc ++ z)` (`Shat`), and the coordinates of `r` still to come.

* `packInv_start`: the table built from the masks and the instance weights;
* `packRound_eval`: the round polynomial evaluates as `FP r (acc ++ [x])`;
* `packInv_fold`: the fold keeps the invariant;
* `corr_pack`: **the rounds make the moves of `hPack (FP T P s w r)`**, ending with the same
  challenges.
-/

section

open LeanVM.Parameters LeanVM.Protocol.Verifier Iop LeanVM.Protocol.KeccakGkr Finset
  Common.Parameters
open Snark.SumcheckComplete (coeffsOf)

variable (T : States) (P : ℕ) (s : E) (w r : List E)

/-- The pack rounds' invariant after the challenges `acc`. -/
def PackInv (acc : List E) (st : PackState) : Prop :=
  acc.length ≤ P + 1 ∧ st.rest = r.drop acc.length ∧
    ∀ z < 2 ^ (P + 1 - acc.length), ∀ j < 1600,
      st.get z j = Shat T P s j (acc ++ bitsE z (P + 1 - acc.length))

theorem affine_Shat (j : ℕ) : Affine (Shat T P s j) :=
  affine_mle (2 ^ (P + 1)) fun z ↦ Shat0 T P s z j

theorem polyEval_chiCoeffs (κ l0 d0 l1 d1 l2 d2 x : E) :
    polyEval (chiCoeffs κ l0 d0 l1 d1 l2 d2) x =
      κ * (l0 + x * d0) + (κ + (l1 + x * d1)) * (l2 + x * d2) := by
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
  rw [polyEval_scaleCoeffs, polyEval_chiCoeffs, array_getD_toArray]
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

/-!
## The position rounds

`PosInv T P s w c pre st`: the four tables of `st` are the folded tables of `T_0, T_1, T_2`
(`Tk T P s c k`, the packs' states at the pack point `c`, `k` columns along) and of the position
weights (`Wt w`) over the `11` position bits, at the challenges `pre`.

* `posInv_start`: the tables from the last pack row;
* `posRound_eval`: the round polynomial evaluates as `FX T P s w c (pre ++ [x])`;
* `corr_pos`: **the rounds make the moves of `hSumcheck 4 (FX …)`**, ending in tables whose
  entries are `T_0, T_1, T_2` at the position point (`posInv_full`).
-/

section

open LeanVM.Parameters LeanVM.Protocol.Verifier Iop LeanVM.Protocol.KeccakGkr Finset
  Common.Parameters
open Snark.SumcheckComplete (hSumcheck)

theorem affine_Tk (T : States) (P : ℕ) (s : E) (c : List E) (k : ℕ) : Affine (Tk T P s c k) :=
  affine_mle 1600 fun j ↦ Shat T P s (keccakAlong j k) c

theorem affine_Wt (w : List E) : Affine (Wt w) := affine_mle 1600 fun j ↦ w.getD j 0

/-- The position rounds' invariant at the challenges `pre`. -/
def PosInv (T : States) (P : ℕ) (s : E) (w c : List E) (pre : List E) (st : PosState) : Prop :=
  TabInv st.t0 (Tk T P s c 0) 11 pre ∧ TabInv st.t1 (Tk T P s c 1) 11 pre ∧
    TabInv st.t2 (Tk T P s c 2) 11 pre ∧ TabInv st.wt (Wt w) 11 pre

variable {T : States} {P : ℕ} {s : E} {w c : List E}

theorem polyEval_posTerm (κ wl wd l0 d0 l1 d1 l2 d2 x : E) :
    polyEval (mulLine wl wd (chiCoeffs κ l0 d0 l1 d1 l2 d2)) x =
      (wl + x * wd) * (κ * (l0 + x * d0) + (κ + (l1 + x * d1)) * (l2 + x * d2)) := by
  rw [polyEval_mulLine, polyEval_chiCoeffs]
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
  rw [polyEval_posTerm, phi, List.append_assoc, List.singleton_append,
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

/-!
## The product polynomial

* `bitE_embedMask`: the embedding of a mask by byte tables is the sum of the embeddings of its
  bits, coefficient by coefficient; `embSum_eq`: so the specification's `Σ_i b_i·emb_i` (`SP`,
  and `kP` at the full mask) is the binary polynomial of `embedMask`;
* `testBit_clmul`: the carry-less product is `mulGF2` on bit lists; `coeff_Gterm`: χ's product
  `Gterm` has the bits of `chiProduct` as coefficients;
* `gCoeffs_eq`: **`gCoeffs` of the masks is `gList (Gpoly T P point w)`**.
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
  Common.Parameters
open Polynomial

/-! ### Embeddings -/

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

/-! ### Carry-less products -/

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

/-! ### The coefficients -/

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

/-!
## The layers

`corr_layer`: on a column agreeing with the specification's on `q_keccak`'s words and a claim of
the layer's shape, `layerProve col' P d claim` makes the moves of
`hLayer (statesAt (P + 4) col (d + 1)) P claim` and returns the same claim: `G`'s coefficients
(`gCoeffs_eq`), the pack rounds (`corr_pack`), the position rounds (`corr_pos`), the `t` values
from the folded tables (`posInv_full`), the next weights (`batchWeights_eq`). `corr_layers`: the
twelve layers.
-/

section

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset Common.Parameters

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

/-!
## The opening

`openProve` runs the opening's sumcheck in two stages: over the step, on two pairs of tables (the
inputs' step weight with the column's step sums under the inputs' slot weights, the instance's
equality table with the batched step sums), then over the slot, on `64` pairs (the batched slot
weights, the slices at the step point). Each stage's round sums the opening's summand `openPhi`
over the remaining cube (`phi_slots`, `openPhi_eq`), so together the stages make the moves of the
specification's one sumcheck of `openF` (`corr_open`).

* `bitsE_add_mul`, `hSumcheck_append`, `hSumcheck_shift`: cube points and sumchecks split;
* `sum_eqAt_append`: a sum against the equality weights of a point split in two;
* `stepSums_getD`, `sliceTable_getD`, `inputSlotWeights_getD`: the tables in closed form.
-/

section

open LeanVM.Parameters LeanVM.Protocol.Verifier Iop LeanVM.Protocol.KeccakGkr Finset
open Common.Parameters
open Snark.SumcheckComplete (hSumcheck)

/-! ### Cube points and sumchecks -/

theorem bitsE_add_mul : ∀ (m k u o : ℕ), u < 2 ^ m →
    bitsE (u + 2 ^ m * o) (m + k) = bitsE u m ++ bitsE o k
  | 0, k, u, o, hu => by
    obtain rfl : u = 0 := by simpa using hu
    simp [bitsE]
  | m + 1, k, u, o, hu => by
    have e : 2 ^ (m + 1) * o = 2 * (2 ^ m * o) := by ring
    rw [show m + 1 + k = m + k + 1 by omega, bitsE, bitsE, e,
      show (u + 2 * (2 ^ m * o)) / 2 = u / 2 + 2 ^ m * o by omega,
      show (u + 2 * (2 ^ m * o)) % 2 = u % 2 by omega,
      bitsE_add_mul m k (u / 2) o (by rw [pow_succ] at hu; omega), List.cons_append]

/-- A sumcheck over two lists of rounds is the first, then the second from its challenges. -/
theorem hSumcheck_append (count : ℕ) (F : List E → E) :
    ∀ (m1 m2 : List (Option E)) (pre : List E),
      hSumcheck count F (m1 ++ m2) pre = (hSumcheck count F m1 pre).bind fun r ↦
        (hSumcheck count F m2 (pre ++ r.1)).bind fun r' ↦ .ret (r.1 ++ r'.1, r'.2)
  | [], m2, pre => by
    simp only [List.nil_append, hSumcheck, Script.ret_bind, List.append_nil]
    exact (Script.bind_ret _).symm
  | mode :: m1, m2, pre => by
    simp only [List.cons_append, hSumcheck, Script.bind_assoc', Script.ret_bind]
    refine congrArg _ (funext fun _ ↦ congrArg _ (funext fun _ ↦ congrArg _ (funext fun c ↦ ?_)))
    rw [hSumcheck_append count F m1 m2 (pre ++ [c])]
    simp only [Script.bind_assoc', Script.ret_bind, List.append_assoc, List.cons_append,
      List.nil_append]

/-- A sumcheck after the challenges `y` is the sumcheck of the family at `y`. -/
theorem hSumcheck_shift (count : ℕ) (F : List E → E) (y : List E) :
    ∀ (modes : List (Option E)) (pre : List E),
      hSumcheck count F modes (y ++ pre) = hSumcheck count (fun s ↦ F (y ++ s)) modes pre
  | [], pre => rfl
  | mode :: modes, pre => by
    simp only [hSumcheck, List.append_assoc]
    refine congrArg _ (funext fun _ ↦ congrArg _ (funext fun c ↦ ?_))
    rw [← hSumcheck_shift count F y modes (pre ++ [c])]

/-- A sum against the equality weights of `p ++ t`, by `t`'s part then `p`'s. -/
theorem sum_eqAt_append (p t : List E) (f : ℕ → E) :
    ∑ n ∈ range (2 ^ (p.length + t.length)), eqAt (p ++ t) n * f n =
      ∑ o ∈ range (2 ^ t.length), eqAt t o *
        ∑ x ∈ range (2 ^ p.length), eqAt p x * f (x + 2 ^ p.length * o) := by
  rw [pow_add, Finset.sum_range_mul']
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' := Finset.mem_range.1 hx
  rw [eqAt_append, eqAt_mod p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx',
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx', zero_add]
  ring

/-! ### The tables -/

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

theorem slotWeightOf_eq (segs w : List E) (first count o z : ℕ) :
    slotWeightOf segs w.toArray first count o z = slotW segs w first count o z := by
  simp only [slotWeightOf, slotW, array_getD_toArray]

variable {P : ℕ} {col' col : ℕ → K}

/-- **A step's sums**: entry `x` weighs bit `z` of slot `o` at `w o z`. -/
theorem stepSums_getD (hcol : ColAgree P col' col) (w : ℕ → ℕ → E) {x : ℕ}
    (hx : x < 2 ^ (P + 4)) :
    (stepSums col' (P + 4) w).getD x 0 =
      ∑ o ∈ range 64, ∑ z ∈ range 64, w o z * qBit col z (x + 2 ^ (P + 4) * o) := by
  rw [stepSums, array_getD_ofFn_lt _ hx]
  simp only [List.map_map, Function.comp_def, sumE_eq_sum, sum_map_range]
  refine Finset.sum_congr rfl fun o ho ↦ ?_
  have ht : (Array.ofFn (n := 8) fun k ↦ byteSums fun t ↦ w o (8 * k.val + t)) =
      laneTabs (w o) 0 := by
    simp [laneTabs]
  rw [ht, wordDot_laneTabs]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [hcol _ (slot_lt hx (Finset.mem_range.1 ho)), K.testBit_lane_toNat, ite_bitE, qBit,
    Nat.mul_zero, Nat.zero_add]

/-- **The slices at a step point**: entry `(o, z)` is bit `z` of slot `o` at `a`. -/
theorem sliceTable_getD (hcol : ColAgree P col' col) {a : List E} (ha : a.length = P + 4)
    {o z : ℕ} (ho : o < 64) (hz : z < 64) :
    ((sliceTable col' (P + 4) a).getD o #[]).getD z 0 =
      ∑ x ∈ range (2 ^ (P + 4)), eqAt a x * qBit col z (x + 2 ^ (P + 4) * o) := by
  rw [sliceTable, array_getD_ofFn_lt _ ho]
  rw [(foldl_addBits (2 ^ (P + 4)) 64 (fun x ↦ (eqTable a).getD x 0)
    (fun x ↦ (col' (x + 2 ^ (P + 4) * o)).lane.toNat)).2 z hz]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' := Finset.mem_range.1 hx
  rw [eqTable_getD_lt _ (by rw [ha]; exact hx'), ite_bitE, hcol _ (slot_lt hx' ho),
    K.testBit_lane_toNat, qBit]

/-- A fold adding each step's share to a sum. -/
theorem foldl_add {σ α : Type} (S : σ → E) (Q : σ → Prop) (F : σ → α → σ) (c : α → E) :
    ∀ (L : List α) (acc : σ), Q acc →
      (∀ a ∈ L, ∀ acc, Q acc → Q (F acc a) ∧ S (F acc a) = S acc + c a) →
      Q (L.foldl F acc) ∧ S (L.foldl F acc) = S acc + (L.map c).sum
  | [], acc, hq, _ => ⟨hq, by simp⟩
  | a :: L, acc, hq, hF => by
    obtain ⟨hq', he⟩ := hF a List.mem_cons_self acc hq
    obtain ⟨h1, h2⟩ := foldl_add S Q F c L (F acc a) hq' fun a' ha' ↦
      hF a' (List.mem_cons_of_mem _ ha')
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2, he, List.map_cons, List.sum_cons, add_assoc]

/-- A table of `64` rows of `64` entries. -/
def Square (acc : Array (Array E)) : Prop := acc.size = 64 ∧ ∀ o < 64, (acc.getD o #[]).size = 64

/-- The table's entries weighed by `B`. -/
def sum2 (B : ℕ → ℕ → E) (acc : Array (Array E)) : E :=
  ∑ o ∈ range 64, ∑ z ∈ range 64, (acc.getD o #[]).getD z 0 * B o z

theorem getD_modify_row (acc : Array (Array E)) (i o : ℕ) (f : Array E → Array E)
    (ho : o < acc.size) :
    (acc.modify i f).getD o #[] = if i = o then f (acc.getD o #[]) else acc.getD o #[] := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  split_ifs with h <;> simp [ho]

/-- One addition to a square table. -/
theorem sum2_modify (B : ℕ → ℕ → E) {acc : Array (Array E)} (hq : Square acc) {i j : ℕ}
    (hi : i < 64) (hj : j < 64) (v : E) :
    Square (acc.modify i fun row ↦ row.modify j (· + v)) ∧
      sum2 B (acc.modify i fun row ↦ row.modify j (· + v)) = sum2 B acc + v * B i j := by
  have hrow : ∀ o < 64, (acc.modify i fun row ↦ row.modify j (· + v)).getD o #[] =
      if i = o then (acc.getD o #[]).modify j (· + v) else acc.getD o #[] := fun o ho ↦
    getD_modify_row acc i o _ (by rw [hq.1]; exact ho)
  have hper : ∀ o < 64,
      ∑ z ∈ range 64, ((acc.modify i fun row ↦ row.modify j (· + v)).getD o #[]).getD z 0 * B o z =
        ∑ z ∈ range 64, (acc.getD o #[]).getD z 0 * B o z + if i = o then v * B i j else 0 := by
    intro o ho
    rw [hrow o ho]
    by_cases h : i = o
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact sum_modify_add _ (hq.2 i hi) hj v (B i)
    · rw [ite_eq_right h, ite_eq_right h, add_zero]
  refine ⟨⟨by rw [Array.size_modify, hq.1], fun o ho ↦ ?_⟩, ?_⟩
  · rw [hrow o ho]
    by_cases h : i = o
    · rw [ite_eq_left h, Array.size_modify]; exact hq.2 o ho
    · rw [ite_eq_right h]; exact hq.2 o ho
  · unfold sum2
    rw [Finset.sum_congr rfl fun o ho ↦ hper o (Finset.mem_range.1 ho), Finset.sum_add_distrib,
      Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 hi)]

/-- The input words' slot weights against any table `B`: each window's bits read `B` at their
slot and slice. -/
theorem sum2_inputSlotWeights (rho : List E) (B : ℕ → ℕ → E) :
    sum2 B (inputSlotWeights rho) =
      ∑ v ∈ range keccakInputWords, ((inputWordWindows v).map fun win ↦
        ∑ t ∈ range win.len, rho.getD v 0 * eOfNat (2 ^ (win.toBit + t)) *
          B win.slot (win.fromBit + t)).sum := by
  have h0 : Square (Array.replicate 64 (Array.replicate 64 (0 : E))) :=
    ⟨by simp, fun o ho ↦ by simp [Array.getD_eq_getD_getElem?, ho]⟩
  have hz : sum2 B (Array.replicate 64 (Array.replicate 64 (0 : E))) = 0 :=
    Finset.sum_eq_zero fun o ho ↦ Finset.sum_eq_zero fun z hz ↦ by
      simp [Array.getD_eq_getD_getElem?, Finset.mem_range.1 ho, Finset.mem_range.1 hz]
  unfold inputSlotWeights
  rw [(foldl_add (sum2 B) Square _ (fun v ↦ ((inputWordWindows v).map fun win ↦
      ((List.range win.len).map fun t ↦ rho.getD v 0 * eOfNat (2 ^ (win.toBit + t)) *
        B win.slot (win.fromBit + t)).sum).sum) (List.range keccakInputWords) _ h0 ?_).2, hz,
    zero_add, ← sum_map_range]
  · refine congrArg List.sum (List.map_congr_left fun v _ ↦ ?_)
    exact congrArg List.sum (List.map_congr_left fun win _ ↦ sum_map_range _ _)
  intro v hv acc hq
  have hfit := inputWindows_fit v (List.mem_range.1 hv)
  refine foldl_add (sum2 B) Square _ _ _ acc hq fun win hwin acc hq ↦ ?_
  obtain ⟨⟨-, -, hfl, -⟩, hsl⟩ := hfit win hwin
  refine foldl_add (sum2 B) Square _ _ _ acc hq fun t ht acc hq ↦ ?_
  have := List.mem_range.1 ht
  exact sum2_modify B hq hsl (by omega) _

/-- A table's entry `(o, z)` as a sum against the indicator of `(o, z)`. -/
theorem sum_single (f : ℕ → ℕ → E) {o z : ℕ} (ho : o < 64) (hz : z < 64) :
    ∑ o' ∈ range 64, ∑ z' ∈ range 64, f o' z' * (if o' = o ∧ z' = z then 1 else 0) = f o z := by
  rw [Finset.sum_eq_single o (fun o' _ h ↦ Finset.sum_eq_zero fun z' _ ↦ by
      rw [ite_eq_right fun h' ↦ h h'.1, mul_zero]) (fun h ↦ absurd (Finset.mem_range.2 ho) h),
    Finset.sum_eq_single z (fun z' _ h ↦ by rw [ite_eq_right fun h' ↦ h h'.2, mul_zero])
      (fun h ↦ absurd (Finset.mem_range.2 hz) h), ite_eq_left ⟨rfl, rfl⟩, mul_one]

/-- **The input words' slot weights in closed form.** -/
theorem inputSlotWeights_getD (rho : List E) {o z : ℕ} (ho : o < 64) (hz : z < 64) :
    ((inputSlotWeights rho).getD o #[]).getD z 0 = inW rho o z := by
  have e := (sum2_inputSlotWeights rho fun o' z' ↦ if o' = o ∧ z' = z then 1 else 0).trans
    (sum_inW rho fun o' z' ↦ if o' = o ∧ z' = z then 1 else 0).symm
  unfold sum2 at e
  beta_reduce at e
  rwa [sum_single _ ho hz, sum_single (inW rho) ho hz] at e

/-! ### The summand -/

variable (P)

/-- The inputs' step weight at step `x`. -/
def stepWt (claim : KeccakClaim) (x : ℕ) : E :=
  claim.mu.getD (x % 16) 0 * eqAt (claim.point.take P) (x / 16)

/-- The inputs' slot weights. -/
def inWt (claim : KeccakClaim) (o z : ℕ) : E :=
  slotW (eqKernel (claim.point.drop P)) claim.weights 0 2 o z

/-- The instance's slot weights: the committed outputs' and the input words', batched. -/
def instWt (first : KeccakClaim) (rho : List E) (gamma : E) (o z : ℕ) : E :=
  gamma * (slotW (eqKernel (first.point.drop P)) first.weights 1 1 o z + gamma * inW rho o z)

/-- The column's bits at step `x` weighed by `w`. -/
noncomputable def colSum (col : ℕ → K) (w : ℕ → ℕ → E) (x : ℕ) : E :=
  ∑ o ∈ range 64, ∑ z ∈ range 64, w o z * qBit col z (x + 2 ^ (P + 4) * o)

/-- Bit `z` of slot `o` at the step point `p`. -/
noncomputable def slotQ (col : ℕ → K) (p : List E) (o z : ℕ) : E :=
  ∑ x ∈ range (2 ^ (P + 4)), eqAt p x * qBit col z (x + 2 ^ (P + 4) * o)

/-- A function of the steps, extended. -/
def stepMleE (f : ℕ → E) (p : List E) : E := ∑ x ∈ range (2 ^ (P + 4)), eqAt p x * f x

variable {P}

theorem openW_split (claim first : KeccakClaim) (inst rho : List E) (gamma : E) (z : ℕ) {x : ℕ}
    (hx : x < 2 ^ (P + 4)) (o : ℕ) :
    openW P claim first inst rho gamma z (x + 2 ^ (P + 4) * o) =
      stepWt P claim x * inWt P claim o z + eqAt inst x * instWt P first rho gamma o z := by
  rw [openW_at P claim first inst rho gamma z hx o, stepWt, inWt, instWt]
  ring

/-- **The summand at a step point and a slot point.** -/
theorem openPhi_eq (claim first : KeccakClaim) (inst rho : List E) (gamma : E) {p t : List E}
    (hp : p.length = P + 4) (ht : t.length = 6) :
    openPhi P col claim first inst rho gamma (p ++ t) = ∑ z ∈ range 64,
      (∑ o ∈ range (2 ^ 6), eqAt t o * (stepMleE P (stepWt P claim) p * inWt P claim o z +
        stepMleE P (eqAt inst) p * instWt P first rho gamma o z)) *
      ∑ o ∈ range (2 ^ 6), eqAt t o * slotQ P col p o z := by
  unfold openPhi
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have e1 := sum_eqAt_append p t fun n ↦ openW P claim first inst rho gamma z n
  have e2 := sum_eqAt_append p t fun n ↦ qBit col z n
  rw [hp, ht] at e1 e2
  rw [e1, e2]
  refine congrArg₂ (· * ·) (Finset.sum_congr rfl fun o _ ↦ congrArg (eqAt t o * ·) ?_) rfl
  rw [stepMleE, stepMleE, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [openW_split claim first inst rho gamma z (Finset.mem_range.1 hx) o]
  ring

theorem stepMleE_colSum (w : ℕ → ℕ → E) (p : List E) :
    stepMleE P (colSum P col w) p = ∑ o ∈ range 64, ∑ z ∈ range 64, w o z * slotQ P col p o z := by
  simp only [stepMleE, colSum, slotQ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-- **The summand over the slots at a step point**: the two step pairs' products. -/
theorem phi_slots (claim first : KeccakClaim) (inst rho : List E) (gamma : E) {p : List E}
    (hp : p.length = P + 4) :
    ∑ o ∈ range (2 ^ 6), openPhi P col claim first inst rho gamma (p ++ bitsE o 6) =
      stepMleE P (stepWt P claim) p * stepMleE P (colSum P col (inWt P claim)) p +
        stepMleE P (eqAt inst) p * stepMleE P (colSum P col (instWt P first rho gamma)) p := by
  rw [Finset.sum_congr rfl fun o ho ↦ by
    rw [openPhi_eq claim first inst rho gamma hp (bitsE_length o 6),
      Finset.sum_congr rfl fun z _ ↦ by
        rw [sum_eqAt_bitsE (Finset.mem_range.1 ho), sum_eqAt_bitsE (Finset.mem_range.1 ho)]],
    stepMleE_colSum, stepMleE_colSum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [show (2 : ℕ) ^ 6 = 64 from rfl]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ ↦ by ring

/-! ### The two stages -/

/-- The step stage's families: the inputs' step weight and the instance's, against the column's
sums under the inputs' slot weights and the instance's. -/
noncomputable def stepF (claim : KeccakClaim) (inst : List E) (i : ℕ) : List E → E :=
  if i = 0 then stepMleE P (stepWt P claim) else stepMleE P (eqAt inst)

noncomputable def stepG (col : ℕ → K) (claim first : KeccakClaim) (rho : List E) (gamma : E)
    (i : ℕ) : List E → E :=
  if i = 0 then stepMleE P (colSum P col (inWt P claim))
  else stepMleE P (colSum P col (instWt P first rho gamma))

/-- The slot stage's families at the step point `y`: the batched slot weights against the
slices. -/
noncomputable def slotF (claim first : KeccakClaim) (inst rho : List E) (gamma : E) (y : List E)
    (z : ℕ) (t : List E) : E :=
  ∑ o ∈ range (2 ^ 6), eqAt t o * (stepMleE P (stepWt P claim) y * inWt P claim o z +
    stepMleE P (eqAt inst) y * instWt P first rho gamma o z)

noncomputable def slotG (col : ℕ → K) (y : List E) (z : ℕ) (t : List E) : E :=
  ∑ o ∈ range (2 ^ 6), eqAt t o * slotQ P col y o z

theorem affine_stepMleE (f : ℕ → E) : Affine (stepMleE P f) := affine_mle _ f

theorem affine_slotF (claim first : KeccakClaim) (inst rho : List E) (gamma : E) (y : List E)
    (z : ℕ) : Affine (slotF (P := P) claim first inst rho gamma y z) := affine_mle _ _

theorem affine_slotG (y : List E) (z : ℕ) : Affine (slotG (P := P) col y z) := affine_mle _ _

theorem affine_stepF (claim : KeccakClaim) (inst : List E) (i : ℕ) :
    Affine (stepF (P := P) claim inst i) := by
  unfold stepF; split_ifs <;> exact affine_stepMleE _

theorem affine_stepG (claim first : KeccakClaim) (rho : List E) (gamma : E) (i : ℕ) :
    Affine (stepG (P := P) col claim first rho gamma i) := by
  unfold stepG; split_ifs <;> exact affine_stepMleE _

/-- **A step round's polynomial** is the opening's next claim. -/
theorem step_round (claim first : KeccakClaim) (inst rho : List E) (gamma : E) {pre : List E}
    (hlt : pre.length < P + 4) (x : E) :
    1 * ∑ i ∈ range 2, ∑ u ∈ range (2 ^ (P + 4 - (pre.length + 1))),
        stepF (P := P) claim inst i (pre ++ x :: bitsE u (P + 4 - (pre.length + 1))) *
          stepG (P := P) col claim first rho gamma i
            (pre ++ x :: bitsE u (P + 4 - (pre.length + 1))) =
      openF P col claim first inst rho gamma (pre ++ [x]) := by
  rw [openF, cubeSum_snoc, show P + 4 + 6 - (pre.length + 1) = P + 4 - (pre.length + 1) + 6 by
    omega, pow_add, Finset.sum_range_mul']
  conv_lhs => rw [one_mul, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hp : (pre ++ x :: bitsE u (P + 4 - (pre.length + 1))).length = P + 4 := by
    simp; omega
  have e : ∀ o ∈ range (2 ^ 6), openPhi P col claim first inst rho gamma
      (pre ++ x :: bitsE (u + 2 ^ (P + 4 - (pre.length + 1)) * o) (P + 4 - (pre.length + 1) + 6)) =
      openPhi P col claim first inst rho gamma
        ((pre ++ x :: bitsE u (P + 4 - (pre.length + 1))) ++ bitsE o 6) := fun o _ ↦ by
    rw [bitsE_add_mul _ _ _ _ (Finset.mem_range.1 hu), List.append_assoc, List.cons_append]
  rw [Finset.sum_congr rfl e, phi_slots claim first inst rho gamma hp, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp [stepF, stepG]

/-- **A slot round's polynomial** is the opening's next claim after the step point `y`. -/
theorem slot_round (claim first : KeccakClaim) (inst rho : List E) (gamma : E) {y s : List E}
    (hy : y.length = P + 4) (hlt : s.length < 6) (x : E) :
    1 * ∑ z ∈ range 64, ∑ u ∈ range (2 ^ (6 - (s.length + 1))),
        slotF (P := P) claim first inst rho gamma y z (s ++ x :: bitsE u (6 - (s.length + 1))) *
          slotG (P := P) col y z (s ++ x :: bitsE u (6 - (s.length + 1))) =
      openF P col claim first inst rho gamma (y ++ (s ++ [x])) := by
  rw [openF, ← List.append_assoc, cubeSum_snoc, List.length_append, hy,
    show P + 4 + 6 - (P + 4 + s.length + 1) = 6 - (s.length + 1) by omega]
  conv_lhs => rw [one_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [List.append_assoc, openPhi_eq claim first inst rho gamma hy (by simp; omega)]
  rfl

/-- **The opening makes the moves of the specification's one sumcheck of `openF`**, then the
slices at its point. -/
theorem corr_open (hcol : ColAgree P col' col) (claim first : KeccakClaim)
    (hshape : ClaimShape P claim) {inst : List E} (hi : inst.length = P + 4) (rho : List E)
    (gamma : E) (committedW blockW : ℕ → ℕ → E)
    (hcw : ∀ o < 64, ∀ z < 64,
      committedW o z = slotW (eqKernel (first.point.drop P)) first.weights 1 1 o z)
    (hbw : ∀ o < 64, ∀ z < 64, blockW o z = inW rho o z) :
    Corr (fun _ _ ↦ True)
      (openProve col' P claim (eqTable inst) (stepSums col' (P + 4) committedW) committedW blockW
        gamma)
      ((hSumcheck 3 (openF P col claim first inst rho gamma)
          (List.replicate (P + 4 + qkeccakSlotBits) none) []).bind fun r ↦
        (Script.sendList (slicesOf P col r.1)).bind fun _ ↦ (Script.ret ()).bind fun _ ↦
          Script.ret (r.1, slicesOf P col r.1)) := by
  have hiw : ∀ o < 64, ∀ z < 64, slotWeightOf (eqKernel (claim.point.drop P))
      claim.weights.toArray 0 keccakSegments o z = inWt P claim o z := fun o _ z _ ↦ by
    rw [slotWeightOf_eq]; rfl
  have hinst : ∀ o < 64, ∀ z < 64, gamma * (committedW o z + gamma * blockW o z) =
      instWt P first rho gamma o z := fun o ho z hz ↦ by rw [hcw o ho z hz, hbw o ho z hz]; rfl
  have hsum : ∀ (w w' : ℕ → ℕ → E), (∀ o < 64, ∀ z < 64, w o z = w' o z) →
      ∀ x < 2 ^ (P + 4), (stepSums col' (P + 4) w).getD x 0 = colSum P col w' x := by
    intro w w' hw x hx
    rw [stepSums_getD hcol w hx, colSum]
    exact Finset.sum_congr rfl fun o ho ↦ Finset.sum_congr rfl fun z hz ↦ by
      rw [hw o (Finset.mem_range.1 ho) z (Finset.mem_range.1 hz)]
  unfold openProve
  rw [List.replicate_add (P + 4) qkeccakSlotBits, hSumcheck_append]
  simp only [Script.bind_assoc', Script.ret_bind, List.nil_append]
  have hpk : (claim.point.take P).length = P := by simp [hshape.2.1]
  have h16 : 2 ^ (P + 4) = 2 ^ P * 16 := by rw [pow_add]; norm_num
  -- the step stage
  refine Corr.bind (fun y y' hy ↦ ?_) _ _ (corr_sumcheckBy_lt 3 (by norm_num) (by norm_num) _
    openRound openFold (OpenInv 1 2 (P + 4) (stepF (P := P) claim inst)
      (stepG (P := P) col claim first rho gamma)) (P + 4)
    (fun pre st h hlt ↦ ⟨(polyEval_openRound (affine_stepF claim inst)
      (affine_stepG claim first rho gamma) h hlt).1, fun x ↦ by
        rw [(polyEval_openRound (affine_stepF claim inst) (affine_stepG claim first rho gamma)
          h hlt).2, step_round claim first inst rho gamma hlt]⟩)
    (fun pre st c h hlt ↦ openInv_fold (affine_stepF claim inst)
      (affine_stepG claim first rho gamma) h hlt c) _ [] _ ⟨rfl, rfl, fun i hi2 ↦ ?_⟩ (by simp))
  · obtain ⟨h1, h2, h3, h4⟩ := hy
    simp only [List.nil_append, List.length_replicate] at h2 h3 h4
    have hon : ∀ i < 2, ((y.2.pairs.getD i (#[], #[])).1).getD 0 0 =
        stepF (P := P) claim inst i y.1 := fun i hi2 ↦ tabInv_full (h2.2.2 i hi2).1 h4
    rw [hon 0 (by norm_num), hon 1 (by norm_num), ← h1, ← List.append_nil y.1, hSumcheck_shift,
      List.append_nil]
    -- the slot stage
    refine Corr.bind (fun x x' hx ↦ ?_) _ _ (corr_sumcheckBy_lt 3 (by norm_num) (by norm_num) _
      openRound openFold (OpenInv 1 64 6 (slotF (P := P) claim first inst rho gamma y.1)
        (slotG (P := P) col y.1)) 6
      (fun pre st h hlt ↦ ⟨(polyEval_openRound (affine_slotF claim first inst rho gamma y.1)
        (affine_slotG y.1) h hlt).1, fun x ↦ by
          rw [(polyEval_openRound (affine_slotF claim first inst rho gamma y.1) (affine_slotG y.1) h
            hlt).2,
            slot_round claim first inst rho gamma h4 hlt]⟩)
      (fun pre st c h hlt ↦ openInv_fold (affine_slotF claim first inst rho gamma y.1)
        (affine_slotG y.1) h hlt c)
      _ [] _ ⟨rfl, by simp, fun z hz ↦ ?_⟩ (by simp [qkeccakSlotBits_eq]))
    · obtain ⟨h1', h2', h3', h4'⟩ := hx
      simp only [List.nil_append, List.length_replicate, qkeccakSlotBits_eq] at h2' h3' h4'
      have hsl : x.2.pairs.map (fun p ↦ p.2.getD 0 0) = slicesOf P col (y.1 ++ x'.1) := by
        refine List.ext_getElem (by rw [List.length_map, h2'.2.1, slicesOf_length])
          fun z hz₁ hz₂ ↦ ?_
        have hz : z < 64 := by simpa [h2'.2.1] using hz₁
        rw [List.getElem_map, ← List.getD_eq_getElem _ (#[], #[]) (by simpa using hz₁),
          ← List.getD_eq_getElem _ 0 hz₂, slicesOf_getD _ _ _ hz, ← h1',
          tabInv_full (h2'.2.2 z hz).2 h4', slotG]
        have e := sum_eqAt_append y.1 x.1 fun n ↦ bitE ((col n).toBitVec.getLsbD z)
        rw [h4, h4'] at e
        rw [e]
        rfl
      rw [← Script.bind_ret (Script.sendList (x.2.pairs.map fun p ↦ p.2.getD 0 0))]
      exact corr_sendList hsl trivial
    · rw [List.getD_map_range _ hz]
      refine ⟨tabInv_of _ _ 6 (by simp) fun o ho ↦ ?_, tabInv_of _ _ 6 (by simp) fun o ho ↦ ?_⟩
      · rw [array_getD_ofFn_lt _ ho, slotF, sum_eqAt_bitsE ho, hiw o ho z hz, mul_assoc,
          hinst o ho z hz]
        rfl
      · rw [array_getD_ofFn_lt _ ho, slotG, sum_eqAt_bitsE ho,
          sliceTable_getD hcol h4 ho hz]
        rfl
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · refine ⟨tabInv_of _ _ _ (by simp) fun u hu ↦ ?_, tabInv_of _ _ _ (by simp [stepSums])
        fun u hu ↦ ?_⟩
      · show (Array.ofFn (n := 2 ^ (P + 4)) fun x ↦ claim.mu.getD (x.val % 16) 0 *
          (eqTable (claim.point.take P)).getD (x.val / 16) 0).getD u 0 = _
        rw [array_getD_ofFn_lt _ hu, stepF, ite_eq_left rfl, stepMleE, sum_eqAt_bitsE hu, stepWt,
          eqTable_getD_lt _ (by rw [hpk]; show u / 16 < 2 ^ P; omega)]
      · show (stepSums col' (P + 4) _).getD u 0 = _
        rw [hsum _ (inWt P claim) hiw u hu, stepG, ite_eq_left rfl, stepMleE, sum_eqAt_bitsE hu]
    · refine ⟨tabInv_of _ _ _ (by simp [size_eqTable, hi]) fun u hu ↦ ?_,
        tabInv_of _ _ _ (by simp) fun u hu ↦ ?_⟩
      · show (eqTable inst).getD u 0 = _
        rw [eqTable_getD_lt _ (by rw [hi]; exact hu), stepF, ite_eq_right one_ne_zero, stepMleE,
          sum_eqAt_bitsE hu]
      · show (Array.ofFn (n := 2 ^ (P + 4)) fun x ↦ gamma *
          ((stepSums col' (P + 4) committedW).getD x.val 0 +
            gamma * (stepSums col' (P + 4) blockW).getD x.val 0)).getD u 0 = _
        rw [array_getD_ofFn_lt _ hu, stepG, ite_eq_right one_ne_zero, stepMleE, sum_eqAt_bitsE hu,
          stepSums_getD hcol _ hu, stepSums_getD hcol _ hu, colSum]
        simp only [Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun o ho ↦ Finset.sum_congr rfl fun z hz ↦ ?_
        rw [← hinst o (Finset.mem_range.1 ho) z (Finset.mem_range.1 hz)]
        ring

end

/-!
## The reduction

`corr_keccak`: on a column `col'` agreeing with `col` on `q_keccak`'s `2^(P + 10)` words and a
point `inst` of `P + 4` coordinates, `keccakProve col' P inst output inputs` makes the moves of
`hKeccak P col inst output inputs`: `committed` from the step sums (`committed_eq`), the layers
(`corr_layers`), the opening (`corr_open`).
-/

section

open LeanVM.Parameters LeanVM.Protocol.Verifier Iop LeanVM.Protocol.KeccakGkr Finset
  Common.Parameters

variable {P : ℕ} {col' col : ℕ → K}

theorem eqKernel_getD_lt (pt : List E) {w : ℕ} (hw : w < 2 ^ pt.length) :
    (eqKernel pt).getD w 0 = eqAt pt w := by
  rw [eqKernel_getD, ite_eq_left hw]

/-- The honest `committed` from the step sums. -/
theorem committed_eq (hcol : ColAgree P col' col) {inst segment : List E} (W : List E)
    (hi : inst.length = P + 4) (hs : segment.length = 1) :
    sumRange (2 ^ (P + 4)) (fun x ↦ (eqTable inst).getD x 0 *
      (stepSums col' (P + 4) (slotWeightOf (eqKernel segment) W.toArray 1 (keccakSegments - 1))).getD
        x 0) = committedOf P col inst segment W := by
  rw [committedOf, wSum, sumRange_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' := Finset.mem_range.1 hx
  rw [eqTable_getD_lt _ (by rw [hi]; exact hx'), stepSums_getD hcol _ hx', inState_bits]
  simp only [slotWeightOf_eq]
  rw [show keccakSegments - 1 = 1 from rfl, sum_slotW _ _ 1 1 (by norm_num), Finset.sum_range_one,
    eqKernel_getD_lt _ (by rw [hs]; norm_num)]
  simp only [qBit, Nat.add_zero, Nat.mul_one]
  ring

/-- **The reduction makes the moves of `hKeccak`.** -/
theorem corr_keccak (hcol : ColAgree P col' col) {inst : List E} (hi : inst.length = P + 4)
    (output inputs : List E × E) (hw : output.1.length = 1600) :
    Corr (fun _ _ ↦ True) (keccakProve col' P inst output inputs)
      (hKeccak P col inst output inputs) := by
  unfold keccakProve hKeccak
  simp only [Script.bind_eq]
  refine Corr.bind_same _ fun _ ↦ ?_
  refine Corr.bind (fun seg seg' h ↦ ?_) _ _ (corr_sampleN keccakSegmentBits)
  obtain ⟨rfl, hs⟩ := h
  rw [keccakSegmentBits_eq] at hs
  rw [committed_eq hcol output.1 hi hs]
  refine corr_sendE rfl ?_
  refine Corr.bind (fun c c' h ↦ ?_) _ _
    (corr_layers hcol 12 0 rfl _ (firstClaim_shape _ hi hs hw))
  obtain ⟨rfl, hsh⟩ := h
  refine Corr.bind_same _ fun _ ↦ Corr.bind_same _ fun gamma ↦ ?_
  exact corr_open hcol c _ hsh hi inputs.1 gamma _ _
    (fun o _ z _ ↦ by rw [firstClaim_drop hi, firstClaim_weights, slotWeightOf_eq]; rfl)
    (fun o ho z hz ↦ inputSlotWeights_getD inputs.1 ho hz)

end

end

end LeanVM.Prover.KeccakGkr
