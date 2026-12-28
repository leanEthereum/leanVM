/-
  LeanVM.Guest.B1.Whir.LqSound

  `level_queries` (what the rows fold by, from the level's challenges, the level's cap checked to its root, its
  queries opened, `λ^q`), unfolded at a frame map.
-/

module

public import LeanVM.Guest.B1.Whir.HelperT
public import LeanVM.Guest.B1.Whir.Loops
public import LeanVM.Guest.B1.Main.FramesP
import LeanVM.Core.StmtsAppend
public import LeanVM.Guest.B1.Whir.DataSpecP
public import LeanVM.Guest.B1.Opening.Interface
import LeanVM.Protocol.Verifier.EqKernel
public import LeanVM.Guest.B1.Whir.Level0Tab
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum

/-!
# `level_queries`, unfolded

* `eqTree_sound`: `eqtree`'s statements (`eqTreeT folds`) write the eq table of the `folds` challenges
  read at `alphas` (value `1`): row `t` of the table at value `7` is `eqKernel` of the first `t + 1`
  challenges, from offset `2^(t+1) - 2` (`EqRow`); so its last row, `eqs·g^(2^folds - 2)`, is the
  table `EqwAt` names (`eqw_of_row`).
* `lq_unfold`: under a call relation `C` unfolding at the frame map `V`, a call of a specialization
  whose body is `lqBody q base folds leaf d cd mu fin` on `[lam, alphas, hs, queries, zeros, tabs]`, its
  valuation `σ = V name args rets`: what the rows fold by at `lqEqw` (`FoldTabAt`, for the challenges at `alphas`);
  the cap and its flags checked to the root (`verify_merkle_cap__L{cd}`); the `opening_queries` call on
  `[cap·g^(2^(cd+1)), flags·g^(2^cd), eqw, queries, tabs, g^iters, g^odd, g^(q - 1), zeros]`, `iters`
  and `odd` the constants `lqIters q base`, `lqOdd q base`; at the final level the `final_folds` call on
  the queries, `hs` and `g^q`; and the returns `[root_0, root_1, lam^q]`.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {P : Program} {rd : Reader}

/-! ## The eq table (`eqtree`) -/

theorem eqKernel_take_succ {alphas : List E} {t : ℕ} (ht : t < alphas.length) :
    eqKernel (alphas.take (t + 1)) =
      (eqKernel (alphas.take t)).map (· * (1 + alphas[t])) ++
        (eqKernel (alphas.take t)).map (· * alphas[t]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, eqKernel_snoc]

private theorem getD_map_mul' (l : List E) (c : E) (w : ℕ) :
    (l.map (· * c)).getD w 0 = l.getD w 0 * c := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[w]? <;> simp

private theorem length_eqKernel_take {alphas : List E} {t : ℕ} (ht : t ≤ alphas.length) :
    (eqKernel (alphas.take t)).length = 2 ^ t := by
  rw [eqKernel_length, List.length_take, min_eq_left ht]

/-- Row `t` of the eq table at `tab`: `eqKernel` of the first `t + 1` challenges, from `2^(t+1) - 2`. -/
def EqRow (rd : Reader) (tab : E) (alphas : List E) (t : ℕ) : Prop :=
  ∀ i < 2 ^ (t + 1), LoadHolds rd tab (2 ^ (t + 1) - 2 + i) ((eqKernel (alphas.take (t + 1))).getD i 0)

/-- **One level of the eq table** (`eqLevel t`): row `t - 1` at the table (value `7`) and the
challenges at value `1` give row `t`. -/
theorem eqLevel_sound {C : CallRel} {σ : Val} {alphas : List E} {t k : ℕ} (ht1 : 1 ≤ t)
    (ht : t < alphas.length) (hal : ReadsAt rd (σ (.n 1)) alphas) (hA : AllOk C rd σ (eqLevel t k))
    (hprev : EqRow rd (σ (.n 7)) alphas (t - 1)) : EqRow rd (σ (.n 7)) alphas t := by
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hprev
  unfold eqLevel at hA
  rw [allOk_append, allOk_flatten] at hA
  obtain ⟨hpre, hent⟩ := hA
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, holds_const, holds_add, osLd,
    osCst, osAdd] at hpre
  obtain ⟨la, c1, a2⟩ := hpre
  have hα : σ (.n k) = alphas[t + 1] := loadHolds_unique la (hal (t + 1) ht)
  have h1 : σ (.n (k + 2)) = 1 + alphas[t + 1] := by rw [a2, c1, hα, word_one]
  have hlen := length_eqKernel_take (alphas := alphas) (t := t + 1) (by omega)
  intro i hi
  rw [eqKernel_take_succ ht]
  have hent' : ∀ i < 2 ^ (t + 1),
      LoadHolds rd (σ (.n 7)) (2 ^ (t + 1) - 2 + i) (σ (.n (k + 3 + 3 * i))) ∧
      σ (.n (k + 3 + 3 * i + 1)) = σ (.n (k + 3 + 3 * i)) * σ (.n (k + 2)) ∧
      LoadHolds rd (σ (.n 7)) (2 ^ (t + 1 + 1) - 2 + i) (σ (.n (k + 3 + 3 * i + 1))) ∧
      σ (.n (k + 3 + 3 * i + 2)) = σ (.n (k + 3 + 3 * i)) * σ (.n k) ∧
      LoadHolds rd (σ (.n 7)) (2 ^ (t + 1 + 1) - 2 + 2 ^ (t + 1) + i)
        (σ (.n (k + 3 + 3 * i + 2))) := fun i hi ↦ by
    have hb := hent _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, holds_mul, osLd,
      osMul] at hb
    exact hb
  by_cases hit : i < 2 ^ (t + 1)
  · obtain ⟨lj, m1, s1, -, -⟩ := hent' i hit
    rw [List.getD_append _ _ _ _ (by rw [List.length_map, hlen]; exact hit), getD_map_mul',
      ← loadHolds_unique lj (hprev i hit), ← h1, ← m1]
    exact s1
  · obtain ⟨i', rfl⟩ : ∃ i', i = 2 ^ (t + 1) + i' := ⟨i - 2 ^ (t + 1), by omega⟩
    have hi' : i' < 2 ^ (t + 1) := by
      have : 2 ^ (t + 1 + 1) = 2 ^ (t + 1) + 2 ^ (t + 1) := by rw [pow_succ]; ring
      omega
    obtain ⟨lj, -, -, m2, s2⟩ := hent' i' hi'
    rw [List.getD_append_right _ _ _ _ (by rw [List.length_map, hlen]; omega), List.length_map, hlen,
      Nat.add_sub_cancel_left, getD_map_mul', ← loadHolds_unique lj (hprev i' hi'), ← hα, ← m2,
      show 2 ^ (t + 1 + 1) - 2 + (2 ^ (t + 1) + i') = 2 ^ (t + 1 + 1) - 2 + 2 ^ (t + 1) + i' by
        omega]
    exact s2

/-- **Levels `t .. t + f - 1` of the eq table**, from row `t - 1`. -/
theorem eqLevels_sound {C : CallRel} {σ : Val} {alphas : List E}
    (hal : ReadsAt rd (σ (.n 1)) alphas) :
    ∀ (f t k : ℕ), 1 ≤ t → t + f ≤ alphas.length → AllOk C rd σ (eqLevels t f k) →
      EqRow rd (σ (.n 7)) alphas (t - 1) → EqRow rd (σ (.n 7)) alphas (t + f - 1)
  | 0, t, _, _, _, _, h => by simpa using h
  | f + 1, t, k, ht1, htf, hA, h => by
    rw [eqLevels, allOk_append] at hA
    have h' := eqLevel_sound ht1 (by omega) hal hA.1 h
    have := eqLevels_sound hal f (t + 1) (k + eqLevelLen t) (by omega) (by omega) hA.2
      (by simpa using h')
    rwa [show t + 1 + f - 1 = t + (f + 1) - 1 by omega] at this

/-- **`eqtree`**: `eqTreeT n` writes the eq table of the `n ≥ 1` challenges read at value `1`: its
row `n - 1`, the whole table, at the table's pointer (value `7`). -/
theorem eqTree_sound {C : CallRel} {σ : Val} {n : ℕ} (hn : 1 ≤ n) {alphas : List E}
    (hl : alphas.length = n) (hal : ReadsAt rd (σ (.n 1)) alphas) (hA : AllOk C rd σ (eqTreeT n)) :
    EqRow rd (σ (.n 7)) alphas (n - 1) := by
  unfold eqTreeT at hA
  rw [allOk_append, allOk_append] at hA
  obtain ⟨-, h0, hL⟩ := hA
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, holds_const, holds_add, osLd,
    osCst, osAdd] at h0
  obtain ⟨l8, c9, a10, s0, s1⟩ := h0
  have hα : σ (.n 8) = alphas[0] := loadHolds_unique l8 (hal 0 (by omega))
  have hrow0 : EqRow rd (σ (.n 7)) alphas 0 := by
    intro i hi
    have hk : alphas.take 1 = [alphas[0]] := by
      rw [List.take_add_one, List.take_zero, List.getElem?_eq_getElem (by omega)]; rfl
    rw [hk]
    simp only [eqKernel, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, one_mul,
      List.cons_append, List.nil_append]
    rcases i with _ | _ | i
    · rw [a10, c9, word_one, hα] at s0; simpa using s0
    · rw [hα] at s1; simpa using s1
    · omega
  have := eqLevels_sound hal (n - 1) 1 11 le_rfl (by omega) hL (by simpa using hrow0)
  rwa [show 1 + (n - 1) - 1 = n - 1 by omega] at this

/-- **The eq table's last row is the table `EqwAt` names**: row `n - 1` at `tab`, read from
`tab·g^(2^n - 2)`. -/
theorem eqw_of_row {tab : E} {alphas : List E} (hn : 1 ≤ alphas.length)
    (h : EqRow rd tab alphas (alphas.length - 1)) :
    EqwAt rd (tab * gen ^ (2 ^ alphas.length - 2)) alphas := by
  intro l hl
  rw [loadHolds_mul_gen_pow]
  have := h l (by rw [Nat.sub_add_cancel hn]; exact hl)
  rwa [Nat.sub_add_cancel hn, List.take_length] at this

/-! ## The body -/

/-- `level_queries`' values past what its rows fold by, from `lqHead`: `odd_g`, `g^iters`, `g^(q - 1)`, the
cap's leaves' and their flags' pointers, where the rows read what they fold by. -/
abbrev lqOddG (q base folds cd : ℕ) : ℕ := (lqHead q base folds cd (lqTabEnd base folds)).2.1
abbrev lqItersG (q base folds cd : ℕ) : ℕ := (lqHead q base folds cd (lqTabEnd base folds)).2.2.1
abbrev lqLast (q base folds cd : ℕ) : ℕ := (lqHead q base folds cd (lqTabEnd base folds)).2.2.2.1
abbrev lqCapL (q base folds cd : ℕ) : ℕ := (lqHead q base folds cd (lqTabEnd base folds)).2.2.2.2.1
abbrev lqFlagsL (q base folds cd : ℕ) : ℕ := (lqHead q base folds cd (lqTabEnd base folds)).2.2.2.2.2.1
abbrev lqEqw (q base folds cd : ℕ) : ℕ := (lqHead q base folds cd (lqTabEnd base folds)).2.2.2.2.2.2.1

theorem eqLevel_flat (t k : ℕ) : (eqLevel t k).all Stmt.flat = true := by
  simp [eqLevel, Stmt.flat, List.all_flatten, List.all_map]

theorem eqLevels_flat : ∀ (f t k : ℕ), (eqLevels t f k).all Stmt.flat = true
  | 0, _, _ => rfl
  | f + 1, t, k => by rw [eqLevels, List.all_append, eqLevel_flat, eqLevels_flat]; rfl

theorem lqBodyR_flat (q base folds leaf d cd mu fin : ℕ) :
    (lqBodyR q base folds leaf d cd mu fin).1.all Stmt.flat = true := by
  have he : (lqTabT base folds).all Stmt.flat = true := by
    unfold lqTabT
    split
    · decide +kernel
    · simp [eqTreeT, osHeap, Stmt.flat, eqLevels_flat]
  have hw : ∀ k, (eqwT (lqTabOff base folds) k).1.all Stmt.flat = true := fun k ↦ by
    unfold eqwT; split <;> simp [Stmt.flat]
  by_cases hfin : fin = 1 <;>
    simp [lqBodyR, lqHead, hfin, osHeap, Stmt.flat, osPowSteps_flat, he, hw]

/-- **The words `level_queries` hands `opening_queries`**: where its body holds at `σ`, the count of iterations, the
odd count and the last query's word, constants of the body. -/
theorem lq_consts {C : CallRel} {rd : Reader} {σ : Val} {q base folds leaf d cd mu fin : ℕ}
    {rets : List E} (hq : q < u128Bound)
    (hb : Stmt.HoldsList C rd σ (lqBody q base folds leaf d cd mu fin) False (· = rets)) :
    σ (.n (lqItersG q base folds cd)) = gen ^ lqIters q base ∧
      σ (.n (lqOddG q base folds cd)) = gen ^ lqOdd q base ∧
      σ (.n (lqLast q base folds cd)) = gen ^ (q - 1) := by
  rw [lqBody, holdsList_flat_ret _ (lqBodyR_flat _ _ _ _ _ _ _ _)] at hb
  have hc : ∀ k e, osCst k e ∈ (lqHead q base folds cd (lqTabEnd base folds)).1 → σ (.n k) = e :=
    fun k e he ↦ by
      have h := hb.1 _ (by simp only [lqBodyR, List.mem_append]; exact .inr (.inl he))
      rwa [osCst, stmtOk_atom, holds_const] at h
  have hit : lqIters q base < u128Bound :=
    lt_of_le_of_lt (by unfold lqIters; split_ifs <;> omega) hq
  have hod : lqOdd q base < u128Bound :=
    lt_of_le_of_lt (by unfold lqOdd; split_ifs <;> omega) (by decide : 2 < u128Bound)
  refine ⟨?_, ?_, ?_⟩
  · rw [hc _ (gw (lqIters q base)) (by simp [lqItersG, lqHead]), gw_eq hit]
  · rw [hc _ (gw (lqOdd q base)) (by simp [lqOddG, lqHead]), gw_eq hod]
  · rw [hc _ (gw (q - 1)) (by simp [lqLast, lqHead]), gw_eq (lt_of_le_of_lt (Nat.sub_le _ _) hq)]

/-- **`level_queries`, unfolded at `V`.** -/
theorem lq_unfold {C : CallRel} {V : FrameMap} (hU : UnfoldsVP P rd C V) {name : FnId}
    {q base folds leaf d cd mu fin : ℕ}
    (hf : FnIsP P name (osParams 6) (lqBody q base folds leaf d cd mu fin))
    (hq1 : q < u128Bound) (hc1 : 2 ^ (cd + 1) < u128Bound) (hfo : 1 ≤ folds) (hfo' : folds < 7)
    (hb6 : base = 1 → folds = 6)
    (hq : digitsVal (osPowDigits q) 1 = q)
    {args rets : List E} (hc : C name args rets) :
    let σ := V name args rets
    (∀ i < 6, σ (.n i) = args.getD i 0) ∧
      (∀ alphas : List E, alphas.length = folds → ReadsAt rd (args.getD 1 0) alphas →
        FoldTabAt rd base (σ (.n (lqEqw q base folds cd))) alphas) ∧
      C (merkleCapName cd) [σ (.n (lqCap (lqTabEnd base folds))), σ (.n (lqFlags (lqTabEnd base folds)))]
        [σ (.n (lqRoot (lqTabEnd base folds))), σ (.n (lqRoot (lqTabEnd base folds) + 1))] ∧
      σ (.n (lqCapL q base folds cd)) = σ (.n (lqCap (lqTabEnd base folds))) * gen ^ 2 ^ (cd + 1) ∧
      σ (.n (lqFlagsL q base folds cd)) = σ (.n (lqFlags (lqTabEnd base folds))) * gen ^ 2 ^ cd ∧
      σ (.n (lqItersG q base folds cd)) = gen ^ lqIters q base ∧
      σ (.n (lqOddG q base folds cd)) = gen ^ lqOdd q base ∧
      σ (.n (lqLast q base folds cd)) = gen ^ (q - 1) ∧
      C (oqName base folds leaf (d - cd))
        [σ (.n (lqCapL q base folds cd)), σ (.n (lqFlagsL q base folds cd)),
          σ (.n (lqEqw q base folds cd)), args.getD 3 0, args.getD 5 0,
          σ (.n (lqItersG q base folds cd)), σ (.n (lqOddG q base folds cd)),
          σ (.n (lqLast q base folds cd)), args.getD 4 0] [] ∧
      (fin = 1 → C (finalFoldsName mu) [args.getD 3 0, args.getD 2 0, gen ^ q] []) ∧
      rets = [σ (.n (lqRoot (lqTabEnd base folds))), σ (.n (lqRoot (lqTabEnd base folds) + 1)),
        args.getD 0 0 ^ q] := by
  obtain ⟨fn, hfind, hps, hb⟩ := hf
  obtain ⟨fn', hf', hp, hh⟩ := hU name args rets hc
  rw [hfind] at hf'
  cases hf'
  intro σ
  have hσ : V name args rets = σ := rfl
  rw [hσ] at hh
  rw [hps, hσ] at hp
  have ha : ∀ i < 6, σ (.n i) = args.getD i 0 := by
    intro i hi
    rw [← hp]
    simp [osParams, List.getD_eq_getElem?_getD, hi]
  have hq' : q - 1 < u128Bound := lt_of_le_of_lt (Nat.sub_le _ _) hq1
  have hc2 : 2 ^ cd < u128Bound :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ cd)) hc1
  rw [hb, lqBody, holdsList_flat_ret _ (lqBodyR_flat _ _ _ _ _ _ _ _)] at hh
  obtain ⟨hok, hret⟩ := hh
  simp only [lqBodyR, allOk_append] at hok
  obtain ⟨hT, hH, hcalls, hfin, hcp, hpw, hk⟩ := hok
  have mem : ∀ st ∈ (lqHead q base folds cd (lqTabEnd base folds)).1, StmtOk C rd σ st := hH
  -- what the rows fold by
  have hE : ∀ alphas : List E, alphas.length = folds → ReadsAt rd (args.getD 1 0) alphas →
      FoldTabAt rd base (σ (.n (lqEqw q base folds cd))) alphas := fun alphas hl hR ↦ by
    have hR' : ReadsAt rd (σ (.n 1)) alphas := by rw [ha 1 (by decide)]; exact hR
    have hval : σ (.n (lqEqw q base folds cd)) = σ (.n 7) * gen ^ lqTabOff base folds := by
      by_cases h0 : lqTabOff base folds = 0
      · simp only [lqEqw, lqHead, eqwT, h0, ↓reduceIte, pow_zero, mul_one]
      · have hlt : lqTabOff base folds < u128Bound := by
          have : 2 ^ folds - 2 < u128Bound :=
            lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) hfo')
              (by decide))
          unfold lqTabOff
          split
          · exact lt_of_le_of_lt (Nat.zero_le _) this
          · exact this
        set k := lqRoot (lqTabEnd base folds) + 2 + 4 with hk
        have c := mem (osCst k (gw (lqTabOff base folds))) (by simp [lqHead, eqwT, h0, ← hk])
        have m := mem (osMul (k + 1) 7 k) (by simp [lqHead, eqwT, h0, ← hk])
        simp only [stmtOk_atom, holds_const, holds_mul, osCst, osMul] at c m
        have e : lqEqw q base folds cd = k + 1 := by simp [lqEqw, lqHead, eqwT, h0, ← hk]
        rw [e, m, c, gw_eq hlt]
    rw [hval]
    by_cases hb1 : base = 1
    · subst hb1
      rw [lqTabT, ite_eq_left rfl, allOk_append] at hT
      have := l0Tab_sound (hl.trans (hb6 rfl)) hR' hT.2
      simpa [FoldTabAt, lqTabOff] using this
    · rw [lqTabT, ite_eq_right hb1] at hT
      have hrow := eqTree_sound (σ := σ) hfo hl hR' hT
      have hw := eqw_of_row (rd := rd) (tab := σ (.n 7)) (alphas := alphas) (by omega)
        (by rw [hl]; exact hrow)
      rw [hl] at hw
      simpa [FoldTabAt, lqTabOff, hb1] using hw
  -- the head
  set o := lqTabEnd base folds with ho
  set rt := lqRoot o with hrt
  set cc := rt + 2 with hcc
  have hvm := mem (.call (merkleCapName cd) [.n (lqCap o), .n (lqFlags o)] [.n rt, .n (rt + 1)])
    (by simp [lqHead, ← hrt])
  have c0 := mem (osCst cc (gw (2 ^ (cd + 1)))) (by simp [lqHead, ← hrt, ← hcc])
  have m1 := mem (osMul (cc + 1) (lqCap o) cc) (by simp [lqHead, ← hrt, ← hcc])
  have c2 := mem (osCst (cc + 2) (gw (2 ^ cd))) (by simp [lqHead, ← hrt, ← hcc])
  have m3 := mem (osMul (cc + 3) (lqFlags o) (cc + 2)) (by simp [lqHead, ← hrt, ← hcc])
  have cq := mem (osCst (lqLast q base folds cd) (gw (q - 1))) (by simp [lqLast, lqHead, ← ho])
  simp only [stmtOk_call, stmtOk_atom, holds_const, holds_mul, osCst, osMul, List.map_cons,
    List.map_nil] at hvm c0 m1 c2 m3 cq
  have ecl : lqCapL q base folds cd = cc + 1 := by simp [lqCapL, lqHead, ← ho, ← hrt, ← hcc]
  have efl : lqFlagsL q base folds cd = cc + 3 := by simp [lqFlagsL, lqHead, ← ho, ← hrt, ← hcc]
  have hcl : σ (.n (lqCapL q base folds cd)) = σ (.n (lqCap o)) * gen ^ 2 ^ (cd + 1) := by
    rw [ecl, m1, c0, gw_eq hc1]
  have hfl : σ (.n (lqFlagsL q base folds cd)) = σ (.n (lqFlags o)) * gen ^ 2 ^ cd := by
    rw [efl, m3, c2, gw_eq hc2]
  have hlast : σ (.n (lqLast q base folds cd)) = gen ^ (q - 1) := by rw [cq, gw_eq hq']
  -- the counts handed to `opening_queries`, constants
  have hit : lqIters q base < u128Bound :=
    lt_of_le_of_lt (by unfold lqIters; split_ifs <;> omega) hq1
  have hod : lqOdd q base < u128Bound :=
    lt_of_le_of_lt (by unfold lqOdd; split_ifs <;> omega) (by decide : 2 < u128Bound)
  have ci := mem (osCst (lqItersG q base folds cd) (gw (lqIters q base))) (by simp [lqItersG, lqHead, ← ho])
  have co := mem (osCst (lqOddG q base folds cd) (gw (lqOdd q base))) (by simp [lqOddG, lqHead, ← ho])
  simp only [stmtOk_atom, holds_const, osCst] at ci co
  have hiters : σ (.n (lqItersG q base folds cd)) = gen ^ lqIters q base := by rw [ci, gw_eq hit]
  have hodd : σ (.n (lqOddG q base folds cd)) = gen ^ lqOdd q base := by rw [co, gw_eq hod]
  -- the calls
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_call, List.map_cons, List.map_nil] at hcalls
  have hoq := hcalls
  rw [ha 3 (by decide), ha 5 (by decide), ha 4 (by decide)] at hoq
  have hpow := osPowSteps_val (rd := rd) 0 (osPowDigits q) 0
    ((lqHead q base folds cd o).2.2.2.2.2.2.2 + fin + 2) 1 (by rw [pow_one]) hpw
  rw [hq, ha 0 (by decide)] at hpow
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_copy, osCp] at hcp hk
  refine ⟨ha, hE, hvm, hcl, hfl, hiters, hodd, hlast, hoq, fun h1 ↦ ?_, ?_⟩
  · simp only [h1, ↓reduceIte, allOk_cons, allOk_nil, and_true, stmtOk_call, stmtOk_atom,
      holds_const, osCst, List.map_cons, List.map_nil] at hfin
    obtain ⟨c3, hff⟩ := hfin
    rwa [c3, gw_eq hq1, ha 3 (by decide), ha 2 (by decide)] at hff
  · rw [← hret]
    simp only [lqBodyR, List.map_cons, List.map_nil]
    rw [hcp.1, hcp.2, hk, hpow]

end
end LeanVM.Guest.B1.Whir
