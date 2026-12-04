/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.Obligations.VsoPLe

  **`verify_stacked_opening`'s peak at its allowance** (track E's `VsoPLe`, owed by W): `vsoP logN rate cs ≤ 2^24`
  at `16 ≤ logN ≤ 30`, a rate from 1 to 4 and at most 163 claims of `StackFits`' shapes. It feeds E's `walkP_le`,
  a `BoolVerdict` and `CompleteVerdict` fact; no `Ok` or safety module imports it.

  `vsoAllow`, `VsoPLe` and `StackFits` are E's (`Walk/Budget.lean`).

  **The bound.** Each term of `vsoP` is bounded by a monotone expression in the level's fold `f`, its variables
  left `μ`, its query count `q` and the claims' count, every allocation charged `allocP x ≤ x + 24`. The ladder's
  shape (`cfg_facts`, from `ladder_facts`): at most six levels, folds at most 6, query counts at most 230, the
  folds summing to at most `logN` and to at least `logN - 5` (so the final level has `μ ≤ 5`). A non-final level
  costs at most `19552 + 5328 q` (`nonFinalP_le`), the queries' `novel_eval`, `lanes_of` and `Subspace::at`
  dominating; the final level at most `532432 + 4872 q` (`finalP_le`), with the closure's per-claim evaluations
  and the earlier levels' `Subspace`s.

  ## Main results

  * `nonFinalP_le`, `finalP_le`, `levelsP_le`
  * `vsoPLe : VsoPLe`
-/

import Rv64mcFaithful.ProofF.Whir.StackedOpening.Contract
import Rv64mcFaithful.ProofF.Whir.StackedOpening.Obligations.Ladder
import Rv64mcFaithful.ProofF.Walk.Budget

namespace Rv64mc.ProofF.Whir.StackedOpening.Obligations

open Rv64mc.Heap.Llff LeanVM.Parameters Rv64mc.ProofF.Shared Rv64mc.ProofF.Whir Rv64mc.ProofF.Whir.StackedOpening
open Rv64mc.ProofF.Shared.Contracts (powersP multilinearEvalEP eqAboveP)
open Rv64mc.ProofF.Walk (StackFits VsoPLe vsoAllow)

/-! ## Allocations -/

private theorem allocP_le (x : Nat) : allocP x ≤ x + 24 := by
  unfold allocP alignSize alignUp minSize; split <;> omega

private theorem alignSize_le (x : Nat) : alignSize x ≤ x + 24 := by
  unfold alignSize alignUp minSize; omega

private theorem collectCaps_sublist {n m : Nat} (h : n ≤ m) : (collectCaps n).Sublist (collectCaps m) := by
  unfold collectCaps
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, show m ≠ 0 by omega, ↓reduceIte]
    exact (List.monotone_filter_right _ fun j hj => by
      simp only [decide_eq_true_eq] at hj ⊢; exact hj.imp_right fun h' => lt_of_lt_of_le h' h).map _

private theorem collectP_mono {n m : Nat} (h : n ≤ m) : collectP n ≤ collectP m :=
  ((collectCaps_sublist h).map _).sum_le_sum fun _ _ => Nat.zero_le _

private theorem growGluedP_mono {n m : Nat} (h : n ≤ m) : growGluedP n ≤ growGluedP m :=
  ((collectCaps_sublist h).map _).sum_le_sum fun _ _ => Nat.zero_le _

/-- A collected `Vec<E>` of at most 64 scalars: the capacities 4 to 64. -/
private theorem collectP_le {n : Nat} (h : n ≤ 64) : collectP n ≤ 1984 :=
  (collectP_mono h).trans (by decide +kernel)

/-- `glued` grown to at most ten claims: the capacities 4, 8 and 16. -/
private theorem growGluedP_le {n : Nat} (h : n ≤ 10) : growGluedP n ≤ 2240 :=
  (growGluedP_mono h).trans (by decide +kernel)

private theorem pow_le_of_le {a b : Nat} (h : a ≤ b) (hb : b < 64) : 2 ^ (a % 64) ≤ 2 ^ b := by
  rw [Nat.mod_eq_of_lt (by omega)]; exact Nat.pow_le_pow_right (by norm_num) h

private theorem sum_le_mul {α : Type} (l : List α) (g : α → Nat) (b : Nat) (h : ∀ x ∈ l, g x ≤ b) :
    (l.map g).sum ≤ l.length * b := by
  have := List.sum_le_length_nsmul (l.map g) b (by simpa using h)
  simpa using this

/-! ## The callees -/

private theorem rootsLoop_le : ∀ (n : Nat) (roots layer out : List BF64),
    Model.subspaceRootsLoop n roots layer = some out → out.length ≤ roots.length + n
  | 0, roots, _, out, h => by simp [Model.subspaceRootsLoop] at h; subst h; omega
  | n + 1, roots, layer, out, h => by
    simp only [Model.subspaceRootsLoop] at h
    split at h
    · cases h
    · have := rootsLoop_le n _ _ out h
      simp at this; omega

private theorem rootsLen_le (mu : Nat) : rootsLen mu ≤ mu + 1 := by
  unfold rootsLen
  cases h : Model.subspaceRootsRust mu with
  | none => simp
  | some r =>
    have := rootsLoop_le mu _ _ r h
    simp at this ⊢; omega

private theorem subspaceP_le {mu q : Nat} (h : mu ≤ 30) : subspaceP mu q ≤ 1840 + q * 272 := by
  have hr := rootsLen_le mu
  have ha := allocP_le (GenF.Layouts.K.byteSize * rootsLen mu)
  have hk : GenF.Layouts.K.byteSize = 8 := rfl
  rw [hk] at ha
  have hq : q * allocP (8 * rootsLen mu) ≤ q * 272 := Nat.mul_le_mul_left _ (by omega)
  unfold subspaceP; rw [hk]; omega

/-- `novel_basis`' growth: per pass below `count`, the products' and the regrown buffer's blocks, the buffer at most
`max 4 (2 len)`; the passes' lengths double, so the sum is geometric in `count`, plus a constant per pass. -/
private theorem novelGrowP_le (count : Nat) : ∀ (what : List Word) (len cap : Nat), 1 ≤ len →
    cap ≤ max 4 (2 * len) → novelGrowP count what len cap ≤ 80 * count - 40 * len + 112 * what.length
  | [], _, _, _, _ => by simp [novelGrowP]
  | _ :: what, len, cap, h1, hc => by
    have hk : GenF.Layouts.K.byteSize = 8 := rfl
    simp only [novelGrowP, hk, List.length_cons]
    by_cases hlt : count ≤ len
    · simp [hlt]
    have ha := allocP_le (8 * len)
    by_cases hcap : cap < 2 * len
    · simp only [hlt, hcap, ↓reduceIte]
      generalize hc' : max (max (2 * cap) (2 * len)) 4 = c'
      have hc1 : c' ≤ 4 * len + 4 := by
        subst hc'; simp only [Nat.max_def] at hc ⊢; split_ifs at hc ⊢ <;> omega
      have hc2 : c' ≤ max 4 (2 * (2 * len)) := by
        subst hc'; simp only [Nat.max_def] at hc ⊢; split_ifs at hc ⊢ <;> omega
      have hb := allocP_le (8 * c')
      have ih := novelGrowP_le count what (2 * len) c' (by omega) hc2
      omega
    · simp only [hlt, hcap, ↓reduceIte]
      have hc2 : cap ≤ max 4 (2 * (2 * len)) := by
        simp only [Nat.max_def] at hc ⊢; split_ifs at hc ⊢ <;> omega
      have ih := novelGrowP_le count what (2 * len) cap (by omega) hc2
      omega

private theorem novelP_le (count : Nat) (what : List Word) :
    novelP count what ≤ 16 + 80 * count + 112 * what.length := by
  have := novelGrowP_le count what 1 1 le_rfl (by decide)
  unfold novelP
  have h8 : allocP GenF.Layouts.K.byteSize = 16 := by decide
  omega

private theorem lanesBP_le {f : Nat} (h : f ≤ 6) : lanesBP f ≤ 1048 := by
  have hp := pow_le_of_le h (by norm_num)
  have := allocP_le (GenF.Layouts.E.byteSize * 2 ^ (f % 64))
  have hE : GenF.Layouts.E.byteSize = 16 := rfl
  rw [hE] at this; unfold lanesBP; rw [hE]; norm_num at hp; omega

private theorem merkleP_le {level f q : Nat} (h : f ≤ 6) : merkleP (leafWordsOf level f) q ≤ 1072 + 16 * q := by
  have hp := pow_le_of_le h (by norm_num)
  norm_num at hp
  have hl : leafWordsOf level f ≤ 128 := by unfold leafWordsOf; split <;> omega
  have h1 := allocP_le (GenF.Layouts.K.byteSize * leafWordsOf level f)
  have h2 := allocP_le (GenF.Layouts.SliceE.byteSize * q)
  have hK : GenF.Layouts.K.byteSize = 8 := rfl
  have hS : GenF.Layouts.SliceE.byteSize = 16 := rfl
  rw [hK] at h1; rw [hS] at h2
  unfold merkleP; rw [hK, hS]
  exact max_le (by omega) (by omega)

private theorem commonP_le {f mu : Nat} (hf : f ≤ 6) (hmu : mu ≤ 30) : commonP f mu ≤ 13960 := by
  have h1 := allocP_le (GenF.Layouts.FoldRound.byteSize * f)
  have hF : GenF.Layouts.FoldRound.byteSize = 32 := rfl
  rw [hF] at h1
  have h2 : f * collectP 4 ≤ 6 * 1984 := Nat.mul_le_mul hf (collectP_le (by norm_num))
  have h3 := subspaceP_le (q := 0) hmu
  unfold commonP; rw [hF]; omega

/-- One claim's weight at a point of `m ≤ 30` coordinates: `eq_above` and the ring weight's copy of its point. -/
private theorem stackWeightP_le {n m : Nat} {c : Model.StackWeightRust × E} (hn : n ≤ 30) (hm : m ≤ 30)
    (hc : (∀ pt, c.1 = .eq pt → pt.length = n) ∧ (∀ w, c.1 ≠ .ring w) ∧
      ∀ pl w, c.1 = .placedRing pl w →
        pl.variableCount ≤ n ∧ w.point.length ≤ n ∧ w.coefficients.length ≤ 64) :
    stackWeightP m c.1 ≤ 1008 := by
  obtain ⟨-, hr, hp⟩ := hc
  rcases hw : c.1 with pt | w | ⟨pl, w⟩
  · simp [stackWeightP]
  · exact absurd hw (hr w)
  · obtain ⟨-, hl, -⟩ := hp pl w hw
    have h1 : eqAboveP (m - pl.variableCount) ≤ 504 := by
      unfold eqAboveP; split
      · omega
      · have := alignSize_le (GenF.Layouts.E.byteSize * (m - pl.variableCount))
        have hE : GenF.Layouts.E.byteSize = 16 := rfl
        rw [hE] at this ⊢; omega
    have h2 : ringEvalP w ≤ 504 := by
      have := allocP_le (GenF.Layouts.E.byteSize * w.point.length)
      have hE : GenF.Layouts.E.byteSize = 16 := rfl
      unfold ringEvalP; rw [hE] at this ⊢; omega
    simp only [stackWeightP]; omega

private theorem closure1P_le {n m : Nat} {cs : List (Model.StackWeightRust × E)} (hn : n ≤ 30) (hm : m ≤ 30)
    (hcs : StackFits n cs) : closure1P m cs ≤ 24 + 1024 * cs.length := by
  have h1 := allocP_le (GenF.Layouts.E.byteSize * cs.length)
  have hE : GenF.Layouts.E.byteSize = 16 := rfl
  rw [hE] at h1
  have h2 := sum_le_mul cs (fun c => stackWeightP m c.1) 1008 fun c hc => stackWeightP_le hn hm (hcs c hc)
  unfold closure1P; rw [hE]; omega

/-! ## The levels -/

/-- **A non-final level**: at most `19552 + 5328 q` at `f ≤ 6`, `μ ≤ 30`; every query `5288`. -/
theorem nonFinalP_le {level f mu q : Nat} (hf : f ≤ 6) (hmu : mu ≤ 30) :
    nonFinalP level f mu q ≤ 19552 + 5328 * q := by
  have hc := commonP_le hf hmu
  have h2 := collectP_le (n := 2) (by norm_num)
  have hf' := collectP_le (n := f) (by omega)
  have hr : readOodP mu ≤ 504 := by
    have := allocP_le (GenF.Layouts.E.byteSize * mu)
    have hE : GenF.Layouts.E.byteSize = 16 := rfl
    unfold readOodP; rw [hE] at this ⊢; omega
  have ha := allocP_le (8 * q)
  have hp : powersP q ≤ 16 * q + 24 := by
    have := alignSize_le (GenF.Layouts.E.byteSize * q)
    have hE : GenF.Layouts.E.byteSize = 16 := rfl
    unfold powersP; rw [hE] at this ⊢; split <;> omega
  have hm := merkleP_le (level := level) (q := q) hf
  have hq : queryNFP f mu ≤ 5288 := by
    have hr := rootsLen_le mu
    have h1 := allocP_le (GenF.Layouts.K.byteSize * rootsLen mu)
    have h2 := novelP_le f (List.replicate (rootsLen mu) 0)
    have h3 := lanesBP_le hf
    have hK : GenF.Layouts.K.byteSize = 8 := rfl
    rw [hK] at h1; rw [List.length_replicate] at h2
    unfold queryNFP; rw [hK]; omega
  have hqq : q * queryNFP f mu ≤ q * 5288 := Nat.mul_le_mul_left _ hq
  unfold nonFinalP; omega

/-- **The final level**: at most `532432 + 4872 q` at `f ≤ 6`, `μ ≤ 5`, at most five earlier levels and 163 claims;
every check `4848`, the closure `24 + 1024` per claim, every earlier level's `Subspace` `1840 + 272 q`. -/
theorem finalP_le {cs : List (Model.StackWeightRust × E)} {n level f mu q a : Nat} {prev : List (Nat × Nat)}
    (hn : n ≤ 30) (hcs : StackFits n cs) (hk : cs.length ≤ 163) (hf : f ≤ 6) (hmu : mu ≤ 5)
    (ha : a + mu ≤ 30) (hpl : prev.length ≤ 5) (hprev : ∀ p ∈ prev, p.1 ≤ 30 ∧ p.2 ≤ 230) :
    finalP cs level f mu q a prev ≤ 532432 + 4872 * q := by
  have hE : GenF.Layouts.E.byteSize = 16 := rfl
  have hK : GenF.Layouts.K.byteSize = 8 := rfl
  have hc := commonP_le hf (by omega : mu ≤ 30)
  have hpm := pow_le_of_le hmu (by norm_num)
  norm_num at hpm
  have hcol := collectP_le (n := 2 ^ (mu % 64) + f) (by omega)
  have ha8 := allocP_le (8 * q)
  have hm := merkleP_le (level := level) (q := q) hf
  have hq : queryFP f mu ≤ 4848 := by
    have hr := rootsLen_le mu
    have h1 := allocP_le (GenF.Layouts.K.byteSize * rootsLen mu)
    have h2 := novelP_le (2 ^ (mu % 64) + f) (List.replicate (rootsLen mu) 0)
    have h3 := lanesBP_le hf
    rw [hK] at h1; rw [List.length_replicate] at h2
    unfold queryFP; rw [hK]; omega
  have hqq : q * queryFP f mu ≤ q * 4848 := Nat.mul_le_mul_left _ hq
  have ho := allocP_le (GenF.Layouts.OptionE.byteSize * mu)
  have hO : GenF.Layouts.OptionE.byteSize = 24 := rfl
  rw [hO] at ho
  have hs : sumcheckP 3 mu ≤ 2216 := by
    have h1 := allocP_le (GenF.Layouts.E.byteSize * mu)
    have h2 := collectP_le (n := 3 - 1) (by norm_num)
    have h3 := alignSize_le (2 * GenF.Layouts.E.byteSize)
    have h4 := allocP_le (GenF.Layouts.E.byteSize * 3)
    rw [hE] at h1 h3 h4
    unfold sumcheckP; rw [hE]; split <;> omega
  have hpt := allocP_le (GenF.Layouts.E.byteSize * (a + mu))
  rw [hE] at hpt
  have hcl := closure1P_le hn ha hcs
  have hsub := sum_le_mul prev (fun p => subspaceP p.1 p.2) 64400 fun p hp => by
    obtain ⟨h1, h2⟩ := hprev p hp
    have := subspaceP_le (q := p.2) h1
    have : p.2 * 272 ≤ 230 * 272 := Nat.mul_le_mul_right _ h2
    omega
  have hsub' : prev.length * 64400 ≤ 5 * 64400 := Nat.mul_le_mul_right _ hpl
  have hml : multilinearEvalEP (2 ^ (mu % 64)) mu ≤ 23088 := by
    have h1 := alignSize_le (GenF.Layouts.E.byteSize * 2 ^ (mu % 64))
    have h2 := alignSize_le (GenF.Layouts.E.byteSize * 1408)
    rw [hE] at h1 h2
    unfold multilinearEvalEP; rw [hE]; split
    · split <;> omega
    · omega
  unfold finalP; rw [hO]; rw [hE] at *; omega

private theorem cfg_facts {logN rate : Nat} (h1 : 16 ≤ logN) (h2 : logN ≤ 30) (h3 : 1 ≤ rate) (h4 : rate ≤ 4) :
    ∃ c, Model.deriveConfigRust logN rate = some c ∧ c.logInvRates.length = c.folds.length ∧
      1 ≤ c.folds.length ∧ c.folds.length ≤ 6 ∧ (∀ f ∈ c.folds, f ≤ 6) ∧
      (∀ q ∈ c.queries, q ≤ 230) ∧
      c.folds.sum ≤ logN ∧ logN ≤ c.folds.sum + 5 := by
  obtain ⟨c, hc, h⟩ := ladder_facts h1 h2 h3 h4
  exact ⟨c, hc, h.rates, h.pos, h.levels, h.folds, h.queryMax, h.sum, h.sumLow⟩

private theorem getD_le {l : List Nat} {b : Nat} (h : ∀ x ∈ l, x ≤ b) (i : Nat) : l.getD i 0 ≤ b := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => simp
  | some x => simpa using h x (List.mem_of_getElem? hi)

/-- **The levels from `level` on**: at most `19552 + 5328 · 230` for each of the `ps.length` levels, charged as
non-final, plus `532432 + 4872 · 230` for the final one, the invariants: `level` levels done and `a` their folds,
the folds' sum from `logN - 5` to `logN`. -/
theorem levelsP_le {logN : Nat} {cfg : Model.WhirConfigRust} {cs : List (Model.StackWeightRust × E)}
    (hn : logN ≤ 30) (hcs : StackFits logN cs) (hk : cs.length ≤ 163) (hq : ∀ q ∈ cfg.queries, q ≤ 230)
    (hS : cfg.folds.sum ≤ logN) (hR : logN ≤ cfg.folds.sum + 5) :
    ∀ (ps : List (Nat × Nat)) (level a : Nat) (prev : List (Nat × Nat)), (∀ p ∈ ps, p.1 ≤ 6) →
      level + ps.length = cfg.folds.length → a + (ps.map Prod.fst).sum = cfg.folds.sum →
      prev.length + ps.length ≤ 6 → (∀ p ∈ prev, p.1 ≤ 30 ∧ p.2 ≤ 230) →
      levelsP logN cfg cs ps level a prev ≤ ps.length * (19552 + 5328 * 230) + (532432 + 4872 * 230)
  | [], _, _, _, _, _, _, _, _ => by simp [levelsP]
  | (f, r) :: rest, level, a, prev, hf, hlen, hsum, hpl, hprev => by
    have hf0 : f ≤ 6 := hf (f, r) (List.mem_cons_self ..)
    have hqd := getD_le hq level
    simp only [List.length_cons, List.map_cons, List.sum_cons] at hlen hsum hpl
    simp only [levelsP]
    split
    · rename_i hl
      have hr0 : rest.length = 0 := by omega
      have hfin := finalP_le (cs := cs) (level := level) (q := cfg.queries.getD level 0) (a := a + f)
        (prev := prev) hn hcs hk hf0 (mu := logN - (a + f))
        (by rw [List.length_eq_zero_iff.1 hr0] at hsum; simp at hsum; omega)
        (by omega) (by omega) hprev
      have : cfg.queries.getD level 0 * 4872 ≤ 230 * 4872 := Nat.mul_le_mul_right _ hqd
      simp only [List.length_cons]; omega
    · have hnf := nonFinalP_le (level := level) (q := cfg.queries.getD level 0) hf0 (by omega : logN - (a + f) ≤ 30)
      have : cfg.queries.getD level 0 * 5328 ≤ 230 * 5328 := Nat.mul_le_mul_right _ hqd
      have ih := levelsP_le hn hcs hk hq hS hR rest (level + 1) (a + f) (prev ++ [(logN - (a + f),
        cfg.queries.getD level 0)]) (fun p hp => hf p (List.mem_cons_of_mem _ hp)) (by omega) (by omega)
        (by simp; omega) (by
          intro p hp
          rcases List.mem_append.1 hp with hp | hp
          · exact hprev p hp
          · simp at hp; subst hp; exact ⟨by omega, hqd⟩)
      simp only [List.length_cons]; omega

/-! ## The peak -/

/-- **`verify_stacked_opening`'s peak fits `2^24`** (E's `VsoPLe`): the head (`values`, `scales`, `derive_config`,
`alphas`, `glued`) at most `24 + 16 k + 24 + 16 k + 256 + 1984 + 2240` for `k` claims, then the levels. -/
theorem vsoPLe : VsoPLe := by
  intro logN rate cs h1 h2 h3 h4 hk hcs
  obtain ⟨c, hc, hrl, hl1, hl6, hf, hq, hS, hR⟩ := cfg_facts h1 h2 h3 h4
  have hE : GenF.Layouts.E.byteSize = 16 := rfl
  have ha := allocP_le (GenF.Layouts.E.byteSize * cs.length)
  have hp : powersP cs.length ≤ 16 * cs.length + 24 := by
    have := alignSize_le (GenF.Layouts.E.byteSize * cs.length)
    unfold powersP; rw [hE] at this ⊢; split <;> omega
  have hcol := collectP_le (n := c.folds.sum) (by omega)
  have hg := growGluedP_le (n := 2 * (c.folds.length - 1)) (by omega)
  have hzip : (c.folds.zip c.logInvRates).map Prod.fst = c.folds := List.map_fst_zip (by omega)
  have hlev := levelsP_le h2 hcs hk hq hS hR (c.folds.zip c.logInvRates) 0 0 []
    (fun p hp => hf _ (List.of_mem_zip hp).1) (by simp; omega) (by rw [hzip]; simp) (by simp; omega)
    (by simp)
  have hlen : (c.folds.zip c.logInvRates).length * (19552 + 5328 * 230) ≤ 6 * (19552 + 5328 * 230) :=
    Nat.mul_le_mul_right _ (by simp; omega)
  have key : vsoP logN rate cs = allocP (GenF.Layouts.E.byteSize * cs.length) + powersP cs.length + 256 +
      (collectP c.folds.sum + growGluedP (2 * (c.folds.length - 1)) +
        levelsP logN c cs (c.folds.zip c.logInvRates) 0 0 []) := by
    simp only [vsoP, hc]
  rw [key, hE]; rw [hE] at ha
  unfold vsoAllow
  omega

example : Rv64mc.ProofF.Walk.VsoPLe := vsoPLe

end Rv64mc.ProofF.Whir.StackedOpening.Obligations

/--
info: 'Rv64mc.ProofF.Whir.StackedOpening.Obligations.vsoPLe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Whir.StackedOpening.Obligations.vsoPLe
