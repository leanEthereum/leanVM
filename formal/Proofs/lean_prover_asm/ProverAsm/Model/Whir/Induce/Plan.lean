module

public import ProverAsm.Model.Whir.Induce.Pass1

/-!
# The plan of pass 2

`replicaPlan_spec`: step `j` of a replica's plan lists distinct blocks of `2^(j+1)` rows
(windows), each with its block's twiddle, and every block that holds a nonzero (`StepOk`). The
argument is the liveness invariant (`LiveInv`): before step `j` a row that is not live has no
nonzero in its block of `2^j` rows, since a row starts live when its window is occupied and a
block's rows become live when it is planned; a block with no live row is skipped, and then it
holds no nonzero.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.Induce

open LeanVM.Parameters LeanVM.Prover ProverAsm.Model.Ntt

/-- A nonzero of `L` in block `B` of `2^lvl` positions. -/
def NZ (L : List (Nat × E)) (lvl B : Nat) : Prop := ∃ pv ∈ L, pv.1 >>> lvl = B

/-- Before step `j` of replica `replica`'s plan: a row that is not live has no nonzero in its
block of `2^j` rows. -/
structure LiveInv (L : List (Nat × E)) (lw k replica j : Nat) (live : Array Bool) : Prop where
  size : live.size = 2 ^ k
  dead : ∀ r < 2 ^ k, live.getD r false = false → ¬ NZ L (lw + j) ((replica * 2 ^ k + r) >>> j)

/-- Step `j` of replica `replica`'s plan: distinct blocks of `2^(j+1)` rows, each with its block's
twiddle, and every block holding a nonzero. -/
structure StepOk (L : List (Nat × E)) (lw k replica j : Nat) (pl : List (Nat × K)) : Prop where
  nodup : (pl.map Prod.fst).Nodup
  lt : ∀ bt ∈ pl, bt.1 < 2 ^ (k - (j + 1))
  tw : ∀ bt ∈ pl, bt.2 = hatAt (lw + j) ((replica * 2 ^ (k - (j + 1)) + bt.1) * 2 ^ (lw + j + 1))
  cover : ∀ b < 2 ^ (k - (j + 1)), NZ L (lw + j + 1) (replica * 2 ^ (k - (j + 1)) + b) →
    b ∈ pl.map Prod.fst

/-- During step `j`, after the blocks below `b0`. -/
structure InnerInv (L : List (Nat × E)) (lw k replica j : Nat) (live : Array Bool) (b0 : Nat)
    (acc : List (Nat × K) × Array Bool) : Prop where
  size : acc.2.size = 2 ^ k
  ahead : ∀ r < 2 ^ k, b0 ≤ r / 2 ^ (j + 1) → acc.2.getD r false = live.getD r false
  dead : ∀ r < 2 ^ k, r / 2 ^ (j + 1) < b0 → acc.2.getD r false = false →
    ¬ NZ L (lw + j + 1) ((replica * 2 ^ k + r) >>> (j + 1))
  nodup : (acc.1.map Prod.fst).Nodup
  below : ∀ bt ∈ acc.1, bt.1 < b0
  lt : ∀ bt ∈ acc.1, bt.1 < 2 ^ (k - (j + 1))
  tw : ∀ bt ∈ acc.1, bt.2 = hatAt (lw + j) ((replica * 2 ^ (k - (j + 1)) + bt.1) * 2 ^ (lw + j + 1))
  cover : ∀ b < b0, NZ L (lw + j + 1) (replica * 2 ^ (k - (j + 1)) + b) → b ∈ acc.1.map Prod.fst

/-! ## Arithmetic of rows -/

theorem rows_shift (replica k j r : Nat) (hj : j ≤ k) :
    (replica * 2 ^ k + r) >>> j = replica * 2 ^ (k - j) + r / 2 ^ j := by
  rw [Nat.shiftRight_eq_div_pow, show 2 ^ k = 2 ^ (k - j) * 2 ^ j by rw [← pow_add]; congr 1; omega,
    ← Nat.mul_assoc, aligned_div _ _ _ (Nat.two_pow_pos _)]

theorem block_pow (k j : Nat) (hj : j < k) : 2 ^ k = 2 ^ (k - (j + 1)) * 2 ^ (j + 1) := by
  rw [← pow_add]; congr 1; omega

/-- A nonzero in block `B` of `2^(j+1)` rows lies in a row of the block whose block of `2^j` rows
holds it. -/
theorem nz_row (L : List (Nat × E)) (lw k replica j b : Nat) (hj : j < k) (hb : b < 2 ^ (k - (j + 1)))
    (h : NZ L (lw + j + 1) (replica * 2 ^ (k - (j + 1)) + b)) :
    ∃ r < 2 ^ k, r / 2 ^ (j + 1) = b ∧ NZ L (lw + j) ((replica * 2 ^ k + r) >>> j) := by
  obtain ⟨pv, hpv, he⟩ := h
  set X := pv.1 >>> (lw + j)
  have hX : X / 2 = replica * 2 ^ (k - (j + 1)) + b := by
    rw [← Nat.shiftRight_one, ← Nat.shiftRight_add]; exact he
  have hkj : 2 ^ (k - j) = 2 * 2 ^ (k - (j + 1)) := by
    rw [← pow_succ']; congr 1; omega
  obtain ⟨t, ht, hXt⟩ : ∃ t < 2, X = replica * 2 ^ (k - j) + (2 * b + t) :=
    ⟨X % 2, Nat.mod_lt _ (by decide), by
      rw [hkj]
      have := Nat.div_add_mod X 2
      rw [hX] at this
      calc X = 2 * (replica * 2 ^ (k - (j + 1)) + b) + X % 2 := this.symm
        _ = _ := by ring⟩
  refine ⟨(2 * b + t) * 2 ^ j, ?_, ?_, pv, hpv, ?_⟩
  · have h1 : 2 * b + t + 1 ≤ 2 ^ (k - j) := by rw [hkj]; omega
    have := Nat.mul_le_mul_right (2 ^ j) h1
    rw [Nat.succ_mul, ← pow_add, show k - j + j = k by omega] at this
    have := Nat.two_pow_pos j
    omega
  · rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]; omega
  · show X = _
    rw [Nat.shiftRight_eq_div_pow, show 2 ^ k = 2 ^ (k - j) * 2 ^ j by rw [← pow_add]; congr 1; omega,
      ← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos _), hXt]

/-! ## A step of the plan -/

/-- The context of a plan: `2^R` replicas of `2^k` rows of windows of `2^lw` positions. -/
structure PlanCtx (logD lw k R replica : Nat) : Prop where
  hD : logD ≤ 63
  hsum : logD = R + k + lw
  hrep : replica < 2 ^ R

theorem plan_twiddle (logD lw k R replica j b : Nat) (c : PlanCtx logD lw k R replica) (hj : j < k)
    (hb : b < 2 ^ (k - (j + 1))) :
    (AdditiveNtt.standard logD).twiddle (logD - lw - 1 - j) ((replica <<< (k - 1 - j)) + b) =
      hatAt (lw + j) ((replica * 2 ^ (k - (j + 1)) + b) * 2 ^ (lw + j + 1)) := by
  have hblk : replica * 2 ^ (k - (j + 1)) + b < 2 ^ (logD - lw - 1 - j) := by
    have h1 : replica + 1 ≤ 2 ^ R := c.hrep
    have := Nat.mul_le_mul_right (2 ^ (k - (j + 1))) h1
    rw [Nat.succ_mul, ← pow_add, show R + (k - (j + 1)) = logD - lw - 1 - j by have := c.hsum; omega] at this
    omega
  rw [Nat.shiftLeft_eq, show k - 1 - j = k - (j + 1) by omega,
    twiddle_eq logD (logD - lw - 1 - j) _ c.hD (by have := c.hsum; omega) hblk,
    show logD - (logD - lw - 1 - j) - 1 = lw + j by have := c.hsum; omega]

theorem extract_getD (a : Array Bool) (s e r : Nat) (h : s + r < e) (he : e ≤ a.size) :
    (a.extract s e).getD r false = a.getD (s + r) false := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  rw [ite_of_pos (by omega)]

theorem planBlock_inv (L : List (Nat × E)) (logD lw k R replica j : Nat) (c : PlanCtx logD lw k R replica)
    (hj : j < k) (live : Array Bool) (hlive : LiveInv L lw k replica j live) (b0 : Nat)
    (hb0 : b0 < 2 ^ (k - (j + 1))) (acc : List (Nat × K) × Array Bool)
    (h : InnerInv L lw k replica j live b0 acc) :
    InnerInv L lw k replica j live (b0 + 1)
      (planBlock (AdditiveNtt.standard logD) (logD - lw - 1 - j) k replica j (2 <<< j) acc b0) := by
  have hlen : 2 <<< j = 2 ^ (j + 1) := by rw [Nat.shiftLeft_eq, pow_succ, Nat.mul_comm]
  have hk := block_pow k j hj
  have hend : (b0 + 1) * 2 ^ (j + 1) ≤ 2 ^ k := by rw [hk]; exact Nat.mul_le_mul_right _ hb0
  have hblock : ∀ r, r / 2 ^ (j + 1) = b0 ↔ b0 * 2 ^ (j + 1) ≤ r ∧ r < (b0 + 1) * 2 ^ (j + 1) := fun r ↦ by
    constructor
    · rintro rfl
      have := Nat.lt_div_mul_add (a := r) (Nat.two_pow_pos (j + 1))
      exact ⟨Nat.div_mul_le_self _ _, by rw [Nat.succ_mul]; omega⟩
    · rintro ⟨h1, h2⟩
      exact Nat.div_eq_of_lt_le h1 h2
  obtain ⟨pl, lv⟩ := acc
  simp only [planBlock, hlen]
  split
  · rename_i hC
    have hw := fun r ↦ foldl_set_getD (fun i ↦ b0 * 2 ^ (j + 1) + i) (fun _ ↦ true) (fun _ ↦ true) false
      (List.range (2 ^ (j + 1))) lv (fun i hi ↦ by
        have := List.mem_range.mp hi; rw [h.size]; rw [Nat.succ_mul] at hend; omega) (fun _ _ ↦ rfl) r
    have hcov : ∀ r, (∃ i ∈ List.range (2 ^ (j + 1)), b0 * 2 ^ (j + 1) + i = r) ↔ r / 2 ^ (j + 1) = b0 :=
      fun r ↦ by
        rw [hblock]
        constructor
        · rintro ⟨i, hi, rfl⟩; have := List.mem_range.mp hi; rw [Nat.succ_mul]; omega
        · rintro ⟨h1, h2⟩; exact ⟨r - b0 * 2 ^ (j + 1), List.mem_range.mpr (by rw [Nat.succ_mul] at h2; omega),
            by omega⟩
    refine ⟨by rw [size_foldl_set, h.size], fun r hr hr' ↦ ?_, fun r hr hr' hd ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(hw r).2 (by rw [hcov]; omega)]
      exact h.ahead r hr (by omega)
    · by_cases hrb : r / 2 ^ (j + 1) = b0
      · rw [(hw r).1 ((hcov r).mpr hrb)] at hd; exact absurd hd (by decide)
      · rw [(hw r).2 (by rw [hcov]; exact hrb)] at hd
        exact h.dead r hr (by omega) hd
    · rw [List.map_append, List.nodup_append]
      refine ⟨h.nodup, by simp, ?_⟩
      intro x hx y hy
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      obtain ⟨bt, hbt, rfl⟩ := List.mem_map.mp hx
      have := h.below bt hbt
      omega
    · intro bt hbt
      rcases List.mem_append.mp hbt with hbt | hbt
      · have := h.below bt hbt; omega
      · simp only [List.mem_singleton] at hbt; subst hbt; simp
    · intro bt hbt
      rcases List.mem_append.mp hbt with hbt | hbt
      · exact h.lt bt hbt
      · simp only [List.mem_singleton] at hbt; subst hbt; exact hb0
    · intro bt hbt
      rcases List.mem_append.mp hbt with hbt | hbt
      · exact h.tw bt hbt
      · simp only [List.mem_singleton] at hbt; subst hbt
        exact plan_twiddle logD lw k R replica j b0 c hj hb0
    · intro b hb hnz
      rw [List.map_append, List.mem_append]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb' | rfl
      · exact Or.inl (h.cover b hb' hnz)
      · exact Or.inr (by simp)
  · rename_i hC
    -- No row of the block is live: the block holds no nonzero.
    have hnz : ¬ NZ L (lw + j + 1) (replica * 2 ^ (k - (j + 1)) + b0) := by
      intro hnz
      obtain ⟨r, hr, hrb, hrnz⟩ := nz_row L lw k replica j b0 hj hb0 hnz
      have hlv : live.getD r false = true := by
        by_contra hf
        exact hlive.dead r hr (by simpa using hf) hrnz
      apply hC
      rw [extract_contains_true _ _ _ (by rw [h.size]; exact hend)]
      exact ⟨r, ((hblock r).mp hrb).1, ((hblock r).mp hrb).2, by rw [h.ahead r hr (by omega)]; exact hlv⟩
    refine ⟨h.size, fun r hr hr' ↦ h.ahead r hr (by omega), fun r hr hr' hd ↦ ?_, h.nodup,
      fun bt hbt ↦ by have := h.below bt hbt; omega, h.lt, h.tw, fun b hb hnz' ↦ ?_⟩
    · by_cases hrb : r / 2 ^ (j + 1) = b0
      · rw [rows_shift replica k (j + 1) r (by omega), hrb]; exact hnz
      · exact h.dead r hr (by omega) hd
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb' | rfl
      · exact h.cover b hb' hnz'
      · exact absurd hnz' hnz

/-- **Step `j` of the plan**: its blocks are `StepOk`, and the rows it leaves keep the liveness
invariant for step `j + 1`. -/
theorem planLayer_spec (L : List (Nat × E)) (logD lw k R replica j : Nat) (c : PlanCtx logD lw k R replica)
    (hj : j < k) (live : Array Bool) (hlive : LiveInv L lw k replica j live) :
    StepOk L lw k replica j (planLayer (AdditiveNtt.standard logD) logD lw k (2 ^ k) replica live j).1 ∧
      LiveInv L lw k replica (j + 1) (planLayer (AdditiveNtt.standard logD) logD lw k (2 ^ k) replica live j).2 := by
  have hlen : 2 <<< j = 2 ^ (j + 1) := by rw [Nat.shiftLeft_eq, pow_succ, Nat.mul_comm]
  have hk := block_pow k j hj
  have hcnt : 2 ^ k / (2 <<< j) = 2 ^ (k - (j + 1)) := by
    rw [hlen, hk, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hall : ∀ n, n ≤ 2 ^ (k - (j + 1)) → InnerInv L lw k replica j live n
      ((List.range n).foldl (planBlock (AdditiveNtt.standard logD) (logD - lw - 1 - j) k replica j (2 <<< j))
        ([], live)) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨hlive.size, fun _ _ _ ↦ rfl, fun r _ h _ ↦ absurd h (Nat.not_lt_zero _), by simp, by simp,
        by simp, by simp, fun b hb ↦ absurd hb (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact planBlock_inv L logD lw k R replica j c hj live hlive n (by omega) _ (ih (by omega))
  have h := hall (2 ^ (k - (j + 1))) le_rfl
  simp only [planLayer, hcnt]
  refine ⟨⟨h.nodup, h.lt, h.tw, h.cover⟩, h.size, fun r hr hd ↦ ?_⟩
  have hrb : r / 2 ^ (j + 1) < 2 ^ (k - (j + 1)) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← hk]; exact hr
  rw [show lw + (j + 1) = lw + j + 1 by omega]
  exact h.dead r hr hrb hd

/-- **The plan of a replica**: `k` steps, step `j` `StepOk`, given `occupied` marks the windows
holding a nonzero. -/
theorem replicaPlan_spec (L : List (Nat × E)) (logD lw k R replica : Nat) (c : PlanCtx logD lw k R replica)
    (occupied : Array Bool) (hsize : occupied.size = 2 ^ (R + k))
    (hocc : ∀ w < occupied.size, occupied.getD w false = true ↔ ∃ pv ∈ L, pv.1 >>> lw = w) :
    (replicaPlan (AdditiveNtt.standard logD) occupied logD lw k (2 ^ k) replica).length = k ∧
      ∀ j < k, StepOk L lw k replica j
        ((replicaPlan (AdditiveNtt.standard logD) occupied logD lw k (2 ^ k) replica).getD j []) := by
  have hend : (replica + 1) * 2 ^ k ≤ occupied.size := by
    rw [hsize, pow_add]; exact Nat.mul_le_mul_right _ c.hrep
  have h0 : LiveInv L lw k replica 0 (occupied.extract (replica * 2 ^ k) ((replica + 1) * 2 ^ k)) := by
    refine ⟨by rw [Array.size_extract, Nat.min_eq_left hend, Nat.add_one_mul, Nat.add_sub_cancel_left],
      fun r hr hd hnz ↦ ?_⟩
    rw [extract_getD occupied (replica * 2 ^ k) ((replica + 1) * 2 ^ k) r (by rw [Nat.succ_mul]; omega) hend]
      at hd
    obtain ⟨pv, hpv, he⟩ := hnz
    rw [Nat.shiftRight_zero, Nat.add_zero] at he
    have := (hocc _ (by rw [Nat.succ_mul] at hend; omega)).mpr ⟨pv, hpv, he⟩
    rw [hd] at this
    exact absurd this (by decide)
  have hall : ∀ J, J ≤ k →
      let acc := (List.range J).foldl (fun (acc : List (List (Nat × K)) × Array Bool) j ↦
        let r := planLayer (AdditiveNtt.standard logD) logD lw k (2 ^ k) replica acc.2 j
        (acc.1 ++ [r.1], r.2)) ([], occupied.extract (replica * 2 ^ k) ((replica + 1) * 2 ^ k))
      acc.1.length = J ∧ (∀ j < J, StepOk L lw k replica j (acc.1.getD j [])) ∧ LiveInv L lw k replica J acc.2 := by
    intro J
    induction J with
    | zero => intro _; exact ⟨rfl, fun j hj ↦ absurd hj (Nat.not_lt_zero _), h0⟩
    | succ J ih =>
      intro hJ
      obtain ⟨hl, hs, hli⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hp := planLayer_spec L logD lw k R replica J c (by omega) _ hli
      refine ⟨by simp [hl], fun j hj ↦ ?_, hp.2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hl]; exact hj'),
          ← List.getD_eq_getElem?_getD]
        exact hs j hj'
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hl]), hl, Nat.sub_self]
        exact hp.1
  have := hall k le_rfl
  exact ⟨this.1, this.2.1⟩

end ProverAsm.Model.Whir.Induce

end
